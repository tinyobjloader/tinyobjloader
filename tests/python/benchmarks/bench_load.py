#!/usr/bin/env python3
"""Benchmark loading ~1M triangles and accessing the loaded arrays.

The fixture is a regular quad grid, generated once and cached (outside the
repository) because it is ~20 MB of text. Generation time is not measured.

    python tests/python/benchmarks/bench_load.py
    python tests/python/benchmarks/bench_load.py --resolution 1000 --repeat 5

``--resolution 708`` is roughly one million triangles (499,849 quads), while
``--resolution 1000`` gives one million vertices and two million triangles.

Set ``--num-threads -1`` to use the loader's internal multithreading (only
available when the extension was built with ``TOBJ_ENABLE_MULTITHREADING``;
otherwise the option is silently single-threaded).
"""

from __future__ import annotations

import argparse
import gc
import os
import statistics
import sys
import time
from pathlib import Path

import tinyobjloader as tobj

CACHE_DIR = Path(os.environ.get("TINYOBJ_BENCH_DIR", Path(os.environ.get("TMPDIR", "/tmp")) / "tinyobjloader-bench"))


def generate(path: Path, resolution: int) -> None:
    """Write a resolution x resolution quad grid as a Wavefront .obj file."""
    if path.exists() and path.stat().st_size > 0:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    started = time.perf_counter()
    with open(tmp, "w", buffering=1 << 20) as handle:
        write = handle.write
        for row in range(resolution):
            for column in range(resolution):
                write(f"v {column} {row} 0\n")
        for row in range(resolution - 1):
            base = row * resolution + 1
            next_base = base + resolution
            for column in range(resolution - 1):
                a = base + column
                b = a + 1
                d = next_base + column
                e = d + 1
                write(f"f {a} {b} {e} {d}\n")
    tmp.replace(path)
    print(
        f"generated {path} ({path.stat().st_size / 1e6:.1f} MB) "
        f"in {time.perf_counter() - started:.2f}s"
    )


def rss_bytes() -> int:
    """Current resident set size in bytes (Linux; peak on other platforms)."""
    try:
        with open("/proc/self/statm", "r", encoding="ascii") as handle:
            return int(handle.read().split()[1]) * os.sysconf("SC_PAGE_SIZE")
    except (OSError, ValueError, IndexError):
        import resource

        usage = resource.getrusage(resource.RUSAGE_SELF)
        divisor = 1 if sys.platform == "darwin" else 1024
        return int(usage.ru_maxrss / divisor)


def benchmark(name, func, repeat: int):
    times = []
    for _ in range(repeat):
        gc.collect()
        started = time.perf_counter()
        value = func()
        times.append(time.perf_counter() - started)
        del value
    gc.collect()
    best = min(times)
    median = statistics.median(times)
    print(f"{name:<28} best {best * 1e3:8.1f} ms   median {median * 1e3:8.1f} ms")


def array_benchmarks(scene: tobj.ObjScene, repeat: int) -> None:
    vertices = scene.attrib.vertices
    indices = scene.shapes[0].mesh.indices
    counts = scene.shapes[0].mesh.num_face_vertices

    if hasattr(vertices, "sum"):
        def vertex_access():
            return float(vertices[:, 2].sum()) + float(vertices[:, 0].min())

        def index_access():
            corners = indices[:, 0]
            return int(corners.sum()) + int(counts.sum())

        vertex_elements = len(vertices)
        index_elements = len(indices)
    else:
        def vertex_access():
            total = 0.0
            for i in range(0, len(vertices), 3):
                total += vertices[i]
            return total

        def index_access():
            total = 0
            for i in range(0, len(indices), 3):
                total += indices[i]
            return total

        vertex_elements = len(vertices) // 3
        index_elements = len(indices)

    for name, func, elements in (
        ("vertex access", vertex_access, vertex_elements),
        ("corner index access", index_access, index_elements),
    ):
        times = []
        for _ in range(repeat):
            started = time.perf_counter()
            func()
            times.append(time.perf_counter() - started)
        best = min(times)
        rate = elements / best / 1e6
        print(
            f"{name:<28} best {best * 1e3:8.1f} ms   "
            f"{rate:8.1f} M elements/s"
        )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--resolution", type=int, default=708)
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument(
        "--precision", choices=("32", "64"), default="32", help="real precision"
    )
    parser.add_argument(
        "--num-threads",
        type=int,
        default=0,
        help="0 = single-threaded (default), -1 = all cores, N = N threads",
    )
    parser.add_argument("--skip-memory", action="store_true")
    args = parser.parse_args()

    path = CACHE_DIR / f"grid_{args.resolution}.obj"
    generate(path, args.resolution)
    size_mb = path.stat().st_size / 1e6
    precision = int(args.precision)

    print(
        f"\ntinyobjloader {tobj.__version__}  "
        f"file {size_mb:.1f} MB  precision {precision}  "
        f"threads {args.num_threads}\n"
    )

    before = rss_bytes()
    scene = tobj.load_obj(
        str(path), precision=precision, num_threads=args.num_threads
    )
    after = rss_bytes()
    (shape,) = scene.shapes
    print(
        f"loaded {len(scene.attrib.vertices):,} vertices, "
        f"{shape.mesh.num_faces:,} faces, "
        f"{shape.mesh.num_indices:,} corners "
        f"(RSS {before / 1e6:.0f} -> {after / 1e6:.0f} MB)"
    )
    del scene
    gc.collect()

    benchmark(
        "load_obj (file)",
        lambda: tobj.load_obj(
            str(path), precision=precision, num_threads=args.num_threads
        ),
        args.repeat,
    )

    data = path.read_bytes()
    benchmark(
        "load_obj_from_memory",
        lambda blob=data: tobj.load_obj_from_memory(
            blob, precision=precision, num_threads=args.num_threads
        ),
        args.repeat,
    )
    del data
    gc.collect()

    scene = tobj.load_obj(
        str(path), precision=precision, num_threads=args.num_threads
    )
    array_benchmarks(scene, max(args.repeat, 5))
    peak = rss_bytes()
    print(f"{'peak RSS':<28} {peak / 1e6:.1f} MB")
    del scene
    gc.collect()
    print(f"{'RSS after release':<28} {rss_bytes() / 1e6:.1f} MB")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
