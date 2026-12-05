#!/usr/bin/env python3
"""Benchmark loading large .obj files: wall time, throughput and peak RSS.

The fixture is a regular quad grid with positions, texcoords and normals
(``f a/a/a ...``), sized by ``--size-mb``. It is generated once and cached in
``$TINYOBJ_BENCH_DIR`` (default ``~/.cache/tinyobjloader-bench``; avoid a
tmpfs such as ``/tmp`` for multi-GB files, it is backed by RAM).

Every mode runs in a fresh subprocess so its peak RSS is its own:

    python tests/python/benchmarks/bench_load.py --size-mb 20
    python tests/python/benchmarks/bench_load.py --size-mb 1000 --repeat 3
    python tests/python/benchmarks/bench_load.py --size-mb 10000 --modes iter,load

Modes: ``load`` (single-threaded), ``load-mt`` (``num_threads=-1``),
``merged`` (load + ``ObjScene.merged()``), ``iter`` (``iter_load``, touching
every chunk's triangles).
"""

from __future__ import annotations

import argparse
import json
import math
import os
import resource
import statistics
import subprocess
import sys
import time
from pathlib import Path

CACHE_DIR = Path(
    os.environ.get(
        "TINYOBJ_BENCH_DIR", Path.home() / ".cache" / "tinyobjloader-bench"
    )
)
MODES = ("load", "load-mt", "merged", "iter")
# Bytes per grid cell (one vertex, texcoord, normal line + one quad), roughly.
BYTES_PER_CELL = 150


def generate(path: Path, resolution: int) -> None:
    """Write a resolution x resolution grid with vt/vn and quad faces."""
    if path.exists() and path.stat().st_size > 0:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    started = time.perf_counter()
    step = 1.0 / resolution
    with open(tmp, "w", buffering=1 << 24) as handle:
        write = handle.write
        for row in range(resolution):
            y = row * step
            write("".join(f"v {c * step:.6f} {y:.6f} 0.000000\n" for c in range(resolution)))
        for row in range(resolution):
            y = row * step
            write("".join(f"vt {c * step:.6f} {y:.6f}\n" for c in range(resolution)))
        write("vn 0 0 1\n")
        for row in range(resolution - 1):
            base = row * resolution + 1
            below = base + resolution
            write(
                "".join(
                    f"f {a}/{a}/1 {a + 1}/{a + 1}/1 {b + 1}/{b + 1}/1 {b}/{b}/1\n"
                    for a, b in zip(range(base, base + resolution - 1),
                                    range(below, below + resolution - 1))
                )
            )
    tmp.replace(path)
    print(
        f"generated {path} ({path.stat().st_size / 1e6:.0f} MB) "
        f"in {time.perf_counter() - started:.1f}s",
        flush=True,
    )


def peak_rss_mb() -> float:
    usage = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return usage / (1e6 if sys.platform == "darwin" else 1e3)


def child(mode: str, path: str, precision: int, chunk_mb: int) -> None:
    import tinyobjloader as tobj

    base_rss = peak_rss_mb()
    started = time.perf_counter()
    if mode == "iter":
        faces = 0
        for chunk in tobj.iter_load(path, precision=precision, chunk_bytes=chunk_mb << 20):
            faces += len(chunk.triangles())
    else:
        threads = -1 if mode == "load-mt" else 0
        scene = tobj.load(path, precision=precision, num_threads=threads)
        if mode == "merged":
            faces = scene.merged().num_faces
        else:
            faces = sum(shape.mesh.num_faces for shape in scene.shapes)
    elapsed = time.perf_counter() - started
    print(json.dumps({
        "seconds": elapsed,
        "faces": faces,
        "peak_rss_mb": peak_rss_mb(),
        "base_rss_mb": base_rss,
    }))


def run_mode(mode: str, path: Path, args) -> dict:
    out = subprocess.run(
        [sys.executable, __file__, "--child", mode, "--path", str(path),
         "--precision", str(args.precision), "--chunk-mb", str(args.chunk_mb)],
        check=True, capture_output=True, text=True,
    )
    return json.loads(out.stdout.strip().splitlines()[-1])


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--size-mb", type=float, default=20)
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--precision", type=int, choices=(32, 64), default=32)
    parser.add_argument("--chunk-mb", type=int, default=64)
    parser.add_argument("--modes", default=",".join(MODES))
    parser.add_argument("--child", choices=MODES, help=argparse.SUPPRESS)
    parser.add_argument("--path", help=argparse.SUPPRESS)
    args = parser.parse_args()

    if args.child:
        child(args.child, args.path, args.precision, args.chunk_mb)
        return 0

    resolution = max(2, int(math.sqrt(args.size_mb * 1e6 / BYTES_PER_CELL)))
    path = CACHE_DIR / f"grid_uv_{resolution}.obj"
    generate(path, resolution)
    size_mb = path.stat().st_size / 1e6
    print(f"file {path} {size_mb:.0f} MB, {(resolution - 1) ** 2 * 2:,} triangles, "
          f"precision {args.precision}, repeat {args.repeat} (median)")
    print(f"{'mode':<10} {'seconds':>9} {'MB/s':>8} {'peak RSS MB':>12} {'RSS/file':>9}")
    for mode in args.modes.split(","):
        runs = [run_mode(mode, path, args) for _ in range(args.repeat)]
        seconds = statistics.median(r["seconds"] for r in runs)
        rss = max(r["peak_rss_mb"] for r in runs)
        print(f"{mode:<10} {seconds:9.2f} {size_mb / seconds:8.0f} {rss:12.0f} "
              f"{rss / size_mb:9.2f}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
