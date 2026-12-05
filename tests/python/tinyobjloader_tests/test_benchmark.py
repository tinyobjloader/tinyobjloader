"""Opt-in benchmark: load ~1M triangles and touch the arrays.

Skipped unless ``TINYOBJ_BENCH=1`` because it is slow and disk-heavy.
``TINYOBJ_BENCH_RES`` overrides the grid resolution (708 ~= 1M triangles).
Run with ``-s`` to see the timings.
"""

import os
import time

import pytest
import tinyobjloader as tobj

RESOLUTION = int(os.environ.get("TINYOBJ_BENCH_RES", "708"))

pytestmark = pytest.mark.skipif(
    os.environ.get("TINYOBJ_BENCH") != "1",
    reason="set TINYOBJ_BENCH=1 to run the 1M-triangle benchmark",
)


def _write_grid(path, resolution):
    with open(path, "w", buffering=1 << 20) as handle:
        write = handle.write
        for row in range(resolution):
            for column in range(resolution):
                write(f"v {column} {row} 0\n")
        for row in range(resolution - 1):
            base = row * resolution + 1
            below = base + resolution
            for column in range(resolution - 1):
                a = base + column
                write(f"f {a} {a + 1} {below + column + 1} {below + column}\n")


def _timed(label, func):
    started = time.perf_counter()
    value = func()
    print(f"\n{label}: {time.perf_counter() - started:.3f}s")
    return value


def test_benchmark_grid(tmp_path):
    path = tmp_path / f"grid_{RESOLUTION}.obj"
    _write_grid(path, RESOLUTION)
    expected_vertices = RESOLUTION * RESOLUTION
    expected_triangles = 2 * (RESOLUTION - 1) ** 2
    print(f"\nfixture: {path} ({path.stat().st_size / 1e6:.1f} MB)")

    scene = _timed("load_obj", lambda: tobj.load_obj(str(path)))
    shape = scene.shapes[0]
    assert len(scene.attrib.vertices) == expected_vertices
    assert shape.mesh.num_faces == expected_triangles
    assert shape.mesh.num_indices == 3 * expected_triangles

    vertices = scene.attrib.vertices
    indices = shape.mesh.indices
    if hasattr(vertices, "sum"):
        _timed("vertex access", lambda: float(vertices[:, 2].sum()))
        _timed("corner access", lambda: int(indices[:, 0].sum()))
    else:
        _timed("vertex access", lambda: sum(vertices[i] for i in range(0, len(vertices), 3)))
        _timed("corner access", lambda: sum(indices[i] for i in range(0, len(indices), 3)))

    threaded = _timed(
        "load_obj (num_threads=-1)",
        lambda: tobj.load_obj(str(path), num_threads=-1),
    )
    assert len(threaded.attrib.vertices) == expected_vertices
    assert threaded.shapes[0].mesh.num_faces == expected_triangles
    assert sum(threaded.shapes[0].mesh.num_face_vertices) == sum(
        shape.mesh.num_face_vertices
    )
