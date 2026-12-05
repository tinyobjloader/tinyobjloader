"""The numpy-free contract: arrays are plain memoryviews.

This module is skipped when numpy is installed; CI runs it in a dedicated
venv without numpy so the zero-dependency path is actually exercised.
"""

import importlib.util

import pytest
import tinyobjloader as tobj

from ._util import MODELS, flat

pytestmark = pytest.mark.skipif(
    importlib.util.find_spec("numpy") is not None,
    reason="numpy is installed; run this in a numpy-free environment",
)


def test_arrays_are_memoryviews():
    scene = tobj.load(str(MODELS / "cube.obj"))
    for name in ("vertices", "normals", "texcoords", "colors", "vertex_weights"):
        assert isinstance(getattr(scene.attrib, name), memoryview), name
    mesh = scene.shapes[0].mesh
    assert isinstance(mesh.indices, memoryview)
    assert isinstance(mesh.num_face_vertices, memoryview)
    assert isinstance(mesh.material_ids, memoryview)


def test_shapes_and_dtypes():
    scene = tobj.load(str(MODELS / "cube.obj"), precision=64)
    assert scene.attrib.vertices.shape == (8, 3)
    assert scene.attrib.vertices.format == "d"
    assert scene.attrib.vertices.itemsize == 8
    assert scene.shapes[0].mesh.indices.shape == (6, 3)
    assert scene.shapes[0].mesh.indices.format == "i"
    assert scene.shapes[0].mesh.num_face_vertices.format == "I"


def test_lengths():
    scene = tobj.load(str(MODELS / "issue-400-num-face-vertices.obj"), triangulate=False)
    (shape,) = scene.shapes
    assert flat(shape.mesh.num_face_vertices) == [4, 3, 3]
    assert len(shape.mesh.indices) == 10


def test_empty_views_keep_their_numeric_format():
    scene = tobj.load(str(MODELS / "cube.obj"))
    assert scene.attrib.normals.format == "f"
    assert scene.attrib.normals.itemsize == 4
    assert len(scene.attrib.normals) == 0
    wide = tobj.load(str(MODELS / "cube.obj"), precision=64)
    assert wide.attrib.normals.format == "d"


def test_tessellate_converts_precision():
    import array

    result = tobj.tessellate(
        array.array("f", [0, 0, 0, 1, 0, 0, 0, 1, 0]), precision=64
    )
    assert result.ok
    assert result.indices.format == "I"


def test_tessellate_without_numpy():
    result = tobj.tessellate([(0.0, 0.0, 0.0), (1.0, 0.0, 0.0), (1.0, 1.0, 0.0), (0.0, 1.0, 0.0)])
    assert isinstance(result.indices, memoryview)
    assert result.indices.shape == (2, 3)
    assert result.num_triangles == 2


def test_iter_load_and_merged_without_numpy():
    import io

    data = b"v 0 0 0\nv 1 0 0\nv 1 1 0\nv 0 1 0\nf 1 2 3 4\n"
    chunks = list(tobj.iter_load(io.BytesIO(data), chunk_bytes=8))
    assert sum(len(c.vertices) for c in chunks) == 4
    tris = [t for c in chunks for t in c.triangles()]
    assert tris == [(0, 1, 2), (0, 2, 3)]
    merged = tobj.loads(data).merged()
    assert merged.triangles() == [(0, 1, 2), (0, 2, 3)]
    assert list(merged.shape_face_offsets) == [0, 2]


def test_iter_load_edge_cases_without_numpy():
    import io

    data = b"v 0 0 0\nv 1 0 0 1 0 0\nv 1 1 0\nf 1 2 3\n"
    chunks = list(tobj.iter_load(io.BytesIO(data), chunk_bytes=8, precision=64))
    assert all(c.vertices.format == "d" for c in chunks)
    colored = [c for c in chunks if len(c.colors)]
    assert [c.colors.tolist() for c in colored] == [[[1.0, 0.0, 0.0]]]
    assert list(tobj.iter_load(io.BytesIO(b""))) == []
    # The unterminated last line arrives as its own final chunk.
    parts = list(tobj.iter_load(io.BytesIO(b"v 0 0 0\nv 1 0 0\nv 1 1 0\nv 0 1 0\nf 1 2 3 4"),
                                triangulate=False))
    assert [n for c in parts for n in c.num_face_vertices.tolist()] == [4]
    assert sum(len(c.vertices) for c in parts) == 4
    try:
        tobj.loads(data).merged().split_by_material()
    except RuntimeError:
        pass
    else:
        raise AssertionError("split_by_material should need numpy")
    assert tobj.loads(b"").merged().triangles() == []
