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
    scene = tobj.load_obj(str(MODELS / "cube.obj"))
    for name in ("vertices", "normals", "texcoords", "colors", "vertex_weights"):
        assert isinstance(getattr(scene.attrib, name), memoryview), name
    mesh = scene.shapes[0].mesh
    assert isinstance(mesh.indices, memoryview)
    assert isinstance(mesh.num_face_vertices, memoryview)
    assert isinstance(mesh.material_ids, memoryview)


def test_shapes_and_dtypes():
    scene = tobj.load_obj(str(MODELS / "cube.obj"), precision=64)
    assert scene.attrib.vertices.shape == (8, 3)
    assert scene.attrib.vertices.format == "d"
    assert scene.attrib.vertices.itemsize == 8
    assert scene.shapes[0].mesh.indices.shape == (6, 3)
    assert scene.shapes[0].mesh.indices.format == "i"
    assert scene.shapes[0].mesh.num_face_vertices.format == "I"


def test_lengths():
    scene = tobj.load_obj(str(MODELS / "issue-400-num-face-vertices.obj"), triangulate=False)
    (shape,) = scene.shapes
    assert flat(shape.mesh.num_face_vertices) == [4, 3, 3]
    assert len(shape.mesh.indices) == 10


def test_empty_views_keep_their_numeric_format():
    scene = tobj.load_obj(str(MODELS / "cube.obj"))
    assert scene.attrib.normals.format == "f"
    assert scene.attrib.normals.itemsize == 4
    assert len(scene.attrib.normals) == 0
    wide = tobj.load_obj(str(MODELS / "cube.obj"), precision=64)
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
