"""API polish: compact reprs, friendly inputs and error context."""

import pytest
import tinyobjloader as tobj

from ._util import MODELS


def test_repr_is_compact():
    scene = tobj.load_obj(str(MODELS / "cube.obj"))
    text = repr(scene)
    assert text.startswith("ObjScene(shapes=")
    assert len(text) < 200
    assert "array" not in text and "memory at" not in text

    assert repr(scene.attrib).startswith("Attrib(vertices=8")
    shape = scene.shapes[0]
    assert repr(shape).startswith("Shape(name=")
    assert "Mesh(faces=" in repr(shape.mesh)
    assert repr(scene.materials[0]).startswith("Material(name=")


def test_materials_by_name():
    scene = tobj.load_obj(str(MODELS / "cornell_box.obj"))
    by_name = scene.materials_by_name
    assert set(by_name) == {material.name for material in scene.materials}
    assert by_name["red"].diffuse == pytest.approx((1.0, 0.0, 0.0), abs=1e-6)


def test_text_mtl_sources():
    obj = (
        "mtllib m.mtl\n"
        "v 0 0 0\nv 1 0 0\nv 0 1 0\n"
        "usemtl painted\nf 1 2 3\n"
    )
    mtl = "newmtl painted\nKd 0.8 0.2 0.1\n"
    scene = tobj.load_obj_from_memory(obj, mtl={"m.mtl": mtl})
    assert scene.materials[0].diffuse == pytest.approx((0.8, 0.2, 0.1), abs=1e-6)

    pairs = tobj.load_obj_from_memory(obj, mtl=[("m.mtl", mtl)])
    assert pairs.materials[0].name == "painted"


def test_parse_mtl_accepts_path():
    materials = tobj.parse_mtl(MODELS / "issue-248-texres-texopt.mtl")
    names = {material.name for material in materials}
    assert {"white", "red", "green", "blue"}.issubset(names)


def test_load_error_mentions_path():
    missing = MODELS / "definitely-not-here.obj"
    with pytest.raises(tobj.LoadError) as info:
        tobj.load_obj(str(missing))
    message = str(info.value)
    assert "while loading" in message
    assert "definitely-not-here.obj" in message
    assert not message.endswith("\n")


def test_tess_result_repr():
    result = tobj.tessellate([(0.0, 0.0, 0.0), (1.0, 0.0, 0.0), (1.0, 1.0, 0.0)])
    assert repr(result) == "TessResult(num_triangles=1, status='ok')"


MTLX = b"""newmtl painted
mtlx_surface shader open_pbr_surface
mtlx_node tex image color3
mtlx_input tex.file filename "paint 01.png"
mtlx_input shader.base_color color3 @tex
"""


def test_mtlx_connection_without_source_output_is_none():
    material = tobj.parse_mtlx(MTLX).materials[0]
    assert material.conns
    connection = material.conns[0]
    assert connection.src == "tex"
    assert connection.src_out is None
    assert repr(tobj.parse_mtlx(MTLX)) == "MtlxDoc(materials=1)"


def test_subd_and_skel_reprs():
    subd = tobj.parse_subd(
        tobj.load_obj(str(MODELS / "issue-400-num-face-vertices.obj"), triangulate=False).shapes[0]
    )
    assert repr(subd).startswith("SubdInfo(ok=")

    scene = tobj.load_obj_from_memory(
        b"v 0 0 0\nv 1 0 0\nv 0 1 0\nvw 0 0 1\nf 1 2 3\n"
        b"skel_joint root - 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1\n"
    )
    assert repr(tobj.parse_skel(scene)).startswith("SkelInfo(ok=")
