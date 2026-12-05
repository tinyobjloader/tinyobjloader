"""Tessellation, subdivision tags, skeletons and MaterialX."""

import math

import pytest

import tinyobjloader as tobj

from ._util import MODELS, flat, rows

SQUARE = [(0.0, 0.0, 0.0), (1.0, 0.0, 0.0), (1.0, 1.0, 0.0), (0.0, 1.0, 0.0)]
CONCAVE = [
    (0.0, 0.0, 0.0),
    (2.0, 0.0, 0.0),
    (2.0, 2.0, 0.0),
    (1.0, 0.5, 0.0),
    (0.0, 2.0, 0.0),
]


def test_square():
    result = tobj.tessellate(SQUARE)
    assert result.status == "ok"
    assert result.num_triangles == 2
    assert rows(result.indices) == [(0, 1, 2), (0, 2, 3)]


def test_concave():
    result = tobj.tessellate(CONCAVE)
    assert result.ok
    assert result.num_triangles == 3
    assert len(rows(result.indices)) == 3


def test_flags():
    fan = tobj.tessellate(SQUARE, force_fan=True)
    assert rows(fan.indices) == [(0, 1, 2), (0, 2, 3)]
    convex = tobj.tessellate(SQUARE, assume_convex=True)
    assert convex.num_triangles == 2
    normal = tobj.tessellate(SQUARE, normal=(0.0, 0.0, 1.0))
    assert normal.ok


def test_degenerate_and_invalid():
    degenerate = tobj.tessellate([(0.0, 0.0, 0.0), (1.0, 0.0, 0.0), (2.0, 0.0, 0.0)])
    assert degenerate.status == "degenerate_besteffort"
    assert degenerate.num_triangles == 1

    invalid = tobj.tessellate([(0.0, 0.0, 0.0), (1.0, 0.0, 0.0)])
    assert invalid.status == "invalid"
    assert invalid.num_triangles == 0
    assert len(invalid.indices) == 0


def test_non_finite_is_invalid():
    result = tobj.tessellate([(0.0, 0.0, 0.0), (math.nan, 0.0, 0.0), (0.0, 1.0, 0.0)])
    assert result.status == "invalid"


SUBD_OBJ = b"""
v 0 0 0
v 1 0 0
v 1 1 0
v 0 1 0
g quad
f 1 2 3 4
t scheme 0/0/1 catmark
t interpolateboundary 1/0/0 2
t crease 4/2/0 0 1 2 1 2.5 -1
t corner 1/1/0 3 10
t hole 1/0/0 0
g bad
f 1 2 3
t crease 2/1/0 0 3 1
"""


def test_subd_tags():
    scene = tobj.load_obj_from_memory(SUBD_OBJ, triangulate=False)
    quad, bad = scene.shapes

    info = tobj.parse_subd(quad)
    assert info.ok and info.errors == []
    assert info.scheme == "catmark"
    assert info.interpolate_boundary == 2
    assert info.fvar_interpolate_boundary is None
    assert info.creases == [(0, 1, 2.5), (1, 2, 0.0)]
    assert info.corners == [(3, 10.0)]
    assert info.holes == [0]
    assert info.canonical.splitlines()[0] == b"t scheme 0/0/1 catmark"

    bad_info = tobj.parse_subd(bad)
    assert not bad_info.ok
    assert bad_info.errors == ["crease: not an edge of the mesh"]


def test_subd_accepts_mesh():
    scene = tobj.load_obj_from_memory(SUBD_OBJ, triangulate=False)
    assert tobj.parse_subd(scene.shapes[0].mesh).ok


SKEL_OBJ = b"""
skel_joint hips - 1 0 0 0 0 1 0 0 0 0 1 0 0 1 0 1
skel_joint head hips
skel_rest head 1 0 0 0 0 1 0 0 0 0 1 0 0 0.5 0 1
skel_lib rig.fbx
v 0 0 0
v 0 1 0
v 1 0 0
vw 0 0 1
vw 1 1 1
f 1 2 3
"""


def test_skeletons():
    scene = tobj.load_obj_from_memory(SKEL_OBJ)
    info = tobj.parse_skel(scene)
    assert info.ok and info.errors == []
    assert [joint.name for joint in info.joints] == ["hips", "head"]
    assert info.joints[1].parent == 0
    assert info.joints[0].bind[13] == pytest.approx(1.0)
    assert info.joints[1].bind is None
    assert info.joints[1].rest[13] == pytest.approx(0.5)
    assert info.lib == "rig.fbx" and info.anim is None

    skin = scene.attrib.skin_weights
    assert len(skin) == 2
    assert skin[0] == (0, {0: 1.0})
    assert skin.max_joint_id == 1


def test_skeleton_joint_id_mismatch():
    scene = tobj.load_obj_from_memory(SKEL_OBJ.replace(b"vw 1 1 1", b"vw 1 2 1"))
    info = tobj.parse_skel(scene)
    assert not info.ok
    assert info.errors == ["vw: joint id without a skel_joint"]


MTLX = b"""newmtl painted
mtlx_surface shader open_pbr_surface
mtlx_node tex image color3
mtlx_input tex.file filename "paint 01.png"
mtlx_input shader.base_color color3 @tex
"""


def test_mtlx_parse():
    doc = tobj.parse_mtlx(MTLX)
    (material,) = doc.materials
    assert material.name == "painted"
    assert material.ext and material.ok and material.errors == []
    assert material.surface == [("shader", "open_pbr_surface")]
    assert [(node.name, node.category, node.type) for node in material.nodes] == [
        ("tex", "image", "color3")
    ]
    assert [(item.node, item.port, item.value) for item in material.inputs] == [
        ("tex", "file", "paint 01.png")
    ]


def test_mtlx_render():
    xml = tobj.mtlx_render(MTLX, "xml")
    assert xml.startswith(b"<?xml")
    assert b"painted" in xml
    canonical = tobj.mtlx_render(MTLX, "mtl")
    assert canonical.startswith(b"newmtl painted")
    with pytest.raises(ValueError):
        tobj.mtlx_render(MTLX, "nonsense")


def test_write_obj_output_shape():
    scene = tobj.load_obj(str(MODELS / "cube.obj"))
    text = tobj.write_obj(scene)
    lines = text.decode().splitlines()
    assert any(line.startswith("v ") for line in lines)
    assert any(line.startswith("f ") for line in lines)
    assert sum(len(s.mesh.num_face_vertices) for s in scene.shapes) > 0
