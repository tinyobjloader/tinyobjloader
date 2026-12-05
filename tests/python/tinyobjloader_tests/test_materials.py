"""Material fields: classic, PBR, texture options, extensions."""

import pytest

import tinyobjloader as tobj

from ._util import MODELS

MTL_OBJ = b"""mtllib m.mtl
v 0 0 0
v 1 0 0
v 0 1 0
usemtl white
f 1 2 3
"""

MTL = b"""newmtl white
Ka 0.1 0.2 0.3
Kd 1 1 1
Ks 0 0 0
Ns 42
Ni 1.5
d 0.75
illum 2
Pr 0.4
Pm 0.6
Ps 0.25
Pc 0.05
Pcr 0.1
aniso 0.3
anisor 15
map_Kd -texres 512 input.jpg
custom_thing 1 2 3
mtlx_surface shader open_pbr_surface
mtlx_node tex image color3
mtlx_input tex.file filename "paint 01.png"
mtlx_input shader.base_color color3 @tex
"""


@pytest.fixture()
def painted():
    scene = tobj.load_obj_from_memory(MTL_OBJ, mtl=MTL)
    (material,) = scene.materials
    return material


def test_scalar_fields(painted):
    assert painted.name == "white"
    assert painted.ambient == pytest.approx((0.1, 0.2, 0.3), abs=1e-6)
    assert painted.diffuse == pytest.approx((1.0, 1.0, 1.0), abs=1e-6)
    assert painted.shininess == pytest.approx(42.0)
    assert painted.ior == pytest.approx(1.5)
    assert painted.dissolve == pytest.approx(0.75)
    assert painted.illum == 2


def test_pbr_fields(painted):
    assert painted.roughness == pytest.approx(0.4, abs=1e-6)
    assert painted.metallic == pytest.approx(0.6, abs=1e-6)
    assert painted.sheen == pytest.approx(0.25, abs=1e-6)
    assert painted.clearcoat_thickness == pytest.approx(0.05, abs=1e-6)
    assert painted.clearcoat_roughness == pytest.approx(0.1, abs=1e-6)
    assert painted.anisotropy == pytest.approx(0.3, abs=1e-6)
    assert painted.anisotropy_rotation == pytest.approx(15.0, abs=1e-6)


def test_texture_option(painted):
    assert painted.diffuse_texname == "input.jpg"
    option = painted.texopt["diffuse"]
    assert option.texture_resolution == 512
    assert option.type == "none"
    assert option.blendu is True


def test_unknown_parameters(painted):
    assert painted.unknown_params == {"custom_thing": "1 2 3"}


def test_mtlx_lines(painted):
    assert painted.mtlx_lines == [
        "mtlx_surface shader open_pbr_surface",
        "mtlx_node tex image color3",
        'mtlx_input tex.file filename "paint 01.png"',
        "mtlx_input shader.base_color color3 @tex",
    ]


def test_parse_mtl_file():
    materials = tobj.parse_mtl((MODELS / "issue-248-texres-texopt.mtl").read_bytes())
    by_name = {m.name: m for m in materials}
    assert by_name["white"].diffuse_texname == "input.jpg"
    assert by_name["white"].texopt["diffuse"].texture_resolution == 512
    assert by_name["red"].diffuse == pytest.approx((1.0, 0.0, 0.0), abs=1e-6)


def test_cornell_box_materials():
    scene = tobj.load_obj(str(MODELS / "cornell_box.obj"))
    names = {m.name for m in scene.materials}
    assert {"white", "red", "green", "blue"}.issubset(names)
    red = next(m for m in scene.materials if m.name == "red")
    assert red.diffuse == pytest.approx((1.0, 0.0, 0.0), abs=1e-6)


def test_material_ids_are_face_aligned():
    scene = tobj.load_obj(str(MODELS / "cornell_box.obj"))
    for shape in scene.shapes:
        for material_id in shape.mesh.material_ids:
            assert -1 <= int(material_id) < len(scene.materials)
