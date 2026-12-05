"""Loading, triangulation and precision tests."""

import pytest
import tinyobjloader as tobj

from ._util import MODELS, flat, rows

TWO_QUADS = """
v 0 0 0
v 0 0 0
v 0 0 0
v 0 0 0
f 1 2 3 4
v 46.367584 82.676086 8.867414
v 46.524185 82.81955 8.825487
v 46.59864 83.086678 8.88121
v 46.461926 82.834091 8.953863
f 5 6 7 8
"""

MIXED_ARITY = """
v 0 1 1
v 0 2 2
v 0 3 3
v 0 4 4
v 0 5 5
f 1 2 3 4
f 1 4 5
"""


def test_face_vertices_two_quads_untriangulated():
    scene = tobj.loads(TWO_QUADS, triangulate=False)
    (shape,) = scene.shapes
    assert flat(shape.mesh.num_face_vertices) == [4, 4]
    assert rows(shape.mesh.indices) == [
        (0, -1, -1),
        (1, -1, -1),
        (2, -1, -1),
        (3, -1, -1),
        (4, -1, -1),
        (5, -1, -1),
        (6, -1, -1),
        (7, -1, -1),
    ]


def test_face_vertices_two_quads_triangulated():
    scene = tobj.loads(TWO_QUADS, triangulate=True)
    (shape,) = scene.shapes
    assert flat(shape.mesh.num_face_vertices) == [3, 3, 3, 3]
    assert len(shape.mesh.indices) == 12


def test_mixed_arity():
    scene = tobj.loads(MIXED_ARITY, triangulate=False)
    (shape,) = scene.shapes
    assert flat(shape.mesh.num_face_vertices) == [4, 3]

    scene = tobj.loads(MIXED_ARITY, triangulate=True)
    (shape,) = scene.shapes
    assert flat(shape.mesh.num_face_vertices) == [3, 3, 3]


def test_vertex_values():
    scene = tobj.loads(TWO_QUADS, triangulate=False)
    verts = rows(scene.attrib.vertices)
    assert len(verts) == 8
    assert verts[4] == pytest.approx((46.367584, 82.676086, 8.867414), abs=1e-5)


def test_issue_400_file_fixture():
    scene = tobj.load(str(MODELS / "issue-400-num-face-vertices.obj"), triangulate=False)
    (shape,) = scene.shapes
    assert flat(shape.mesh.num_face_vertices) == [4, 3, 3]


def test_load_cube_from_file():
    scene = tobj.load(str(MODELS / "cube.obj"))
    assert scene.errors == []
    assert scene.shapes
    assert len(scene.attrib.vertices) == 8
    total_corners = sum(len(s.mesh.num_face_vertices) for s in scene.shapes)
    for shape in scene.shapes:
        assert len(shape.mesh.indices) == shape.mesh.num_indices
        assert len(shape.mesh.num_face_vertices) == shape.mesh.num_faces
        assert len(shape.mesh.material_ids) == shape.mesh.num_faces
        assert len(shape.mesh.smoothing_group_ids) == shape.mesh.num_faces
    assert total_corners > 0


def test_precision_selection():
    f32 = tobj.load(str(MODELS / "cube.obj"), precision=32)
    f64 = tobj.load(str(MODELS / "cube.obj"), precision=64)
    assert len(f32.attrib.vertices) == len(f64.attrib.vertices)
    if hasattr(f32.attrib.vertices, "dtype"):
        assert f32.attrib.vertices.dtype.name == "float32"
        assert f64.attrib.vertices.dtype.name == "float64"
    else:
        assert f32.attrib.vertices.itemsize == 4
        assert f64.attrib.vertices.itemsize == 8
    assert f32.precision == 32 and f64.precision == 64


def test_precision_alias_and_validation():
    scene = tobj.load(str(MODELS / "cube.obj"), precision="float64")
    assert scene.precision == 64
    with pytest.raises(ValueError):
        tobj.load(str(MODELS / "cube.obj"), precision=16)


def test_memory_load_with_mtl_mapping():
    obj = b"""mtllib m.mtl
v 0 0 0
v 1 0 0
v 0 1 0
usemtl painted
f 1 2 3
"""
    mtl = b"newmtl painted\nKd 0.8 0.2 0.1\n"
    scene = tobj.loads(obj, mtl={"m.mtl": mtl})
    (shape,) = scene.shapes
    assert flat(shape.mesh.material_ids) == [0]
    (material,) = scene.materials
    assert material.name == "painted"
    assert material.diffuse == pytest.approx((0.8, 0.2, 0.1), abs=1e-6)


def test_vertex_colors():
    scene = tobj.load(str(MODELS / "cube-vertexcol.obj"))
    assert len(scene.attrib.colors) == len(scene.attrib.vertices)


def test_write_obj_roundtrip():
    scene = tobj.load(str(MODELS / "cube.obj"))
    text = tobj.write_obj(scene)
    assert text.startswith(b"v ")
    again = tobj.loads(text)
    assert len(again.attrib.vertices) == len(scene.attrib.vertices)
    assert sum(len(s.mesh.indices) for s in again.shapes) == sum(
        len(s.mesh.indices) for s in scene.shapes
    )


def test_closed_scene_still_usable_arrays():
    scene = tobj.load(str(MODELS / "cube.obj"))
    verts = scene.attrib.vertices
    scene.close()
    assert len(verts) == 8
    with pytest.raises(ValueError):
        tobj.write_obj(scene)


def test_context_manager():
    with tobj.load(str(MODELS / "cube.obj")) as scene:
        assert len(scene.shapes) > 0
    assert scene._capsule is None


def test_lines_and_points():
    obj = b"""v 0 0 0
v 1 0 0
v 0 1 0
l 1 2 3
p 1
f 1 2 3
"""
    scene = tobj.loads(obj)
    (shape,) = scene.shapes
    assert rows(shape.lines.indices) == [(0, -1, -1), (1, -1, -1), (2, -1, -1)]
    assert flat(shape.lines.num_line_vertices) == [3]
    assert shape.lines.num_lines == 1
    assert rows(shape.points.indices) == [(0, -1, -1)]


def test_freeform_summary():
    obj = b"v 0 0 0\ncstype bezier\ncurv 0 1 1 2\n"
    scene = tobj.loads(obj, freeform=True)
    info = scene.shapes[0].freeform
    assert info is not None
    assert info.num_curves == 1
    assert info.num_surfaces == 0

    plain = tobj.loads(b"v 0 0 0\nv 1 0 0\nv 0 1 0\nf 1 2 3\n")
    assert plain.shapes[0].freeform is None


def _write_grid(path, resolution):
    with open(path, "w", buffering=1 << 20) as handle:
        for row in range(resolution):
            handle.writelines(f"v {column} {row} 0\n" for column in range(resolution))
        for row in range(resolution - 1):
            base = row * resolution + 1
            below = base + resolution
            for column in range(resolution - 1):
                a = base + column
                handle.write(f"f {a} {a + 1} {below + column + 1} {below + column}\n")


def test_file_load_options_are_parsed():
    """Keyword options on the file path must not shift into each other."""
    scene = tobj.load(str(MODELS / "cube.obj"), triangulate=False)
    assert scene.shapes
    for shape in scene.shapes:
        assert flat(shape.mesh.num_face_vertices) == [4]

    assert len(tobj.load(str(MODELS / "cube.obj"), num_threads=0).shapes) > 0
    assert len(tobj.load(str(MODELS / "cube.obj"), num_threads=-1).shapes) > 0


def test_multithreaded_matches_singlethreaded(tmp_path):
    path = tmp_path / "grid128.obj"
    _write_grid(path, 128)

    single = tobj.load(str(path))
    threaded = tobj.load(str(path), num_threads=-1)

    assert flat(single.attrib.vertices) == flat(threaded.attrib.vertices)
    assert rows(single.shapes[0].mesh.indices) == rows(threaded.shapes[0].mesh.indices)


def test_non_ascii_path(tmp_path):
    import shutil

    folder = tmp_path / "モデル ü"
    folder.mkdir()
    for name in ("cube.obj", "cube.mtl"):
        shutil.copy(MODELS / name, folder / name)
    scene = tobj.load(folder / "cube.obj")
    reference = tobj.load(MODELS / "cube.obj")
    assert len(scene.attrib.vertices) == len(reference.attrib.vertices)
    assert [m.name for m in scene.materials] == [m.name for m in reference.materials]
    assert len(scene.materials) > 0
