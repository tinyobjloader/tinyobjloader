"""Chunked loading (iter_load), merged meshes and triangle helpers."""

import gzip
import io

import pytest
import tinyobjloader as tobj

from ._util import MODELS

np = pytest.importorskip("numpy")

RELATIVE = b"""o first
usemtl red
v 0 0 0
v 1 0 0
v 1 1 0
v 0 1 0
vn 0 0 1
vt 0 0
f 1/1/1 2/1/1 3/1/1 4/1/1
g second
usemtl blue
v 2 0 0
v 2 1 0
f -2 -1 -4
usemtl red
f 1 3 -1
"""


def gather(chunks):
    vertices = np.concatenate([c.vertices for c in chunks])
    triangles = np.concatenate([c.triangles() for c in chunks])
    material_ids = np.concatenate([c.material_ids for c in chunks])
    return vertices, triangles, material_ids


@pytest.mark.parametrize("chunk_bytes", [1, 7, 64, 1 << 20])
def test_iter_load_matches_load(chunk_bytes):
    chunks = list(tobj.iter_load(io.BytesIO(RELATIVE), chunk_bytes=chunk_bytes))
    vertices, triangles, material_ids = gather(chunks)
    merged = tobj.loads(RELATIVE).merged()
    assert np.array_equal(vertices, tobj.loads(RELATIVE).attrib.vertices)
    assert np.array_equal(triangles, merged.triangles())
    names = chunks[-1].material_names
    assert names == ("red", "blue")
    assert [names[m] for m in material_ids] == ["red", "red", "blue", "red"]
    assert chunks[-1].group_names == ("first", "second")
    assert sum(c.byte_length for c in chunks) == len(RELATIVE)


def test_iter_load_offsets_are_global():
    chunks = [c for c in tobj.iter_load(io.BytesIO(RELATIVE), chunk_bytes=1) if len(c.vertices)]
    seen = 0
    for chunk in chunks:
        assert chunk.vertex_offset == seen
        seen += len(chunk.vertices)
    assert seen == 6


def test_iter_load_path_and_gzip(tmp_path):
    path = MODELS / "cube.obj"
    from_path = gather(list(tobj.iter_load(path, chunk_bytes=100)))
    gz = tmp_path / "cube.obj.gz"
    gz.write_bytes(gzip.compress(path.read_bytes()))
    with gzip.open(gz, "rb") as handle:
        from_gzip = gather(list(tobj.iter_load(handle, chunk_bytes=100)))
    for a, b in zip(from_path, from_gzip):
        assert np.array_equal(a, b)
    scene = tobj.load(path)
    assert np.array_equal(from_path[0], scene.attrib.vertices)
    assert len(from_path[1]) == scene.merged().num_faces


def test_iter_load_without_triangulation_keeps_polygons():
    chunks = list(tobj.iter_load(io.BytesIO(RELATIVE), triangulate=False))
    assert list(np.concatenate([c.num_face_vertices for c in chunks])) == [4, 3, 3]
    with pytest.raises(ValueError):
        chunks[0].triangles()


def test_iter_load_precision_and_colors():
    data = b"v 0 0 0\nv 1 0 0 1 0 0\nv 0 1 0\nf 1 2 3\n"
    (chunk,) = tobj.iter_load(io.BytesIO(data), precision=64)
    assert chunk.vertices.dtype == np.float64
    assert chunk.colors.tolist() == [[1, 1, 1], [1, 0, 0], [1, 1, 1]]


def test_merged_concatenates_shapes():
    scene = tobj.load(MODELS / "cornell_box.obj")
    merged = scene.merged()
    assert len(merged.shape_face_offsets) == len(scene.shapes) + 1
    expected = np.concatenate([shape.mesh.indices for shape in scene.shapes])
    assert np.array_equal(merged.indices, expected)
    for i, shape in enumerate(scene.shapes):
        lo, hi = merged.shape_face_offsets[i : i + 2]
        assert np.array_equal(merged.material_ids[lo:hi], shape.mesh.material_ids)


def test_triangles_and_split_by_material():
    mesh = tobj.load(MODELS / "cornell_box.obj").merged()
    tris = mesh.triangles()
    assert tris.shape == (mesh.num_faces, 3)
    parts = mesh.split_by_material()
    assert sum(len(p) for p in parts.values()) == mesh.num_faces
    quads = tobj.loads(RELATIVE, triangulate=False).shapes[0].mesh
    with pytest.raises(ValueError):
        quads.triangles()


def test_shapes_are_lazy_and_cached():
    scene = tobj.load(MODELS / "cornell_box.obj")
    assert scene.shape_names == [s.name for s in scene.shapes]
    assert scene.shapes[0] is scene.shapes[0]
    assert scene.shapes[-1] is scene.shapes[len(scene.shapes) - 1]
    with pytest.raises(IndexError):
        scene.shapes[len(scene.shapes)]


def test_write_obj_to_path(tmp_path):
    scene = tobj.loads(RELATIVE)
    out = tmp_path / "out.obj"
    assert tobj.write_obj(scene, out) is None
    assert out.read_bytes() == tobj.write_obj(scene)


@pytest.mark.parametrize("eol", [b"\n", b"\r\n", b"\r"])
@pytest.mark.parametrize("chunk_bytes", [1, 2, 5, 13])
def test_iter_load_line_endings(eol, chunk_bytes):
    data = RELATIVE.replace(b"\n", eol)
    chunks = list(tobj.iter_load(io.BytesIO(data), chunk_bytes=chunk_bytes))
    vertices, triangles, material_ids = gather(chunks)
    reference = tobj.loads(RELATIVE)
    assert np.array_equal(vertices, reference.attrib.vertices)
    assert np.array_equal(triangles, reference.merged().triangles())
    assert sum(c.byte_length for c in chunks) == len(data)
    # windows stay bounded instead of accumulating the whole file
    assert len(chunks) > 1


def test_iter_load_rejects_text_files():
    with pytest.raises(TypeError, match="binary"):
        list(tobj.iter_load(io.StringIO(RELATIVE.decode())))


def test_iter_load_names_are_per_chunk_snapshots():
    chunks = list(tobj.iter_load(io.BytesIO(RELATIVE), chunk_bytes=1))
    assert chunks[0].material_names == ()
    assert chunks[-1].material_names == ("red", "blue")


def test_stream_state_refuses_use_after_failure():
    from tinyobjloader import _core

    state = _core.stream_new_f()
    with pytest.raises(tobj.LoadError):
        _core.stream_feed_f(state, b"usemtl a\nf 1 2 3 x" + b"9" * (1 << 25) + b"\n")
    with pytest.raises(RuntimeError, match="unusable"):
        _core.stream_feed_f(state, b"v 0 0 0\n")


@pytest.mark.skipif(
    __import__("sysconfig").get_config_var("Py_GIL_DISABLED"),
    reason="free-threaded builds use deferred refcounts for types",
)
def test_buffers_do_not_leak_type_references():
    import gc
    import sys

    from tinyobjloader import _core

    before = sys.getrefcount(_core._Buffer)
    for _ in range(200):
        tobj.loads(RELATIVE).merged()
    gc.collect()
    assert sys.getrefcount(_core._Buffer) - before < 10
