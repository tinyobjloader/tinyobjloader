# tinyobjloader (Python)

Lightweight Python bindings for [tinyobjloader](https://github.com/tinyobjloader/tinyobjloader),
built directly on the pure-C11 loader with the CPython C API.

* **Stable ABI**: one `cp311-abi3` wheel runs on CPython 3.11 and newer.
* **Free-threaded**: dedicated `cp314t` wheels run without the GIL
  (the module declares `Py_MOD_GIL_NOT_USED`), and parsing releases the GIL.
* **NumPy optional**: the extension returns zero-copy, read-only `memoryview`
  objects; if numpy is importable they are wrapped in `numpy.ndarray` views.
  NumPy is never needed to build or to load a mesh.
* **float32 or float64**, selected per load.
* Tessellation, subdivision tags, skeletons/skinning, MaterialX-in-MTL and a
  canonical `.obj` writer ship in the same module.

```bash
python -m pip install tinyobjloader            # add [numpy] to pull numpy in
```

## Quick start

```python
import tinyobjloader as tobj

scene = tobj.load("model.obj")                # float32 by default
print(scene.attrib.vertices.shape)            # (num_vertices, 3)

mesh = scene.merged()                         # every shape's faces, one copy
print(mesh.triangles().shape)                 # (num_triangles, 3) vertex ids
print(mesh.shape_face_offsets)                # faces of shape i: [o[i], o[i+1])

for shape in scene.shapes:                    # built lazily on first access
    print(shape.name)
    print(shape.mesh.indices.shape)           # (num_corners, 3) int32
    print(shape.mesh.num_face_vertices)       # uint32 per face
    print(shape.mesh.material_ids)            # int32 per face, -1 = none

for material in scene.materials:
    print(material.name, material.diffuse, material.diffuse_texname)
    print(material.texopt["diffuse"].texture_resolution)

print(scene.warnings, scene.errors)
```

Loading from memory, with `.mtl` sidecars supplied in memory:

```python
with open("model.obj", "rb") as f:
    obj = f.read()
mtl = {"model.mtl": open("model.mtl", "rb").read()}
scene = tobj.loads(obj, mtl=mtl)            # bytes-like (no copy) or str

materials = tobj.parse_mtl("model.mtl")      # a path-like object is accepted
```

`mtl` accepts a single blob, a mapping of `name -> contents`, or a sequence of
`(name, contents)` pairs; contents may be bytes or `str` (encoded as UTF-8).
Names are matched case-insensitively against the `mtllib` line's basename.

## Streaming very large files

`load` keeps the whole scene in memory (about 12 bytes per face corner plus
the attribute arrays). For files that do not fit, `iter_load` parses a window
at a time, so memory stays proportional to `chunk_bytes`:

```python
import numpy as np

for chunk in tobj.iter_load("huge.obj", chunk_bytes=64 << 20):
    chunk.vertices        # (n, 3) vertices defined in this window
    chunk.vertex_offset   # global id of chunk.vertices[0]
    chunk.triangles()     # (F, 3) global, 0-based vertex ids
    chunk.material_ids    # index into chunk.material_names (-1 = none)
```

The source may also be a binary file object such as `gzip.open(path, "rb")`.
Streaming covers `v`/`vn`/`vt`/`f`/`g`/`o`/`usemtl`; polygons are
fan-triangulated (the full loader's robust tessellator needs every vertex in
memory), and lines, points, materials, tags and skinning are only available
from `load`.

## Migrating from the pybind11 binding (2.0.0rc13 and earlier)

Releases up to `2.0.0rc13` shipped a pybind11 binding modelled on the C++
`ObjReader`. That API is gone; there is no compatibility shim.

| pybind11 binding | this package |
| --- | --- |
| `reader = tinyobjloader.ObjReader()`; `reader.ParseFromFile(path, config)` | `scene = tobj.load(path, ...)` |
| `reader.ParseFromString(obj_text, mtl_text)` | `tobj.loads(obj_text, mtl=mtl_text)` |
| `ObjReaderConfig().triangulate` / `.vertex_color` | `triangulate=` / `vertex_colors=` keywords |
| `ObjReaderConfig().mtl_search_path` | not needed: `.mtl` files resolve next to the `.obj`; pass `mtl=` to `loads` for in-memory sidecars |
| `reader.Valid()`, `reader.Error()`, `reader.Warning()` | failures raise `tobj.LoadError`; warnings in `scene.warnings` |
| `reader.GetAttrib()`, `GetShapes()`, `GetMaterials()` | `scene.attrib`, `scene.shapes`, `scene.materials` |
| `attrib.numpy_vertices()` (flat) | `scene.attrib.vertices` (`(N, 3)`, already a numpy view) |
| `mesh.numpy_indices()` (flat `v, vn, vt` triples) | `mesh.indices` (`(N, 3)` columns `v, vn, vt`), or `mesh.vertex_indices` |
| `mesh.indices[i].vertex_index` (`index_t` objects) | `mesh.indices[i, 0]` |
| `material.GetCustomParameter(key)` | `material.unknown_params[key]` |

Note the column order of `mesh.indices`: vertex, **normal**, texcoord, the
same as the C `tobj_index` struct.

## Numbers, arrays and lifetimes

`precision=32` (default) or `precision=64` picks the loader's float or double
family. Aliases (`"f4"`, `"f8"`, `"float64"`, ...) are accepted.

Every array is a **read-only zero-copy view** of the loaded scene:

* with numpy installed: a `numpy.ndarray` (`float32`/`float64`, `int32`,
  `uint32`);
* without numpy: a one- or two-dimensional `memoryview` (empty arrays are
  one-dimensional, since CPython cannot cast a zero-length view to a 2-D shape).

Views keep the loaded scene alive. `ObjScene.close()` only drops the scene's own
reference, so arrays you are still holding remain valid. Arrays are read-only by
design; copy them (e.g. `np.array(view)`) before mutating.

## Loading options

`load` / `loads` take keyword-only options (a misspelled one is a `TypeError`):

| option | default | meaning |
| --- | --- | --- |
| `precision` | `32` | `32` (float32) or `64` (float64) |
| `triangulate` | `True` | triangulate n-gons during the load |
| `vertex_colors` | `True` | store per-vertex RGB when present |
| `vertex_color_fallback` | `True` | fill vertices without color as white |
| `freeform` | `False` | parse and retain `curv`/`surf`/... records |
| `num_threads` | `None` | `None` uses the default (see Performance); `0` is the single-threaded verified core, `-1` all cores, `N` N threads |
| `limits` | `None` | a `tobj.Limits(max_vertices=..., max_input_bytes=..., ...)`; `0` fields keep the loader default |

`load_obj` / `load_obj_from_memory` (names from the 2.0.0 release candidates) still
work, emit a `DeprecationWarning`, and accept the old option names.

Errors raise `tinyobjloader.LoadError` with the loader's message; file loads
include the path (`I/O error (while loading 'model.obj')`), and non-fatal issues
land in `scene.warnings`.

## Extensions

### Tessellation

`tobj.tessellate(points, normal=None, assume_convex=False, force_fan=False)`
triangulates one polygon ring (concave, collinear, non-planar and
self-intersecting input included). `points` is an `(n, 3)` float array or a
sequence of triples. The result is a `TessResult` with ring-local indices:

```python
result = tobj.tessellate([(0,0,0), (1,0,0), (1,1,0), (0,1,0)])
result.indices        # (num_triangles, 3) uint32
result.status         # "ok" / "degenerate_besteffort" / "invalid" / "oom"
result.num_triangles
```

### Subdivision tags

```python
scene = tobj.load("quad.obj", triangulate=False)   # tags need raw faces
info = tobj.parse_subd(scene.shapes[0])
info.ok, info.errors, info.scheme, info.creases, info.corners, info.holes
info.canonical        # bytes, canonical `t` lines
```

### Skeletons / skinning

```python
info = tobj.parse_skel(scene)
info.joints[0].name, info.joints[0].parent, info.joints[0].bind
scene.attrib.skin_weights[0]        # (vertex_id, {joint_id: weight})
scene.attrib.skin_weights.max_joint_id
scene.attrib.skel_lines
```

### MaterialX-in-MTL

```python
doc = tobj.parse_mtlx(open("model.mtl").read())
doc.materials[0].nodes, doc.materials[0].inputs, doc.materials[0].conns
xml = tobj.mtlx_render(open("model.mtl").read(), fmt="xml")   # or "mtl", "dump"
```

### Writing `.obj`

```python
text = tobj.write_obj(scene)     # bytes, canonical Wavefront .obj
tobj.write_obj(scene, "out.obj") # or straight to a file
```

Only mesh topology is written (`v`, `vt`, `vn`, `g`, `usemtl`, `s`, `f`, plus
per-shape `t` lines); `.mtl` files, polylines and free-form geometry are not.

## Performance

Wheels are built with the loader's file features enabled:

* **mmap** file loads map the `.obj` instead of copying it into the heap, which
  lowers peak memory for large scenes (POSIX; Windows falls back to stdio);
* **SIMD** newline scanning (x86 SSE2/AVX2, AArch64 NEON, scalar elsewhere);
* the **threaded prepass** is compiled in and stays opt-in at run time.

Choosing a loading mode for large files (`bench_load.py`, quad grid with
`vt`/`vn`, float32, x86_64 with all cores busy with another workload, so an
idle machine will be faster):

| mode | 115 MB file | 817 MB file | 4.3 GB file | peak RSS (large files) |
| --- | --- | --- | --- | --- |
| `load(num_threads=0)` (default) | 2.1 s | 13.4 s | 67 s | ~1.0-1.1x file |
| `load(num_threads=-1)` | 0.7 s | 4.5 s | 23 s | ~2.3-2.4x file |
| `iter_load(chunk_bytes=64 MB)` | 1.0 s | 6.8 s | | ~350-500 MB, flat |

`iter_load` also streamed an 11.3 GB file (173M triangles) in 75 s at ~380 MB.
Small files show higher ratios because the interpreter and numpy alone take
tens of MB.

* `num_threads=0` runs the formally verified core. It parses the file in
  8 MiB newline-aligned windows, returns each window's file pages to the OS
  once parsed, and hands its arrays to the scene without copying, so the
  peak is essentially the loaded scene.
* `num_threads=-1` / `N` uses the threaded dispatcher. It is faster but keeps
  the whole file mapped, ignores `vw` skin weights and accepts some malformed
  input that the verified core rejects, so it is not the default.
* `iter_load` never holds more than about one window, whatever the file size.

```bash
python tests/python/benchmarks/bench_load.py --size-mb 1000 --repeat 3
python tests/python/benchmarks/bench_load.py --size-mb 10000 --modes iter
```

Fixtures are cached in `$TINYOBJ_BENCH_DIR` (default
`~/.cache/tinyobjloader-bench`); avoid a RAM-backed `/tmp` for multi-GB files.
Each mode runs in its own process so the reported peak RSS is its own.
`TINYOBJ_BENCH=1 pytest -q -s` runs a small load benchmark as a test.

## Free-threaded Python

On `cp314t` the module opts out of the GIL, and the parse itself
releases it on regular builds too, so loading from several threads scales. All
state lives in the returned scene object; the module keeps no globals.

## Building

Wheels are produced from the repository root:

```bash
python -m build --wheel
# or: cibuildwheel --only cp311-manylinux_x86_64 .
cd tests/python && uv run --project . pytest -q
```

The extension compiles `tiny_obj_c.c`, `tobj_tess.c`, `tobj_subd.c`,
`tobj_skel.c`, `tobj_mtlx.c` and `tobj_write.c`; there is no C++ or pybind11
dependency.

## License

MIT (loader) and ISC (bundled tessellation-derived code). See `LICENSE`.
