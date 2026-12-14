# tinyobjloader

[![PyPI version](https://badge.fury.io/py/tinyobjloader.svg)](https://badge.fury.io/py/tinyobjloader)
[![npm version](https://img.shields.io/npm/v/tinyobj.svg)](https://www.npmjs.com/package/tinyobj)
[![npm downloads](https://img.shields.io/npm/dm/tinyobj.svg)](https://www.npmjs.com/package/tinyobj)
[![Sponsor](https://img.shields.io/badge/sponsor-syoyo-ea4aaa?logo=github)](https://github.com/sponsors/syoyo)

**Pull request policy:** Only those who have made a one-time sponsorship contribution of US$5,000 or more are eligible to submit pull requests.

[**Try the WebAssembly demo →**](https://tinyobjloader.github.io/tinyobjloader/)

Tiny but powerful Wavefront `.obj`/`.mtl` loader, implemented in pure C11.

* **Loader** — `tiny_obj_c.{c,h}`. A from-scratch pure C11 loader: secure,
  portable, freestanding-capable, dependency-free, fast, and robust. Not
  header-only.
* **Tessellation** — `tobj_tess.{c,h}`, a standalone robust polygon
  tessellator used by the loader.
* **Sidecars** — `tobj_mtlx` (MaterialX in MTL), `tobj_subd` (subdivision
  tags), `tobj_skel` (skeletons and skinning), `tobj_phys` (rigid-body
  physics), `tobj_write` (canonical `.obj` output) and `tobj_refine` (face
  remeshing).

`tinyobjloader` is good for embedding an .obj loader into your (global
illumination) renderer ;-)

## What's new

* 6 Dec, 2026 : The C11 loader (and Python `load()`) parses in windows, releases parsed file pages and no longer copies its output at the end: peak memory drops from ~10x to ~1x the `.obj` size.
* 6 Dec, 2026 : The Python binding is rewritten as a C11 extension on top of `tiny_obj_c` (stable ABI, free-threaded wheels, numpy optional, streaming `iter_load` for files larger than memory).

## Requirements

* C11 compiler — for `src/tiny_obj_c.c` / `src/tobj_tess.c`

## Features

* Group(parse multiple group name)
* Vertex
  * Vertex color(as an extension: https://blender.stackexchange.com/questions/31997/how-can-i-get-vertex-painted-obj-files-to-import-into-blender)
* Texcoord
* Normal
* Crease tag(`t`), an OpenSubdiv extension (see [Extensions](#extensions)).
* Callback API for custom loading.
* Dual precision (float and double data structures coexist in one build).
* Smoothing group
* Python binding : See `python` folder.
  * Wheels are published at https://pypi.org/project/tinyobjloader/

### Primitives

| Element | C11 (`tiny_obj_c`) |
| --- | --- |
| Faces (`f`), with optional triangulation | yes |
| Lines (`l`) | yes |
| Points (`p`) | yes |
| Free-form curves and surfaces (`vp`, `cstype`, `deg`, `curv`, `curv2`, `surf`, `parm`, `trim`, `hole`, `scrv`, `end`) | parsed and kept, not evaluated; opt in with `parse_freeform` |
| `bmat`, `step`, `sp`, `con` | no |

### Material

Materials come from `.mtl` files named by `mtllib` and selected per face with
`usemtl`.

* Classic Wavefront parameters: `Ka`, `Kd`, `Ks`, `Ke`, `Tf`, `Ns`, `Ni`, `d`/`Tr`
  and `illum`, with their texture maps (`map_Kd`, `map_Bump`/`bump`, `disp`,
  `refl`, ...).
* Texture options such as `-o`, `-s`, `-clamp`, `-bm`, `-imfchan` and `-type`
  are parsed into a per-map option struct.
* PBR extension (`Pr`, `Pm`, `Ps`, `Pc`, `Pcr`, `aniso`, `norm` and their maps).
  See [pbr-mtl.md](doc/pbr-mtl.md).
* MaterialX node graphs inside `.mtl` (`mtlx_*` lines; `@node` input values are
  connections), read by `tobj_mtlx` and specified in Lean 4. See
  [mtlx-mtl.md](doc/mtlx-mtl.md).
* Any parameter the loader does not recognize is kept as a string key/value pair.

## Extensions

These OBJ extensions are optional: a loader that does not know them can still
read the geometry. Each one has a format document, a C11 module that reads and
checks it, and a Lean 4 model of its structural rules under `formal/`.

* **Subdivision surfaces** (`tobj_subd`): OpenSubdiv `t` tags for scheme,
  boundary rules, creases, corners and holes, checked against the mesh. See
  [subd-obj.md](doc/subd-obj.md).
* **Skeletons and skinning** (`tobj_skel`): `skel_joint` and `skel_rest`, plus
  `skel_lib` / `skel_anim` sidecar files (for example `.fbx`), which give the
  `vw` skin weights their joints. See [skel-obj.md](doc/skel-obj.md).
* **Rigid-body physics** (`tobj_phys`): bodies, mass properties, colliders,
  joints, limits, drives and contact filters, written inline as `phys_*`
  records or in a `.phys` file named by `physlib`. Offline importers convert
  USD Physics, URDF and MJCF scenes. See [phys-obj.md](doc/phys-obj.md).

## TODO

* [ ] More unit test codes.

## License

TinyObjLoader is licensed under MIT license.

Copyright (c) 2012-Present, Syoyo Fujita and many contributors.

## Usage

The loader is not header-only: compile `src/tiny_obj_c.c` and `src/tobj_tess.c` into
your project, or build with CMake (options `TINYOBJLOADER_C_ENABLE_FILE_IO` /
`MMAP` / `SIMD` / `MULTITHREADING`).

## C11 loader (`tiny_obj_c`)

For C projects (and freestanding / embedded use) the repository ships a
from-scratch **pure C11** loader:

* `src/tiny_obj_c.h` / `src/tiny_obj_c.c` — the loader (not header-only).
* `src/tobj_tess.h` / `src/tobj_tess.c` — a standalone, reusable robust polygon
  tessellation library.

Properties:

* **Dependency-free / freestanding-capable.** The core links no libc symbols
  (no `malloc` / `stdio` / `strtod` / `math.h`): supply your own allocator and a
  byte buffer. Define `TOBJ_NO_LIBC` (a.k.a. `TOBJ_FREESTANDING`) for that mode,
  or enable libc-backed conveniences with `TOBJ_ENABLE_FILE_IO`.
* **Pluggable allocation and I/O.** `tobj_allocator` carries bounded
  size/alignment requests (`max_alloc_size` is optional) and supports custom
  `alloc`/`calloc`/`free` backends; libc builds default to malloc/calloc/free.
  `tobj_load_obj_from_io_*` reads through caller-supplied byte callbacks for
  freestanding streams.
* **Dual precision.** `float` (`_f`) and `double` (`_d`) data structures and
  entry points coexist in the same build (e.g. `tobj_scene_f` / `tobj_scene_d`).
* **Robust tessellation.** Survives degenerate / concave / collinear /
  coincident / non-planar / self-intersecting polygons; always emits `n-2`
  triangles and never crashes or loops.
* **Primitives.** Faces (with triangulation), lines (`l`), points (`p`), and
  free-form geometry (`cstype` / `curv` / `curv2` / `surf` / `vp` / `parm` /
  `trim` / `hole` / `end`), parsed and retained.
* **Materials.** Phong + PBR + texture options, unknown-parameter map,
  standalone `.mtl` parsing, a material-resolver callback, and a streaming
  callback API.
* **Optional speed-ups** behind macros (scalar / single-threaded by default):
  `TOBJ_ENABLE_MULTITHREADING`, `TOBJ_ENABLE_SIMD`, `TOBJ_ENABLE_MMAP`.

```c
#define TOBJ_ENABLE_FILE_IO        // enables tobj_load_obj_from_file_*
#include "tiny_obj_c.h"            // build tiny_obj_c.c + tobj_tess.c

tobj_scene_f scene;
tobj_load_config cfg = tobj_default_config();   // triangulate = true
tobj_diag diag = {0};

if (tobj_load_obj_from_file_f(&scene, "cornell_box.obj", &cfg, &diag) != TOBJ_OK) {
  if (diag.err) fprintf(stderr, "%s\n", diag.err);
  return 1;
}

for (size_t s = 0; s < scene.num_shapes; s++) {
  const tobj_mesh_f *mesh = &scene.shapes[s].mesh;
  for (size_t i = 0; i < mesh->num_indices; i++) {
    tobj_index idx = mesh->indices[i];
    float x = scene.attrib.vertices.ptr[3 * idx.vertex_index + 0];
    float y = scene.attrib.vertices.ptr[3 * idx.vertex_index + 1];
    float z = scene.attrib.vertices.ptr[3 * idx.vertex_index + 2];
    (void)x; (void)y; (void)z;
  }
}

tobj_scene_free_f(&scene);
tobj_diag_free(&diag, NULL);
```

Use the `_d` variants for double precision, `tobj_load_obj_from_memory_f` for
the freestanding / in-memory path, `tobj_load_obj_from_io_f` for custom byte
input, and `tobj_load_obj_with_callbacks_f` for parse-event callbacks
(`tobj_load_obj_with_callbacks_ex_f` resumes across newline-aligned chunks).
C tests live under `tests/` (`make check_c`).

## WebAssembly / npm (`web/`)

The pure C11 loader also builds to WebAssembly for browsers and Node, packaged as
the npm module `tinyobj`:

* `web/src/tobj_wasm.{h,c}` — a hand-written C ABI shim (**no embind, no C++**).
  Results are interleaved triangle corners with per-material draw groups, read by
  JavaScript as `Float32Array` / `Uint32Array` heap views.
* `web/js/` — the ESM wrapper (`initTinyObj()`, `parse()`, `dispose()`) plus
  TypeScript declarations.
* `web/build.sh` — `emcc -std=c11` build of `src/tiny_obj_c.c`, `src/tobj_tess.c` and the
  shim into `web/dist/tinyobj.{js,wasm}`.
* `web/demo/` — a Three.js viewer: drop an `.obj`, a whole folder, or images;
  textured/shaded rendering with a material-parameter panel.

```sh
cd web && ./build.sh
npm install && npm run dev     # Vite live demo at http://localhost:5173/
# or, without a bundler:
python3 -m http.server 8000   # then open http://localhost:8000/demo/
```

It is the default wasm configuration (scalar, single-threaded, libc-backed; no
`TOBJ_ENABLE_*` macros), and `.mtl` sidecars are resolved through
`tobj_load_config.mtl_resolver` instead of file I/O. See
[web/README.md](web/README.md) for the JavaScript API, the raw ABI and packaging
details. The package is published to npm as
[`tinyobj`](https://www.npmjs.com/package/tinyobj); `npm pack` inside `web/`
produces the tarball. Release procedure: [doc/releasing.md](doc/releasing.md#npm-tinyobj).

## Python binding

```
$ python -m pip install tinyobjloader
```

The binding wraps the pure-C11 loader with the CPython C API. It targets the
stable ABI (Python 3.11+), ships free-threaded (`cp314t`) wheels, and
treats NumPy as optional: arrays are zero-copy read-only `memoryview` objects
unless numpy is installed, in which case they are `numpy.ndarray` views.

```python
import tinyobjloader as tobj

scene = tobj.load("model.obj")               # precision=64 for float64
print(scene.attrib.vertices.shape)           # (N, 3)

for shape in scene.shapes:
    print(shape.name, shape.mesh.indices.shape, shape.mesh.num_face_vertices)
for material in scene.materials:
    print(material.name, material.diffuse, material.diffuse_texname)

tris = tobj.tessellate([(0, 0, 0), (1, 0, 0), (1, 1, 0), (0, 1, 0)])
print(tris.indices)                          # (num_triangles, 3) uint32

subd = tobj.parse_subd(scene.shapes[0])      # requires triangulate=False
skel = tobj.parse_skel(scene)                # skel_* lines and vw weights
mtlx = tobj.parse_mtlx(open("model.mtl").read())
print(tobj.write_obj(scene)[:200])
```

The full API (including MaterialX-in-MTL, skeletons and the `.obj` writer) is
documented in [python/README.md](python/README.md).

## Developer guide

* [doc/ci.md](doc/ci.md): what each GitHub Actions workflow runs and how to
  reproduce it locally.
* [doc/releasing.md](doc/releasing.md): versioning and release procedures for
  the PyPI (`v*` tags) and npm (`npm-v*` tags) trains.
* [AGENTS.md](AGENTS.md): conventions and the mandatory pre-push checklist.

## Tests

Unit tests are provided in `tests` directory. See `tests/README.md` for details.
