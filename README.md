# tinyobjloader

[![PyPI version](https://badge.fury.io/py/tinyobjloader.svg)](https://badge.fury.io/py/tinyobjloader)
[![npm version](https://img.shields.io/npm/v/tinyobj.svg)](https://www.npmjs.com/package/tinyobj)
[![npm downloads](https://img.shields.io/npm/dm/tinyobj.svg)](https://www.npmjs.com/package/tinyobj)
[![Sponsor](https://img.shields.io/badge/sponsor-syoyo-ea4aaa?logo=github)](https://github.com/sponsors/syoyo)

**Pull request policy:** Only those who have made a one-time sponsorship contribution of US$5,000 or more are eligible to submit pull requests.

[**Try the WebAssembly demo →**](https://tinyobjloader.github.io/tinyobjloader/)

Tiny but powerful Wavefront `.obj`/`.mtl` loader. This repository ships **two
co-equal, independently usable implementations**:

* **C++11** — `tiny_obj_loader.h`, a single-header loader. No dependency except
  the C++ STL. Parses 10M+ polygons with moderate memory and time.
* **C11** — `tiny_obj_c.{c,h}` (plus the bundled `tobj_tess.{c,h}` tessellation
  library). A from-scratch pure C11 loader: secure, portable,
  freestanding-capable, dependency-free, fast, and robust. Not header-only.
  See [Pure C11 loader](#pure-c11-loader-tiny_obj_c).

`tinyobjloader` is good for embedding an .obj loader into your (global
illumination) renderer ;-)

Version notice
--------------

We recommend using the `release` (main) branch. It contains the v2.0.1 release.

## What's new

* 6 Dec, 2026 : v2.0.1. The C11 loader (and Python `load()`) parses in windows, releases parsed file pages and no longer copies its output at the end: peak memory drops from ~10x to ~1x the `.obj` size.
* 6 Dec, 2026 : The Python binding is rewritten as a C11 extension on top of `tiny_obj_c` (stable ABI, free-threaded wheels, numpy optional, streaming `iter_load` for files larger than memory). The pybind11 `ObjReader` API is replaced; see [python/README.md](python/README.md#migrating-from-the-pybind11-binding-200rc13-and-earlier).
* 19 Jun, 2026 : Added a pure **C11** loader `tiny_obj_c` with its own robust polygon tessellation library `tobj_tess`. Dual float/double precision, freestanding-capable (no libc dependency in the core), line/point/free-form primitives, and optional multithreading/SIMD/mmap (see [Pure C11 loader](#pure-c11-loader-tiny_obj_c)).
* 22 May, 2026 : Added an optimized in-header loader `LoadObjOpt` with optional multithreading/SIMD (see `LoadObjOpt` / `LoadObjOptTyped` in `tiny_obj_loader.h`).
* 29 Jul, 2021 : Added Mapbox's earcut for robust triangulation. Also fixes triangulation bug(still there is some issue in built-in triangulation algorithm: https://github.com/tinyobjloader/tinyobjloader/issues/319).
* 19 Feb, 2020 : The repository has been moved to https://github.com/tinyobjloader/tinyobjloader !
* 18 May, 2019 : Python binding!(See `python` folder. Also see https://pypi.org/project/tinyobjloader/)
* 14 Apr, 2019 : Bump version v2.0.0 rc0. New C++ API and python bindings!(1.x API still exists for backward compatibility)

## Requirements

* C++11 compiler — for `tiny_obj_loader.h`
* C11 compiler — for `tiny_obj_c.c` / `tobj_tess.c`

## Example

![Rungholt](images/rungholt.jpg)

tinyobjloader can successfully load 6M triangles Rungholt scene.
http://casual-effects.com/data/index.html

![](images/sanmugel.png)

* [examples/viewer/](examples/viewer) OpenGL .obj viewer
* [examples/callback_api/](examples/callback_api/) Callback API example
* [examples/voxelize/](examples/voxelize/) Voxelizer example


## Features

* Group(parse multiple group name)
* Vertex
  * Vertex color(as an extension: https://blender.stackexchange.com/questions/31997/how-can-i-get-vertex-painted-obj-files-to-import-into-blender)
* Texcoord
* Normal
* Crease tag(`t`), an OpenSubdiv extension (see [Extensions](#extensions)).
* Callback API for custom loading.
* Double precision support(for HPC application).
* Smoothing group
* Python binding : See `python` folder.
  * Precompiled binary(manylinux1-x86_64 only) is hosted at pypi https://pypi.org/project/tinyobjloader/)

### Primitives

| Element | C++ (`tiny_obj_loader.h`) | C11 (`tiny_obj_c`) |
| --- | --- | --- |
| Faces (`f`), with optional triangulation | yes | yes |
| Lines (`l`) | yes | yes |
| Points (`p`) | yes | yes |
| Free-form curves and surfaces (`vp`, `cstype`, `deg`, `curv`, `curv2`, `surf`, `parm`, `trim`, `hole`, `scrv`, `end`) | no | parsed and kept, not evaluated; opt in with `parse_freeform` |
| `bmat`, `step`, `sp`, `con` | no | no |

### Material

Materials come from `.mtl` files named by `mtllib` and selected per face with
`usemtl`.

* Classic Wavefront parameters: `Ka`, `Kd`, `Ks`, `Ke`, `Tf`, `Ns`, `Ni`, `d`/`Tr`
  and `illum`, with their texture maps (`map_Kd`, `map_Bump`/`bump`, `disp`,
  `refl`, ...).
* Texture options such as `-o`, `-s`, `-clamp`, `-bm`, `-imfchan` and `-type`
  are parsed into a per-map option struct.
* PBR extension (`Pr`, `Pm`, `Ps`, `Pc`, `Pcr`, `aniso`, `norm` and their maps).
  See [pbr-mtl.md](pbr-mtl.md).
* MaterialX node graphs inside `.mtl` (`mtlx_*` lines; `@node` input values are
  connections), read by `tobj_mtlx` and specified in Lean 4. See
  [mtlx-mtl.md](mtlx-mtl.md).
* Any parameter the loader does not recognize is kept as a string key/value pair.

## Extensions

These OBJ extensions are optional: a loader that does not know them can still
read the geometry. Each one has a format document, a C11 module that reads and
checks it, and a Lean 4 model of its structural rules under `formal/`.

* **Subdivision surfaces** (`tobj_subd`): OpenSubdiv `t` tags for scheme,
  boundary rules, creases, corners and holes, checked against the mesh. See
  [subd-obj.md](subd-obj.md).
* **Skeletons and skinning** (`tobj_skel`): `skel_joint` and `skel_rest`, plus
  `skel_lib` / `skel_anim` sidecar files (for example `.fbx`), which give the
  `vw` skin weights their joints. See [skel-obj.md](skel-obj.md).
* **Rigid-body physics** (`tobj_phys`): bodies, mass properties, colliders,
  joints, limits, drives and contact filters, written inline as `phys_*`
  records or in a `.phys` file named by `physlib`. Offline importers convert
  USD Physics, URDF and MJCF scenes. See [phys-obj.md](phys-obj.md).

## TODO

* [ ] Fix obj_sticker example.
* [ ] More unit test codes.

## License

TinyObjLoader is licensed under MIT license.

Copyright (c) 2012-Present, Syoyo Fujita and many contributors.

### Third party licenses.

* mapbox earcut.hpp: ISC License.

## Usage

### Installation

One option is to simply copy the header file into your project and to make sure that `TINYOBJLOADER_IMPLEMENTATION` is defined exactly once.

### float data type

TinyObjLoader now use `real_t` for floating point data type.
Default is `float(32bit)`.
You can enable `double(64bit)` precision by using `TINYOBJLOADER_USE_DOUBLE` define.

### High-performance float parsing (fast_float)

By default, TinyObjLoader embeds [fast_float v8.0.2](https://github.com/fastfloat/fast_float)
for ~3× faster, bit-exact ASCII-to-float conversion (equivalent to `strtod` but without locale overhead).

To opt out and use the built-in hand-written parser instead, define:

```c++
#define TINYOBJLOADER_DISABLE_FAST_FLOAT
#define TINYOBJLOADER_IMPLEMENTATION
#include "tiny_obj_loader.h"
```

**Note:** If your project already includes `fast_float` under the `fast_float` namespace,
defining `TINYOBJLOADER_DISABLE_FAST_FLOAT` avoids a redefinition conflict.

### Robust triangulation

When you enable `triangulation`(default is enabled),
TinyObjLoader triangulate polygons(faces with 4 or more vertices).

Built-in triangulation code may not work well in some polygon shape.

You can define `TINYOBJLOADER_USE_MAPBOX_EARCUT` for robust triangulation using `mapbox/earcut.hpp`.
This requires C++11 compiler though. And you need to copy `mapbox/earcut.hpp` to your project.
If you have your own `mapbox/earcut.hpp` file incuded in your project, you can define `TINYOBJLOADER_DONOT_INCLUDE_MAPBOX_EARCUT` so that `mapbox/earcut.hpp` is not included inside of `tiny_obj_loader.h`.

## Pure C11 loader (`tiny_obj_c`)

For C projects (and freestanding / embedded use) the repository ships a
from-scratch **pure C11** loader that is independent of the C++ header:

* `tiny_obj_c.h` / `tiny_obj_c.c` — the loader (not header-only).
* `tobj_tess.h` / `tobj_tess.c` — a standalone, reusable robust polygon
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
(`tobj_load_obj_with_callbacks_ex_f` resumes across newline-aligned chunks). Build
with CMake (`-DTINYOBJLOADER_BUILD_C_LIBRARY=ON`, the default; options
`TINYOBJLOADER_C_ENABLE_FILE_IO` / `MMAP` / `SIMD` / `MULTITHREADING`) or simply
compile `tiny_obj_c.c` and `tobj_tess.c`. C tests live under `tests/`
(`make check_c`).

## WebAssembly / npm (`web/`)

The pure C11 loader also builds to WebAssembly for browsers and Node, packaged as
the npm module `tinyobj`:

* `web/src/tobj_wasm.{h,c}` — a hand-written C ABI shim (**no embind, no C++**).
  Results are interleaved triangle corners with per-material draw groups, read by
  JavaScript as `Float32Array` / `Uint32Array` heap views.
* `web/js/` — the ESM wrapper (`initTinyObj()`, `parse()`, `dispose()`) plus
  TypeScript declarations.
* `web/build.sh` — `emcc -std=c11` build of `tiny_obj_c.c`, `tobj_tess.c` and the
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
  the C++/PyPI (`v*` tags) and npm (`npm-v*` tags) trains.
* [AGENTS.md](AGENTS.md): conventions and the mandatory pre-push checklist.

## Tests

Unit tests are provided in `tests` directory. See `tests/README.md` for details.
