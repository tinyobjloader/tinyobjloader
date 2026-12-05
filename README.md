# tinyobjloader

[![PyPI version](https://badge.fury.io/py/tinyobjloader.svg)](https://badge.fury.io/py/tinyobjloader)
[![npm version](https://img.shields.io/npm/v/tinyobj.svg)](https://www.npmjs.com/package/tinyobj)
[![npm downloads](https://img.shields.io/npm/dm/tinyobj.svg)](https://www.npmjs.com/package/tinyobj)
[![Sponsor](https://img.shields.io/badge/sponsor-syoyo-ea4aaa?logo=github)](https://github.com/sponsors/syoyo)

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

We recommend using the `release` (main) branch. It contains the v2.0 release candidate. Most features are now nearly robust and stable.

## What's new

* 19 Jun, 2026 : Added a pure **C11** loader `tiny_obj_c` with its own robust polygon tessellation library `tobj_tess`. Dual float/double precision, freestanding-capable (no libc dependency in the core), line/point/free-form primitives, and optional multithreading/SIMD/mmap (see [Pure C11 loader](#pure-c11-loader-tiny_obj_c)).
* 22 May, 2026 : Added an optimized in-header loader `LoadObjOpt` with optional multithreading/SIMD (see [Optimized loader](#optimized-loader)).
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
* Crease tag('t'). This is OpenSubdiv specific(not in wavefront .obj specification)
* Callback API for custom loading.
* Double precision support(for HPC application).
* Smoothing group
* Python binding : See `python` folder.
  * Precompiled binary(manylinux1-x86_64 only) is hosted at pypi https://pypi.org/project/tinyobjloader/)

### Primitives

* [x] face(`f`)
* [x] lines(`l`)
* [ ] points(`p`)
* [ ] curve
* [ ] 2D curve
* [ ] surface.
* [ ] Free form curve/surfaces

The pure C11 loader additionally supports points (`p`) and free-form geometry
(`curv`/`curv2`/`surf` and friends, parsed & retained) — see
[Pure C11 loader](#pure-c11-loader-tiny_obj_c).

### Material

* PBR material extension for .MTL. Please see [pbr-mtl.md](pbr-mtl.md) for details.
* MaterialX node graphs in .MTL (`mtlx_*` lines; connections are `@node` input values), with a Lean 4 specification. Please see [mtlx-mtl.md](mtlx-mtl.md) for details.
* Subdivision-surface tags (OpenSubdiv's `t` lines: scheme, boundary rules, creases, corners, holes), checked against the mesh by `tobj_subd`, with a Lean 4 specification. Please see [subd-obj.md](subd-obj.md) for details.
* Skeletons for the `vw` skin weights (`skel_joint`, `skel_rest`, and `skel_lib`/`skel_anim` sidecar files such as .fbx), checked by `tobj_skel`, with a Lean 4 specification. Please see [skel-obj.md](skel-obj.md) for details.
* Texture options
* Unknown material attributes are returned as key-value(value is string) map.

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

### Data format

`attrib_t` contains single and linear array of vertex data(position, normal and texcoord).

```
attrib_t::vertices => 3 floats per vertex

       v[0]        v[1]        v[2]        v[3]               v[n-1]
  +-----------+-----------+-----------+-----------+      +-----------+
  | x | y | z | x | y | z | x | y | z | x | y | z | .... | x | y | z |
  +-----------+-----------+-----------+-----------+      +-----------+

attrib_t::normals => 3 floats per vertex

       n[0]        n[1]        n[2]        n[3]               n[n-1]
  +-----------+-----------+-----------+-----------+      +-----------+
  | x | y | z | x | y | z | x | y | z | x | y | z | .... | x | y | z |
  +-----------+-----------+-----------+-----------+      +-----------+

attrib_t::texcoords => 2 floats per vertex

       t[0]        t[1]        t[2]        t[3]               t[n-1]
  +-----------+-----------+-----------+-----------+      +-----------+
  |  u  |  v  |  u  |  v  |  u  |  v  |  u  |  v  | .... |  u  |  v  |
  +-----------+-----------+-----------+-----------+      +-----------+

attrib_t::colors => 3 floats per vertex(vertex color. optional)

       c[0]        c[1]        c[2]        c[3]               c[n-1]
  +-----------+-----------+-----------+-----------+      +-----------+
  | x | y | z | x | y | z | x | y | z | x | y | z | .... | x | y | z |
  +-----------+-----------+-----------+-----------+      +-----------+

```

Each `shape_t::mesh_t` does not contain vertex data but contains array index to `attrib_t`.
See `loader_example.cc` for more details.


```

mesh_t::indices => array of vertex indices.

  +----+----+----+----+----+----+----+----+----+----+     +--------+
  | i0 | i1 | i2 | i3 | i4 | i5 | i6 | i7 | i8 | i9 | ... | i(n-1) |
  +----+----+----+----+----+----+----+----+----+----+     +--------+

Each index has an array index to attrib_t::vertices, attrib_t::normals and attrib_t::texcoords.

mesh_t::num_face_vertices => array of the number of vertices per face(e.g. 3 = triangle, 4 = quad , 5 or more = N-gons).


  +---+---+---+        +---+
  | 3 | 4 | 3 | ...... | 3 |
  +---+---+---+        +---+
    |   |   |            |
    |   |   |            +-----------------------------------------+
    |   |   |                                                      |
    |   |   +------------------------------+                       |
    |   |                                  |                       |
    |   +------------------+               |                       |
    |                      |               |                       |
    |/                     |/              |/                      |/

 mesh_t::indices

  |    face[0]   |       face[1]     |    face[2]   |     |      face[n-1]           |
  +----+----+----+----+----+----+----+----+----+----+     +--------+--------+--------+
  | i0 | i1 | i2 | i3 | i4 | i5 | i6 | i7 | i8 | i9 | ... | i(n-3) | i(n-2) | i(n-1) |
  +----+----+----+----+----+----+----+----+----+----+     +--------+--------+--------+

```

Note that when `triangulate` flag is true in `tinyobj::LoadObj()` argument, `num_face_vertices` are all filled with 3(triangle).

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

#### Example code (Deprecated API)

```c++
#define TINYOBJLOADER_IMPLEMENTATION // define this in only *one* .cc
// Optional. define TINYOBJLOADER_USE_MAPBOX_EARCUT gives robust triangulation. Requires C++11
//#define TINYOBJLOADER_USE_MAPBOX_EARCUT
#include "tiny_obj_loader.h"

std::string inputfile = "cornell_box.obj";
tinyobj::attrib_t attrib;
std::vector<tinyobj::shape_t> shapes;
std::vector<tinyobj::material_t> materials;

std::string warn;
std::string err;

bool ret = tinyobj::LoadObj(&attrib, &shapes, &materials, &warn, &err, inputfile.c_str());

if (!warn.empty()) {
  std::cout << warn << std::endl;
}

if (!err.empty()) {
  std::cerr << err << std::endl;
}

if (!ret) {
  exit(1);
}

// Loop over shapes
for (size_t s = 0; s < shapes.size(); s++) {
  // Loop over faces(polygon)
  size_t index_offset = 0;
  for (size_t f = 0; f < shapes[s].mesh.num_face_vertices.size(); f++) {
    size_t fv = size_t(shapes[s].mesh.num_face_vertices[f]);

    // Loop over vertices in the face.
    for (size_t v = 0; v < fv; v++) {
      // access to vertex
      tinyobj::index_t idx = shapes[s].mesh.indices[index_offset + v];

      tinyobj::real_t vx = attrib.vertices[3*size_t(idx.vertex_index)+0];
      tinyobj::real_t vy = attrib.vertices[3*size_t(idx.vertex_index)+1];
      tinyobj::real_t vz = attrib.vertices[3*size_t(idx.vertex_index)+2];

      // Check if `normal_index` is zero or positive. negative = no normal data
      if (idx.normal_index >= 0) {
        tinyobj::real_t nx = attrib.normals[3*size_t(idx.normal_index)+0];
        tinyobj::real_t ny = attrib.normals[3*size_t(idx.normal_index)+1];
        tinyobj::real_t nz = attrib.normals[3*size_t(idx.normal_index)+2];
      }

      // Check if `texcoord_index` is zero or positive. negative = no texcoord data
      if (idx.texcoord_index >= 0) {
        tinyobj::real_t tx = attrib.texcoords[2*size_t(idx.texcoord_index)+0];
        tinyobj::real_t ty = attrib.texcoords[2*size_t(idx.texcoord_index)+1];
      }
      // Optional: vertex colors
      // tinyobj::real_t red   = attrib.colors[3*size_t(idx.vertex_index)+0];
      // tinyobj::real_t green = attrib.colors[3*size_t(idx.vertex_index)+1];
      // tinyobj::real_t blue  = attrib.colors[3*size_t(idx.vertex_index)+2];
    }
    index_offset += fv;

    // per-face material
    shapes[s].mesh.material_ids[f];
  }
}

```

#### Example code (New Object Oriented API)

```c++
#define TINYOBJLOADER_IMPLEMENTATION // define this in only *one* .cc
// Optional. define TINYOBJLOADER_USE_MAPBOX_EARCUT gives robust triangulation. Requires C++11
//#define TINYOBJLOADER_USE_MAPBOX_EARCUT
#include "tiny_obj_loader.h"


std::string inputfile = "cornell_box.obj";
tinyobj::ObjReaderConfig reader_config;
reader_config.mtl_search_path = "./"; // Path to material files

tinyobj::ObjReader reader;

if (!reader.ParseFromFile(inputfile, reader_config)) {
  if (!reader.Error().empty()) {
      std::cerr << "TinyObjReader: " << reader.Error();
  }
  exit(1);
}

if (!reader.Warning().empty()) {
  std::cout << "TinyObjReader: " << reader.Warning();
}

auto& attrib = reader.GetAttrib();
auto& shapes = reader.GetShapes();
auto& materials = reader.GetMaterials();

// Loop over shapes
for (size_t s = 0; s < shapes.size(); s++) {
  // Loop over faces(polygon)
  size_t index_offset = 0;
  for (size_t f = 0; f < shapes[s].mesh.num_face_vertices.size(); f++) {
    size_t fv = size_t(shapes[s].mesh.num_face_vertices[f]);

    // Loop over vertices in the face.
    for (size_t v = 0; v < fv; v++) {
      // access to vertex
      tinyobj::index_t idx = shapes[s].mesh.indices[index_offset + v];
      tinyobj::real_t vx = attrib.vertices[3*size_t(idx.vertex_index)+0];
      tinyobj::real_t vy = attrib.vertices[3*size_t(idx.vertex_index)+1];
      tinyobj::real_t vz = attrib.vertices[3*size_t(idx.vertex_index)+2];

      // Check if `normal_index` is zero or positive. negative = no normal data
      if (idx.normal_index >= 0) {
        tinyobj::real_t nx = attrib.normals[3*size_t(idx.normal_index)+0];
        tinyobj::real_t ny = attrib.normals[3*size_t(idx.normal_index)+1];
        tinyobj::real_t nz = attrib.normals[3*size_t(idx.normal_index)+2];
      }

      // Check if `texcoord_index` is zero or positive. negative = no texcoord data
      if (idx.texcoord_index >= 0) {
        tinyobj::real_t tx = attrib.texcoords[2*size_t(idx.texcoord_index)+0];
        tinyobj::real_t ty = attrib.texcoords[2*size_t(idx.texcoord_index)+1];
      }

      // Optional: vertex colors
      // tinyobj::real_t red   = attrib.colors[3*size_t(idx.vertex_index)+0];
      // tinyobj::real_t green = attrib.colors[3*size_t(idx.vertex_index)+1];
      // tinyobj::real_t blue  = attrib.colors[3*size_t(idx.vertex_index)+2];
    }
    index_offset += fv;

    // per-face material
    shapes[s].mesh.material_ids[f];
  }
}

```



## Optimized loader

For large `.obj` files, tinyobjloader ships an optimized in-header loader,
`LoadObjOpt` (C++11 required). It parses the whole buffer in one pass and can
optionally use multiple threads and SIMD line scanning. It does fewer error
checks than the standard loader but handles most real-world `.obj` data.

The result reuses the standard `attrib` / `shapes.mesh.*` layout, so the
iteration code shown above works unchanged.

```c++
#define TINYOBJLOADER_IMPLEMENTATION
// Optional speed-ups (all OFF by default; require C++11):
//#define TINYOBJLOADER_USE_MULTITHREADING  // multi-threaded parsing
//#define TINYOBJLOADER_USE_SIMD            // SIMD (SSE2/AVX2/NEON) newline scan
#include "tiny_obj_loader.h"

tinyobj::basic_attrib_t<> attrib;
std::vector<tinyobj::basic_shape_t<>> shapes;
std::vector<tinyobj::material_t> materials;
std::string warn, err;

tinyobj::OptLoadConfig config;
config.triangulate = true;
config.num_threads = -1; // -1 = hardware_concurrency, 0/1 = single-threaded.
                         // Effective only with TINYOBJLOADER_USE_MULTITHREADING.

bool ok = tinyobj::LoadObjOpt(&attrib, &shapes, &materials, &warn, &err,
                              "large_scene.obj", /* mtl_basedir */ nullptr,
                              config);
if (!warn.empty()) std::cout << warn;
if (!ok) { std::cerr << err; return -1; }
// attrib.vertices/.normals/.texcoords and shapes[s].mesh.* match the standard
// loader — iterate exactly as in the example above.
```

A `LoadObjOptTyped` variant is also available; it returns an `OptResult` whose
arrays are backed by a single arena allocator and only allocates optional
arrays (vertex weights, texcoord `w`, colors, ...) when the input contains
them — handy when minimizing allocations matters. An experimental stream-based
loader lives under `experimental/stream/`.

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
details. Nothing is published to npm yet; `npm pack` inside `web/` produces the
tarball. The release procedure is in [web/PUBLISHING.md](web/PUBLISHING.md).

## Python binding

```
$ python -m pip install tinyobjloader
```

The binding wraps the pure-C11 loader with the CPython C API. It targets the
stable ABI (Python 3.11+), ships free-threaded (`cp313t`/`cp314t`) wheels, and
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

### CI + PyPI upload

The version lives in `pyproject.toml` (`2.0.0rc15`). cibuildwheel builds
`cp311-abi3` wheels (covering Python 3.11+), plus free-threaded
`cp313t`/`cp314t` wheels, and publishes them with trusted publishing
(OIDC, no tokens) when a `v*` tag is pushed.

#### How to bump version (For developer)

* Bump `version` in `pyproject.toml`.
* Commit and push `release`. Confirm C.I. build is OK.
* Create tag starting with `v` (e.g. `v2.0.0-rc.16`) and `git push origin <tag>`.
  * `python.yml` builds the wheels and uploads them to PyPI.

## Developer guide

### Release trains

This repository publishes two independent things, and each has its own version
number and its own tag namespace. Do not mix them.

| | C++ library / PyPI | npm package (`web/`) |
| --- | --- | --- |
| Version source | `CMakeLists.txt` (`TINYOBJLOADER_VERSION`) / `pyproject.toml` (PyPI) | `web/package.json` |
| Tag pattern | `v*` (e.g. `v3.1.0`) | `npm-v*` (e.g. `npm-v2.0.0-rc.13`) |
| Workflow | `unit.yml`, `python.yml` | `npm-publish.yml` |
| Current version | `2.0.0-rc.13` (C++), `2.0.0rc15` (PyPI) | `2.0.0-rc.13` |

The `npm-` prefix is not cosmetic. The repository already has ~93 `v*` tags, and
those versions do not track the npm package version. An npm workflow triggered on
`v*` would fire on every C++/PyPI release and fail its version check, so
`npm-publish.yml` deliberately listens on `npm-v*` only.

For the C++/PyPI procedure see [CI + PyPI upload](#ci--pypi-upload) above.

### Tagging an npm release

`npm-publish.yml` runs **only** on a tag push — there is no `workflow_dispatch`
and no branch trigger, so a tagged commit is the only way to stage a release. It
stages the package with [npm Trusted Publishing](https://docs.npmjs.com/trusted-publishers)
(OIDC, no tokens); a maintainer then approves it with 2FA before it becomes
installable. Full details: [web/PUBLISHING.md](web/PUBLISHING.md).

1. Bump `version` in `web/package.json`. It must be a version npm has never seen
   for `tinyobj`. Keep `TINYOBJLOADER_VERSION` in `CMakeLists.txt` in sync if the
   C++ release should carry the same number.

2. Run the checks locally; the workflow repeats them, but a failing tag is noise:

   ```sh
   cd web
   npm run test:native      # native cc build of the shim
   ./build.sh               # requires emcc in PATH
   npm test                 # node, against the built wasm
   npm pack --dry-run       # expect exactly 7 files
   ```

3. Commit and push the version bump to the branch that will be released.

4. Create a tag that matches `web/package.json` **exactly** — an `npm-v` prefix
   followed by the version string, with no extra `v`:

   ```sh
   version=$(node -p "require('./web/package.json').version")   # e.g. 2.0.0-rc.13
   git tag -a "npm-v$version" -m "tinyobj npm $version"
   ```

   The workflow fails with a version-mismatch error if the tag and
   `web/package.json` disagree, so deriving the tag from the file avoids typos.

5. Push the tag. This is what triggers the workflow:

   ```sh
   git push origin "npm-v$version"
   ```

   Avoid `git push --tags` here: that would push any local `v*` tag and trigger
   the C++/PyPI release train as well.

6. Watch the run, then approve the staged package. Nothing is public until this
   step is done:

   ```sh
   npm stage list tinyobj
   npm stage approve <stage-id>      # prompts for 2FA
   ```

   You can also review and approve under **Staged Packages** on npmjs.com.

Dist-tags are derived from the version, not chosen by hand:

* prerelease (`2.0.0-rc.13`) → `next`, so the RC never becomes the default that
  `npm install tinyobj` resolves to;
* stable (`2.0.0`) → `latest`.

To promote an already-approved prerelease to the default install tag later:

```sh
npm dist-tag add tinyobj@2.0.0-rc.13 latest
```

Notes for maintainers:

* `.github/workflows/wasm-package.yml` builds and tests `web/` on every push and
  pull request, so a broken module is caught before it is tagged.
* The npm trusted-publisher configuration (package **Settings → Trusted
  publishing**) must name workflow filename `npm-publish.yml` exactly, and the
  first publish must succeed within 2 days of saving it.
* npm cannot unpublish after 72 hours and never allows reusing a version number.
  Use `npm deprecate tinyobj@<version> "<reason>"` rather than deleting.

## Tests

Unit tests are provided in `tests` directory. See `tests/README.md` for details.
