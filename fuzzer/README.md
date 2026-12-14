# Fuzzing test

Do fuzzing test for tinyobjloader

## Requirements

* clang with fuzzer support (`-fsanitize=fuzzer`; at least clang 8.0 should work)

## How to compile

Fuzz targets are compiled with the rest of the project when the environment
variable `LIB_FUZZING_ENGINE` is defined when running cmake. With clang:

```
$ export LIB_FUZZING_ENGINE=-fsanitize=fuzzer
$ mkdir build && cd build
$ cmake .. -DBUILD_SHARED_LIBS=OFF
$ make -j $(nproc)
```

This builds `fuzz_tobj_c`, the harness for the C11 loader.

## How to run

Increase memory limit. e.g. `-rss_limit_mb=2000`
cf libfuzzer.info for all options

```
$ ./fuzz_tobj_c -rss_limit_mb=2000
```

## MaterialX-in-MTL parser

`fuzz_tobj_mtlx.c` fuzzes `tobj_mtlx.c` (whole-file parse, the per-material
line API, the XML writers, and the `.mtl` writer, which must round-trip). Seeds are in `corpus/mtlx/`.

```
$ clang -std=c11 -g -O1 -fsanitize=address,undefined,fuzzer -I../src \
    fuzz_tobj_mtlx.c ../src/tobj_mtlx.c -o fuzz_tobj_mtlx
$ mkdir -p work && ./fuzz_tobj_mtlx work corpus/mtlx
```

## Physics sidecar

`fuzz_tobj_phys.c` fuzzes `tobj_phys.c`: the input is parsed as a `.phys`
document and as an OBJ, mesh bindings are validated against the input itself,
and the canonical writer must be a fixed point. Seeds are in `corpus/phys/`.

```
$ clang -std=c11 -g -O1 -fsanitize=address,undefined,fuzzer -I../src \
    fuzz_tobj_phys.c ../src/tobj_phys.c ../src/tiny_obj_c.c ../src/tobj_tess.c -lm \
    -o fuzz_tobj_phys
$ mkdir -p work && ./fuzz_tobj_phys work corpus/phys
```

## Other sidecars

`fuzz_tobj_subd.c`, `fuzz_tobj_skel.c` and `fuzz_tobj_tess.c` fuzz the
subdivision, skeleton and tessellation code with the same
`-fsanitize=address,undefined,fuzzer` recipe; their seeds live under
`corpus/subd/`, `corpus/skel/` and `corpus/tess/`.
