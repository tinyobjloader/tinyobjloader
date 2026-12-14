"""Build the tinyobjloader C11 extension.

Default builds use the CPython stable ABI (3.11+) and produce a
``cp311-abi3`` wheel. Free-threaded interpreters (``cp314t``)
are detected through ``Py_GIL_DISABLED``; those builds drop the limited API
so the module can declare ``Py_MOD_GIL_NOT_USED``.
"""

import sys
import sysconfig
import tomllib
from pathlib import Path

from setuptools import Extension, setup

# pyproject.toml is the single source of the version.
with open(Path(__file__).with_name("pyproject.toml"), "rb") as _f:
    VERSION = tomllib.load(_f)["project"]["version"]

SOURCES = [
    "python/src/tobj_python.c",
    # The C11 loader and its sidecars. The .inc files are included by these
    # translation units and must not be compiled on their own.
    "src/tiny_obj_c.c",
    "src/tobj_tess.c",
    "src/tobj_subd.c",
    "src/tobj_skel.c",
    "src/tobj_mtlx.c",
    "src/tobj_write.c",
]

FREE_THREADED = bool(sysconfig.get_config_var("Py_GIL_DISABLED"))

# Loader features for the Python wheels:
#   FILE_IO: load .obj/.mtl straight from disk (with a resolver).
#   MMAP:    map the file instead of copying it (POSIX; stdio fallback on Windows),
#            which lowers peak memory for large files.
#   SIMD:    vectorized newline scanning (x86 SSE2/AVX2, AArch64 NEON; scalar
#            elsewhere).
#   MULTITHREADING: compiles the threaded prepass in. It stays opt-in at run
#            time (num_threads=0 is the default single-threaded verified core);
#            num_threads=-1/N uses the legacy dispatcher, ~3x faster on large
#            files at the cost of some extra memory.
define_macros = [
    ("TOBJ_ENABLE_FILE_IO", "1"),
    ("TOBJ_ENABLE_MMAP", "1"),
    ("TOBJ_ENABLE_SIMD", "1"),
    ("TOBJ_ENABLE_MULTITHREADING", "1"),
    ("TOBJ_PY_VERSION", f'"{VERSION}"'),
]
if FREE_THREADED:
    define_macros.append(("TOBJ_PY_FREETHREADED", "1"))
    py_limited_api = False
else:
    define_macros += [
        ("Py_LIMITED_API", "0x030B0000"),
        ("TOBJ_PY_LIMITED_API", "1"),
    ]
    py_limited_api = True

if sys.platform == "win32":
    # The multithreaded prepass uses CreateThread, no extra libraries needed.
    extra_compile_args = ["/std:c11", "/O2"]
    extra_link_args = []
else:
    extra_compile_args = ["-std=c11", "-O2", "-pthread"]
    extra_link_args = ["-pthread"]

ext_modules = [
    Extension(
        "tinyobjloader._core",
        sources=SOURCES,
        include_dirs=["src", "python/src"],
        define_macros=define_macros,
        extra_compile_args=extra_compile_args,
        extra_link_args=extra_link_args,
        language="c",
        py_limited_api=py_limited_api,
    )
]

setup(
    ext_modules=ext_modules,
    options={"bdist_wheel": {"py_limited_api": "cp311"}} if py_limited_api else {},
)
