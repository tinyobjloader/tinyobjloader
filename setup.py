"""Build the tinyobjloader C11 extension.

Default builds use the CPython stable ABI (3.11+) and produce a
``cp311-abi3`` wheel. Free-threaded interpreters (``cp313t``/``cp314t``)
are detected through ``Py_GIL_DISABLED``; those builds drop the limited API
so the module can declare ``Py_MOD_GIL_NOT_USED``.
"""

import sys
import sysconfig

from setuptools import Extension, setup

VERSION = "2.0.0rc15"

SOURCES = [
    "python/src/tobj_python.c",
    # The C11 loader and its sidecars. The .inc files are included by these
    # translation units and must not be compiled on their own.
    "tiny_obj_c.c",
    "tobj_tess.c",
    "tobj_subd.c",
    "tobj_skel.c",
    "tobj_mtlx.c",
    "tobj_write.c",
]

FREE_THREADED = bool(sysconfig.get_config_var("Py_GIL_DISABLED"))

define_macros = [
    ("TOBJ_ENABLE_FILE_IO", "1"),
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
    extra_compile_args = ["/std:c11", "/O2"]
else:
    extra_compile_args = ["-std=c11", "-O2"]

ext_modules = [
    Extension(
        "tinyobjloader._core",
        sources=SOURCES,
        include_dirs=[".", "python/src"],
        define_macros=define_macros,
        extra_compile_args=extra_compile_args,
        language="c",
        py_limited_api=py_limited_api,
    )
]

setup(
    ext_modules=ext_modules,
    options={"bdist_wheel": {"py_limited_api": "cp311"}} if py_limited_api else {},
)
