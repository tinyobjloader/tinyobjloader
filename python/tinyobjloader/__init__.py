"""Tiny but powerful Wavefront OBJ loader.

This package wraps the pure-C11 tinyobjloader core. Arrays are returned as
zero-copy read-only ``memoryview`` objects; when numpy is installed they are
wrapped in ``numpy.ndarray`` views instead. NumPy is never a hard dependency.

Quick start::

    import tinyobjloader as tobj
    scene = tobj.load_obj("model.obj")
    print(scene.attrib.vertices.shape)
    for shape in scene.shapes:
        print(shape.name, shape.mesh.indices.shape)
"""

from ._core import LoadError, __version__
from ._api import (
    Array,
    Attrib,
    FreeformInfo,
    Lines,
    Material,
    Mesh,
    ObjScene,
    Points,
    Shape,
    SkinWeights,
    Tag,
    TextureOption,
    load_obj,
    load_obj_from_memory,
    parse_mtl,
    write_obj,
)
from ._ext import (
    MtlxColorSpace,
    MtlxConn,
    MtlxDoc,
    MtlxInput,
    MtlxMaterial,
    MtlxNode,
    SkelInfo,
    SkelJoint,
    SubdInfo,
    TessResult,
    mtlx_render,
    parse_mtlx,
    parse_skel,
    parse_subd,
    tessellate,
)

__all__ = [
    "Array",
    "Attrib",
    "FreeformInfo",
    "Lines",
    "LoadError",
    "Material",
    "Mesh",
    "MtlxColorSpace",
    "MtlxConn",
    "MtlxDoc",
    "MtlxInput",
    "MtlxMaterial",
    "MtlxNode",
    "ObjScene",
    "Points",
    "Shape",
    "SkelInfo",
    "SkelJoint",
    "SkinWeights",
    "SubdInfo",
    "Tag",
    "TessResult",
    "TextureOption",
    "__version__",
    "load_obj",
    "load_obj_from_memory",
    "mtlx_render",
    "parse_mtl",
    "parse_mtlx",
    "parse_skel",
    "parse_subd",
    "tessellate",
    "write_obj",
]
