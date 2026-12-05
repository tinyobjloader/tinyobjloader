"""Tiny but powerful Wavefront OBJ loader.

This package wraps the pure-C11 tinyobjloader core. Arrays are returned as
zero-copy read-only ``memoryview`` objects; when numpy is installed they are
wrapped in ``numpy.ndarray`` views instead. NumPy is never a hard dependency.

Quick start::

    import tinyobjloader as tobj
    scene = tobj.load("model.obj")
    print(scene.attrib.vertices.shape)
    for shape in scene.shapes:
        print(shape.name, shape.mesh.indices.shape)
"""

from ._api import (
    Array,
    Attrib,
    FreeformInfo,
    Limits,
    Lines,
    Material,
    MergedMesh,
    Mesh,
    ObjChunk,
    ObjScene,
    Points,
    Shape,
    SkinWeights,
    Tag,
    TextureOption,
    iter_load,
    load,
    load_obj,
    load_obj_from_memory,
    loads,
    parse_mtl,
    write_obj,
)
from ._core import LoadError, __version__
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
    "Limits",
    "Lines",
    "LoadError",
    "Material",
    "MergedMesh",
    "Mesh",
    "MtlxColorSpace",
    "MtlxConn",
    "MtlxDoc",
    "MtlxInput",
    "MtlxMaterial",
    "MtlxNode",
    "ObjChunk",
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
    "iter_load",
    "load",
    "load_obj",
    "load_obj_from_memory",
    "loads",
    "mtlx_render",
    "parse_mtl",
    "parse_mtlx",
    "parse_skel",
    "parse_subd",
    "tessellate",
    "write_obj",
]
