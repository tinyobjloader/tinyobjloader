"""Typed, numpy-optional wrapper around the C11 loader core.

The extension returns plain dicts whose array values are read-only
``memoryview`` objects (zero copy, buffer protocol). This module turns them
into small classes, and into ``numpy.ndarray`` views when numpy is installed.
Nothing here imports numpy unconditionally.
"""

from __future__ import annotations

import os as _os
import threading as _threading
import warnings as _warnings
from collections.abc import Iterator, Sequence
from dataclasses import dataclass, fields
from typing import Any, BinaryIO, Self

from . import _core

try:  # numpy is optional
    import numpy as _np
except Exception:  # noqa: BLE001 - any import failure means "no numpy"
    _np = None

__all__ = [
    "Array",
    "Attrib",
    "FreeformInfo",
    "Limits",
    "Lines",
    "Material",
    "MergedMesh",
    "Mesh",
    "ObjChunk",
    "ObjScene",
    "Points",
    "Shape",
    "SkinWeights",
    "Tag",
    "TextureOption",
    "iter_load",
    "load",
    "load_obj",
    "load_obj_from_memory",
    "loads",
    "parse_mtl",
    "write_obj",
]

Array = Any

_NUMPY = _np is not None
# Buffer format characters used by the extension: "f"/"d" for the two real
# families, "i"/"I" for the 32-bit index and count arrays, "Q" for 64-bit
# offsets.
_DTYPES = {
    "f": _np.float32 if _NUMPY else None,
    "d": _np.float64 if _NUMPY else None,
    "i": _np.int32 if _NUMPY else None,
    "I": _np.uint32 if _NUMPY else None,
    "Q": _np.uint64 if _NUMPY else None,
}


def _precision_tag(precision: int | str) -> int:
    """Normalize a precision request to 32 or 64."""
    if precision in (32, "f4", "f32", "float32", "single"):
        return 32
    if precision in (64, "f8", "f64", "float64", "double"):
        return 64
    raise ValueError(
        f"precision must be 32 or 64 (got {precision!r})"
    )


def _real_format(bits: int) -> str:
    return "d" if bits == 64 else "f"


def _array(view, fmt: str, columns: int | None = None) -> Array:
    """Build a numpy array (numpy present) or a reshaped memoryview.

    ``fmt`` is the extension's buffer format character. An empty result is
    one-dimensional when numpy is absent (zero-length multi-dimensional
    memoryview casts are not supported by CPython).
    """
    if view is None:
        if _NUMPY:
            return _np.empty((0, columns) if columns else (0,), dtype=_DTYPES[fmt])
        return memoryview(b"").cast("B").cast(fmt)
    if _NUMPY:
        arr = _np.frombuffer(view, dtype=_DTYPES[fmt])
        return arr.reshape(-1, columns) if columns else arr
    if columns:
        count = len(view) // columns
        try:
            # CPython refuses to cast between two non-byte formats, so go
            # through "B" first: the result is still a zero-copy view.
            return view.cast("B").cast(fmt, (count, columns))
        except (TypeError, ValueError):
            return view
    return view


def _column(array: Array, index: int) -> Array:
    if _NUMPY:
        return array[:, index]
    return [array[i, index] for i in range(len(array))]


def _pair(values) -> tuple:
    return tuple(values)


def _mtl_bytes(value):
    return value.encode() if isinstance(value, str) else value


def _normalize_mtl(mtl):
    """Accept inline text for `.mtl` sources as well as bytes."""
    if mtl is None:
        return None
    if isinstance(mtl, str):
        return mtl.encode()
    if isinstance(mtl, dict):
        return {name: _mtl_bytes(value) for name, value in mtl.items()}
    if isinstance(mtl, (list, tuple)):
        return [(name, _mtl_bytes(value)) for name, value in mtl]
    return mtl


@dataclass(slots=True)
class TextureOption:
    type: str
    sharpness: float
    brightness: float
    contrast: float
    origin_offset: tuple
    scale: tuple
    turbulence: tuple
    texture_resolution: int
    clamp: bool
    blendu: bool
    blendv: bool
    imfchan: str
    bump_multiplier: float
    colorspace: str


@dataclass(slots=True)
class Material:
    name: str
    ambient: tuple
    diffuse: tuple
    specular: tuple
    transmittance: tuple
    emission: tuple
    shininess: float
    ior: float
    dissolve: float
    illum: int
    roughness: float
    metallic: float
    sheen: float
    clearcoat_thickness: float
    clearcoat_roughness: float
    anisotropy: float
    anisotropy_rotation: float
    ambient_texname: str
    diffuse_texname: str
    specular_texname: str
    specular_highlight_texname: str
    bump_texname: str
    displacement_texname: str
    alpha_texname: str
    reflection_texname: str
    roughness_texname: str
    metallic_texname: str
    sheen_texname: str
    emissive_texname: str
    normal_texname: str
    texopt: dict[str, TextureOption]
    unknown_params: dict[str, str]
    mtlx_lines: list[str]

    def __repr__(self) -> str:
        maps = sum(1 for name in _MATERIAL_TEXNAMES if getattr(self, name))
        return f"Material(name={self.name!r}, diffuse={self.diffuse!r}, maps={maps})"


@dataclass(slots=True)
class Tag:
    name: str
    int_values: Array
    float_values: Array
    string_values: list[str]

    def __repr__(self) -> str:
        return (
            f"Tag(name={self.name!r}, ints={len(self.int_values)}, "
            f"floats={len(self.float_values)}, strings={len(self.string_values)})"
        )


@dataclass(slots=True)
class SkinWeights:
    """Flattened `vw` data: per-vertex slice of the joint/weight arrays."""

    vertex_ids: Array
    offsets: Array
    joint_ids: Array
    weights: Array
    max_joint_id: int

    def __len__(self) -> int:
        return len(self.vertex_ids)

    def __getitem__(self, index: int) -> tuple[int, dict[int, float]]:
        start = int(self.offsets[index])
        end = int(self.offsets[index + 1])
        weights = {
            int(self.joint_ids[j]): float(self.weights[j])
            for j in range(start, end)
        }
        return int(self.vertex_ids[index]), weights

    def __repr__(self) -> str:
        return (
            f"SkinWeights(vertices={len(self.vertex_ids)}, "
            f"max_joint_id={self.max_joint_id})"
        )


@dataclass(slots=True)
class Attrib:
    vertices: Array
    vertex_weights: Array
    normals: Array
    texcoords: Array
    texcoord_ws: Array
    colors: Array
    skin_weights: SkinWeights | None
    skel_lines: list[str]

    def __repr__(self) -> str:
        return (
            f"Attrib(vertices={len(self.vertices)}, normals={len(self.normals)}, "
            f"texcoords={len(self.texcoords)}, colors={len(self.colors)}, "
            f"skin_weights={self.skin_weights!r})"
        )


@dataclass(slots=True)
class Mesh:
    indices: Array
    num_face_vertices: Array
    material_ids: Array
    smoothing_group_ids: Array
    tags: list[Tag]
    tag_lines: list[str]
    num_indices: int
    num_faces: int

    @property
    def vertex_indices(self) -> Array:
        """Vertex index of every corner (the first int of each triple)."""
        return _column(self.indices, 0)

    @property
    def normal_indices(self) -> Array:
        return _column(self.indices, 1)

    @property
    def texcoord_indices(self) -> Array:
        return _column(self.indices, 2)

    def triangles(self) -> Array:
        """Vertex indices as an ``(F, 3)`` array; every face must be a triangle."""
        if self.num_faces and any_non_triangle(self.num_face_vertices):
            raise ValueError("mesh has non-triangle faces; load with triangulate=True")
        if _NUMPY:
            return self.indices[:, 0].reshape(-1, 3)
        flat = self.vertex_indices
        return [tuple(flat[i : i + 3]) for i in range(0, len(flat), 3)]

    def split_by_material(self) -> dict[int, Array]:
        """Triangle vertex indices grouped by material id (requires numpy)."""
        if not _NUMPY:
            raise RuntimeError("split_by_material requires numpy")
        tris = self.triangles()
        ids = _np.asarray(self.material_ids)
        return {int(m): tris[ids == m] for m in _np.unique(ids)}

    def __repr__(self) -> str:
        return (
            f"Mesh(faces={len(self.num_face_vertices)}, corners={self.num_indices}, "
            f"tags={len(self.tags)})"
        )


@dataclass(slots=True, repr=False)
class MergedMesh(Mesh):
    """Every shape's faces in one set of arrays (see :meth:`ObjScene.merged`).

    Faces of shape ``i`` are ``shape_face_offsets[i]:shape_face_offsets[i + 1]``.
    """

    shape_face_offsets: Array = None

    def __repr__(self) -> str:
        return (
            f"MergedMesh(faces={self.num_faces}, corners={self.num_indices}, "
            f"shapes={max(len(self.shape_face_offsets) - 1, 0)})"
        )


def any_non_triangle(arity) -> bool:
    if _NUMPY:
        return bool((_np.asarray(arity) != 3).any())
    return any(n != 3 for n in arity)


@dataclass(slots=True)
class Lines:
    indices: Array
    num_line_vertices: Array
    num_lines: int

    def __repr__(self) -> str:
        return f"Lines(polylines={self.num_lines}, corners={len(self.indices)})"


@dataclass(slots=True)
class Points:
    indices: Array

    def __repr__(self) -> str:
        return f"Points(count={len(self.indices)})"


@dataclass(slots=True)
class FreeformInfo:
    """Summary of retained free-form records (``parse_freeform=True``)."""

    param_vert_components: int
    num_param_verts: int
    num_curves: int
    num_curves2: int
    num_surfaces: int


@dataclass(slots=True)
class Shape:
    name: str
    mesh: Mesh
    lines: Lines
    points: Points
    freeform: FreeformInfo | None

    def __repr__(self) -> str:
        return (
            f"Shape(name={self.name!r}, faces={len(self.mesh.num_face_vertices)}, "
            f"lines={self.lines.num_lines}, points={len(self.points.indices)}, "
            f"freeform={self.freeform!r})"
        )


class _LazyList(Sequence):
    """Read-only sequence that builds items on first access and caches them."""

    __slots__ = ("_build", "_items", "_lock")

    def __init__(self, count: int, build) -> None:
        self._build = build
        self._items: list = [None] * count
        self._lock = _threading.Lock()

    def __len__(self) -> int:
        return len(self._items)

    def __getitem__(self, index):
        if isinstance(index, slice):
            return [self[i] for i in range(*index.indices(len(self)))]
        item = self._items[index]
        if item is None:
            if index < 0:
                index += len(self._items)
            with self._lock:
                item = self._items[index]
                if item is None:
                    item = self._items[index] = self._build(index)
        return item

    def __repr__(self) -> str:
        return f"<{len(self)} items>"


class ObjScene:
    """A loaded `.obj` scene.

    ``shapes`` and ``materials`` are built lazily, so scenes with very many
    groups stay cheap until they are visited. Arrays are zero-copy views of
    the loader's memory and keep it alive on their own.
    """

    __slots__ = ("attrib", "shapes", "materials", "shape_names", "warnings",
                 "errors", "precision", "_capsule")

    def __init__(self, raw: dict, precision: int) -> None:
        capsule = raw["capsule"]
        core = _core_for(precision)
        self._capsule = capsule
        self.precision = precision
        self.attrib = _attrib(raw["attrib"], precision)
        self.shape_names: list[str] = list(raw["shape_names"])
        self.warnings: list[str] = list(raw["warnings"])
        self.errors: list[str] = list(raw["errors"])
        self.shapes: Sequence[Shape] = _LazyList(
            len(self.shape_names),
            lambda i: _shape(core.shape(capsule, i), precision),
        )
        self.materials: Sequence[Material] = _LazyList(
            raw["num_materials"], lambda i: _material(core.material(capsule, i))
        )

    def merged(self) -> MergedMesh:
        """Concatenate the faces of every shape (one copy, done in C)."""
        raw = _core_for(self.precision).merged(self._require())
        num_faces = 0 if raw["num_face_vertices"] is None else len(raw["num_face_vertices"])
        num_indices = 0 if raw["indices"] is None else len(raw["indices"]) // 3
        return MergedMesh(
            indices=_array(raw["indices"], "i", 3),
            num_face_vertices=_array(raw["num_face_vertices"], "I"),
            material_ids=_array(raw["material_ids"], "i"),
            smoothing_group_ids=_array(raw["smoothing_group_ids"], "I"),
            tags=[],
            tag_lines=[],
            num_indices=num_indices,
            num_faces=num_faces,
            shape_face_offsets=_array(raw["shape_face_offsets"], "Q"),
        )

    def _require(self):
        if self._capsule is None:
            raise ValueError("the scene has been closed")
        return self._capsule

    def close(self) -> None:
        """Drop this object's reference to the loaded scene.

        Arrays and shapes handed out keep the scene alive (they own a
        reference to it), so this never invalidates memory in use.
        """
        self._capsule = None

    def __enter__(self) -> Self:
        return self

    def __exit__(self, *exc_info) -> None:
        self.close()

    @property
    def materials_by_name(self) -> dict[str, Material]:
        """Materials keyed by their ``newmtl`` name (the last one wins)."""
        return {material.name: material for material in self.materials}

    def __repr__(self) -> str:
        return (
            f"ObjScene(shapes={len(self.shapes)}, materials={len(self.materials)}, "
            f"vertices={len(self.attrib.vertices)}, precision={self.precision}, "
            f"warnings={len(self.warnings)}, errors={len(self.errors)})"
        )


@dataclass(frozen=True, slots=True)
class Limits:
    """Hard caps for untrusted input; ``0`` keeps the loader's default."""

    max_vertices: int = 0
    max_indices: int = 0
    max_faces: int = 0
    max_face_arity: int = 0
    max_materials: int = 0
    max_shapes: int = 0
    max_line_bytes: int = 0
    max_input_bytes: int = 0

    def as_kwargs(self) -> dict[str, int]:
        return {f.name: getattr(self, f.name) for f in fields(self)}


@dataclass(slots=True)
class ObjChunk:
    """One window of a streamed file (see :func:`iter_load`).

    Attribute arrays hold only the elements defined in this window; global
    element ``i`` of the file is ``vertex_offset + i`` of the window that
    defined it. Face indices are global (absolute, 0-based), so they may
    refer to vertices from earlier windows. ``material_ids`` and
    ``group_ids`` index :attr:`material_names` / :attr:`group_names`
    (``-1`` = none): the names seen up to and including this window. ``colors`` is
    parallel to ``vertices`` when any vertex of this window has a color and
    empty otherwise (every vertex of the window is then white).
    """

    vertices: Array
    colors: Array
    normals: Array
    texcoords: Array
    indices: Array
    num_face_vertices: Array
    material_ids: Array
    group_ids: Array
    vertex_offset: int
    normal_offset: int
    texcoord_offset: int
    byte_offset: int
    byte_length: int
    material_names: tuple[str, ...]
    group_names: tuple[str, ...]

    @property
    def num_faces(self) -> int:
        return len(self.num_face_vertices)

    def triangles(self) -> Array:
        """Vertex indices as ``(F, 3)``; requires ``triangulate=True``."""
        if self.num_faces and any_non_triangle(self.num_face_vertices):
            raise ValueError("chunk has non-triangle faces; use triangulate=True")
        if _NUMPY:
            return self.indices[:, 0].reshape(-1, 3)
        flat = _column(self.indices, 0)
        return [tuple(flat[i : i + 3]) for i in range(0, len(flat), 3)]

    def __repr__(self) -> str:
        return (
            f"ObjChunk(bytes={self.byte_offset}+{self.byte_length}, "
            f"vertices={len(self.vertices)}, faces={self.num_faces})"
        )


# ---------------------------------------------------------------------------
# Raw dict -> objects
# ---------------------------------------------------------------------------


def _texture_option(raw: dict) -> TextureOption:
    return TextureOption(
        type=raw["type"],
        sharpness=raw["sharpness"],
        brightness=raw["brightness"],
        contrast=raw["contrast"],
        origin_offset=_pair(raw["origin_offset"]),
        scale=_pair(raw["scale"]),
        turbulence=_pair(raw["turbulence"]),
        texture_resolution=raw["texture_resolution"],
        clamp=raw["clamp"],
        blendu=raw["blendu"],
        blendv=raw["blendv"],
        imfchan=raw["imfchan"],
        bump_multiplier=raw["bump_multiplier"],
        colorspace=raw["colorspace"],
    )


_MATERIAL_SCALARS = (
    "shininess",
    "ior",
    "dissolve",
    "illum",
    "roughness",
    "metallic",
    "sheen",
    "clearcoat_thickness",
    "clearcoat_roughness",
    "anisotropy",
    "anisotropy_rotation",
)
_MATERIAL_VECTORS = (
    "ambient",
    "diffuse",
    "specular",
    "transmittance",
    "emission",
)
_MATERIAL_TEXNAMES = (
    "ambient_texname",
    "diffuse_texname",
    "specular_texname",
    "specular_highlight_texname",
    "bump_texname",
    "displacement_texname",
    "alpha_texname",
    "reflection_texname",
    "roughness_texname",
    "metallic_texname",
    "sheen_texname",
    "emissive_texname",
    "normal_texname",
)


def _material(raw: dict) -> Material:
    values = {"name": raw["name"]}
    for key in _MATERIAL_VECTORS:
        values[key] = _pair(raw[key])
    for key in _MATERIAL_SCALARS:
        values[key] = raw[key]
    for key in _MATERIAL_TEXNAMES:
        values[key] = raw[key]
    values["texopt"] = {
        key: _texture_option(value) for key, value in raw["texopt"].items()
    }
    values["unknown_params"] = dict(raw["unknown_params"])
    values["mtlx_lines"] = list(raw["mtlx_lines"])
    return Material(**values)


def _tag(raw: dict, precision: int) -> Tag:
    return Tag(
        name=raw["name"],
        int_values=_array(raw["int_values"], "i"),
        float_values=_array(raw["float_values"], _real_format(precision)),
        string_values=list(raw["string_values"]),
    )


def _mesh(raw: dict, precision: int) -> Mesh:
    return Mesh(
        indices=_array(raw["indices"], "i", 3),
        num_face_vertices=_array(raw["num_face_vertices"], "I"),
        material_ids=_array(raw["material_ids"], "i"),
        smoothing_group_ids=_array(raw["smoothing_group_ids"], "I"),
        tags=[_tag(tag, precision) for tag in raw["tags"]],
        tag_lines=list(raw["tag_lines"]),
        num_indices=raw["num_indices"],
        num_faces=raw["num_faces"],
    )


def _shape(raw: dict, precision: int) -> Shape:
    freeform = raw.get("freeform")
    if freeform is not None:
        components = max(int(freeform["param_vert_components"]), 1)
        freeform = FreeformInfo(
            param_vert_components=components,
            num_param_verts=freeform["num_param_verts"] // components,
            num_curves=freeform["num_curves"],
            num_curves2=freeform["num_curves2"],
            num_surfaces=freeform["num_surfaces"],
        )
    return Shape(
        name=raw["name"],
        mesh=_mesh(raw["mesh"], precision),
        lines=Lines(
            indices=_array(raw["lines"]["indices"], "i", 3),
            num_line_vertices=_array(raw["lines"]["num_line_vertices"], "i"),
            num_lines=raw["lines"]["num_lines"],
        ),
        points=Points(indices=_array(raw["points"]["indices"], "i", 3)),
        freeform=freeform,
    )


def _attrib(raw: dict, precision: int) -> Attrib:
    skin = raw["skin_weights"]
    if skin is not None:
        skin = SkinWeights(
            vertex_ids=_array(skin["vertex_ids"], "I"),
            offsets=_array(skin["offsets"], "Q"),
            joint_ids=_array(skin["joint_ids"], "i"),
            weights=_array(skin["weights"], _real_format(precision)),
            max_joint_id=skin["max_joint_id"],
        )
    return Attrib(
        vertices=_array(raw["vertices"], _real_format(precision), 3),
        vertex_weights=_array(raw["vertex_weights"], _real_format(precision)),
        normals=_array(raw["normals"], _real_format(precision), 3),
        texcoords=_array(raw["texcoords"], _real_format(precision), 2),
        texcoord_ws=_array(raw["texcoord_ws"], _real_format(precision)),
        colors=_array(raw["colors"], _real_format(precision), 3),
        skin_weights=skin,
        skel_lines=list(raw["skel_lines"]),
    )


class _CoreFamily:
    __slots__ = ("load_from_file", "load_from_memory", "parse_mtl", "write_obj",
                 "shape", "material", "merged", "stream_new", "stream_feed")

    def __init__(self, suffix: str) -> None:
        for name in self.__slots__:
            setattr(self, name, getattr(_core, f"{name}_{suffix}"))


_CORE = {32: _CoreFamily("f"), 64: _CoreFamily("d")}


def _core_for(bits: int) -> _CoreFamily:
    return _CORE[bits]


# ---------------------------------------------------------------------------
# Public entry points
# ---------------------------------------------------------------------------


def _options(triangulate, vertex_colors, vertex_color_fallback, freeform,
             num_threads, limits) -> dict:
    opts = {
        "triangulate": bool(triangulate),
        "vertex_color": bool(vertex_colors),
        "vertex_color_fallback": bool(vertex_color_fallback),
        "parse_freeform": bool(freeform),
        "num_threads": int(num_threads),
    }
    if limits is not None:
        if not isinstance(limits, Limits):
            raise TypeError("limits must be a tinyobjloader.Limits")
        opts.update(limits.as_kwargs())
    return opts


# The single-threaded verified core is the default: the threaded legacy
# dispatcher is ~2.6x faster and needs ~40% of the memory on large files, but
# it drops `vw` skin weights and accepts some input the core rejects.
DEFAULT_NUM_THREADS = 0


def load(
    path,
    *,
    precision: int | str = 32,
    triangulate: bool = True,
    vertex_colors: bool = True,
    vertex_color_fallback: bool = True,
    freeform: bool = False,
    num_threads: int | None = None,
    limits: Limits | None = None,
) -> ObjScene:
    """Load an `.obj` file (and the `.mtl` libraries it names) from disk.

    ``num_threads``: ``None``/``0`` runs the single-threaded, formally
    verified core (peak memory ~10x the file size). ``-1`` (all cores) or
    ``N`` uses the threaded dispatcher: ~2.6x faster at ~4x the file size,
    but it ignores ``vw`` skin weights and is less strict about malformed
    input. For files that do not fit in memory use :func:`iter_load`.
    """
    bits = _precision_tag(precision)
    if num_threads is None:
        num_threads = DEFAULT_NUM_THREADS
    opts = _options(triangulate, vertex_colors, vertex_color_fallback, freeform,
                    num_threads, limits)
    raw = _core_for(bits).load_from_file(_os.fspath(path), **opts)
    return ObjScene(raw, bits)


def loads(
    data,
    *,
    mtl=None,
    precision: int | str = 32,
    triangulate: bool = True,
    vertex_colors: bool = True,
    vertex_color_fallback: bool = True,
    freeform: bool = False,
    num_threads: int | None = None,
    limits: Limits | None = None,
) -> ObjScene:
    """Load `.obj` contents from text or any bytes-like buffer (no copy).

    ``mtl`` may be a single `.mtl` blob (bytes or text) or a mapping/sequence
    of ``name -> contents``; names are matched against the ``mtllib`` line.
    """
    bits = _precision_tag(precision)
    if isinstance(data, str):
        data = data.encode()
    if num_threads is None:
        num_threads = DEFAULT_NUM_THREADS
    opts = _options(triangulate, vertex_colors, vertex_color_fallback, freeform,
                    num_threads, limits)
    raw = _core_for(bits).load_from_memory(data, mtl=_normalize_mtl(mtl), **opts)
    return ObjScene(raw, bits)


def _open_binary(source) -> tuple[BinaryIO, bool]:
    if hasattr(source, "read"):
        return source, False
    return open(source, "rb", buffering=0), True


def _last_eol(buf: bytearray, start: int, end: int) -> int:
    return max(buf.rfind(b"\n", start, end), buf.rfind(b"\r", start, end))


def iter_load(
    source,
    *,
    chunk_bytes: int = 64 << 20,
    precision: int | str = 32,
    triangulate: bool = True,
    vertex_colors: bool = True,
) -> Iterator[ObjChunk]:
    """Stream an `.obj` file window by window with bounded memory.

    ``source`` is a path or a binary file object (e.g. ``gzip.open(...)``).
    Each :class:`ObjChunk` covers about ``chunk_bytes`` of input. Handles
    ``v``/``vn``/``vt``/``f``/``g``/``o``/``usemtl``; other records are
    skipped. Polygons are fan-triangulated when ``triangulate`` is set.
    """
    if chunk_bytes < 1:
        raise ValueError("chunk_bytes must be positive")
    bits = _precision_tag(precision)
    core = _core_for(bits)
    real = _real_format(bits)
    state = core.stream_new(triangulate=bool(triangulate), vertex_color=bool(vertex_colors))
    material_names: list[str] = []
    group_names: list[str] = []
    handle, owned = _open_binary(source)

    def emit(window, offset: int) -> ObjChunk:
        raw = core.stream_feed(state, window)
        material_names.extend(raw["new_material_names"])
        group_names.extend(raw["new_group_names"])
        return ObjChunk(
            vertices=_array(raw["vertices"], real, 3),
            colors=_array(raw["colors"], real, 3),
            normals=_array(raw["normals"], real, 3),
            texcoords=_array(raw["texcoords"], real, 2),
            indices=_array(raw["indices"], "i", 3),
            num_face_vertices=_array(raw["num_face_vertices"], "I"),
            material_ids=_array(raw["material_ids"], "i"),
            group_ids=_array(raw["group_ids"], "i"),
            vertex_offset=raw["vertex_offset"],
            normal_offset=raw["normal_offset"],
            texcoord_offset=raw["texcoord_offset"],
            byte_offset=offset,
            byte_length=len(window),
            material_names=tuple(material_names),
            group_names=tuple(group_names),
        )

    try:
        pending = bytearray()
        offset = 0
        while True:
            block = handle.read(chunk_bytes)
            if not isinstance(block, (bytes, bytearray, memoryview)):
                raise TypeError(
                    "iter_load needs a binary file object (open the file with 'rb')"
                )
            if not block:
                if pending:
                    yield emit(bytes(pending), offset)
                return
            # Cut after the last line terminator. Only the new block (plus a
            # held-back CR) can hold one, so long lines are not quadratic.
            start = max(len(pending) - 1, 0)
            pending += block
            cut = _last_eol(pending, start, len(pending))
            # A trailing CR may be the first half of a CRLF split across reads:
            # keep it for the next window and cut at the terminator before it.
            if cut == len(pending) - 1 and pending[cut] == 0x0D:
                cut = _last_eol(pending, 0, cut)
            if cut < 0:
                continue
            window = bytes(pending[: cut + 1])
            del pending[: cut + 1]
            yield emit(window, offset)
            offset += len(window)
    finally:
        if owned:
            handle.close()


def parse_mtl(data, *, precision: int | str = 32) -> list[Material]:
    """Parse `.mtl` contents (or a file path) into materials.

    ``data`` may be text, a bytes-like buffer, or a path-like object.
    """
    bits = _precision_tag(precision)
    if isinstance(data, str):
        data = data.encode()
    elif isinstance(data, _os.PathLike):
        with open(data, "rb") as handle:
            data = handle.read()
    return [_material(raw) for raw in _core_for(bits).parse_mtl(data)]


def write_obj(scene: ObjScene, path=None) -> bytes | None:
    """Write a loaded scene as canonical Wavefront `.obj` text.

    Returns the bytes, or writes them to ``path`` and returns ``None``.
    """
    text = _core_for(scene.precision).write_obj(scene._require())
    if path is None:
        return text
    with open(path, "wb") as handle:
        handle.write(text)
    return None


def _deprecated(old: str, new: str) -> None:
    _warnings.warn(
        f"tinyobjloader.{old} is deprecated; use tinyobjloader.{new}",
        DeprecationWarning,
        stacklevel=3,
    )


def load_obj(path, **kwargs) -> ObjScene:
    """Deprecated alias of :func:`load`."""
    _deprecated("load_obj", "load")
    return load(path, **_legacy_kwargs(kwargs))


def load_obj_from_memory(data, **kwargs) -> ObjScene:
    """Deprecated alias of :func:`loads`."""
    _deprecated("load_obj_from_memory", "loads")
    return loads(data, **_legacy_kwargs(kwargs))


_LEGACY_NAMES = {"vertex_color": "vertex_colors", "parse_freeform": "freeform"}


def _legacy_kwargs(kwargs: dict) -> dict:
    out = {}
    caps = {}
    limit_names = {f.name for f in fields(Limits)}
    for key, value in kwargs.items():
        if key in limit_names:
            caps[key] = value
        else:
            out[_LEGACY_NAMES.get(key, key)] = value
    if caps:
        out["limits"] = Limits(**caps)
    return out
