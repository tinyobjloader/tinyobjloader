"""Typed, numpy-optional wrapper around the C11 loader core.

The extension returns plain dicts whose array values are read-only
``memoryview`` objects (zero copy, buffer protocol). This module turns them
into small classes, and into ``numpy.ndarray`` views when numpy is installed.
Nothing here imports numpy unconditionally.
"""

from __future__ import annotations

import os as _os
from dataclasses import dataclass, field
from typing import Any

from . import _core

try:  # numpy is optional
    import numpy as _np
except Exception:  # noqa: BLE001 - any import failure means "no numpy"
    _np = None

__all__ = [
    "Array",
    "Attrib",
    "FreeformInfo",
    "Lines",
    "Material",
    "Mesh",
    "ObjScene",
    "Points",
    "Shape",
    "SkinWeights",
    "Tag",
    "TextureOption",
    "load_obj",
    "load_obj_from_memory",
    "parse_mtl",
    "write_obj",
]

Array = Any

_NUMPY = _np is not None
_F32 = _np.float32 if _NUMPY else None
_F64 = _np.float64 if _NUMPY else None
_I32 = _np.int32 if _NUMPY else None
_U32 = _np.uint32 if _NUMPY else None


def _precision_tag(precision: int | str) -> int:
    """Normalize a precision request to 32 or 64."""
    if precision in (32, "f4", "f32", "float32", "single"):
        return 32
    if precision in (64, "f8", "f64", "float64", "double"):
        return 64
    raise ValueError(
        f"precision must be 32 or 64 (got {precision!r})"
    )


def _real_dtype(bits: int):
    return _F64 if bits == 64 else _F32


def _array(view, dtype, columns: int | None = None) -> Array:
    """Build a numpy array (numpy present) or a reshaped memoryview."""
    if view is None:
        if _NUMPY:
            return _np.empty((0, columns) if columns else (0,), dtype=dtype)
        if columns:
            try:
                return memoryview(b"").cast("B", (0, columns))
            except (TypeError, ValueError):
                return memoryview(b"")
        return memoryview(b"")
    if _NUMPY:
        arr = _np.frombuffer(view, dtype=dtype)
        return arr.reshape(-1, columns) if columns else arr
    if columns:
        count = len(view) // columns
        try:
            # CPython refuses to cast between two non-byte formats, so go
            # through "B" first: the result is still a zero-copy view.
            return view.cast("B").cast(view.format, (count, columns))
        except (TypeError, ValueError):
            return view
    return view


def _column(array: Array, index: int) -> Array:
    if _NUMPY:
        return array[:, index]
    return [array[i, index] for i in range(len(array))]


def _pair(values) -> tuple:
    return tuple(values)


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


@dataclass(slots=True)
class Tag:
    name: str
    int_values: Array
    float_values: Array
    string_values: list[str]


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


@dataclass(slots=True)
class Lines:
    indices: Array
    num_line_vertices: Array
    num_lines: int


@dataclass(slots=True)
class Points:
    indices: Array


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


@dataclass(slots=True)
class ObjScene:
    attrib: Attrib
    shapes: list[Shape]
    materials: list[Material]
    warnings: list[str]
    errors: list[str]
    precision: int
    _capsule: Any = field(default=None, repr=False, compare=False)

    def close(self) -> None:
        """Drop this object's reference to the loaded scene.

        Arrays handed out keep the scene alive (they own a reference to it),
        so this never invalidates memory in use.
        """
        self._capsule = None

    def __enter__(self) -> "ObjScene":
        return self

    def __exit__(self, *exc_info) -> None:
        self.close()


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
        int_values=_array(raw["int_values"], _I32),
        float_values=_array(raw["float_values"], _real_dtype(precision)),
        string_values=list(raw["string_values"]),
    )


def _mesh(raw: dict, precision: int) -> Mesh:
    return Mesh(
        indices=_array(raw["indices"], _I32, 3),
        num_face_vertices=_array(raw["num_face_vertices"], _U32),
        material_ids=_array(raw["material_ids"], _I32),
        smoothing_group_ids=_array(raw["smoothing_group_ids"], _U32),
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
            indices=_array(raw["lines"]["indices"], _I32, 3),
            num_line_vertices=_array(raw["lines"]["num_line_vertices"], _I32),
            num_lines=raw["lines"]["num_lines"],
        ),
        points=Points(indices=_array(raw["points"]["indices"], _I32, 3)),
        freeform=freeform,
    )


def _attrib(raw: dict, precision: int) -> Attrib:
    real = _real_dtype(precision)
    skin = raw["skin_weights"]
    if skin is not None:
        skin = SkinWeights(
            vertex_ids=_array(skin["vertex_ids"], _U32),
            offsets=_array(skin["offsets"], _U32),
            joint_ids=_array(skin["joint_ids"], _I32),
            weights=_array(skin["weights"], real),
            max_joint_id=skin["max_joint_id"],
        )
    return Attrib(
        vertices=_array(raw["vertices"], real, 3),
        vertex_weights=_array(raw["vertex_weights"], real),
        normals=_array(raw["normals"], real, 3),
        texcoords=_array(raw["texcoords"], real, 2),
        texcoord_ws=_array(raw["texcoord_ws"], real),
        colors=_array(raw["colors"], real, 3),
        skin_weights=skin,
        skel_lines=list(raw["skel_lines"]),
    )


def _scene_from_raw(raw: dict, precision: int) -> ObjScene:
    return ObjScene(
        attrib=_attrib(raw["attrib"], precision),
        shapes=[_shape(shape, precision) for shape in raw["shapes"]],
        materials=[_material(material) for material in raw["materials"]],
        warnings=list(raw["warnings"]),
        errors=list(raw["errors"]),
        precision=precision,
        _capsule=raw["capsule"],
    )


# ---------------------------------------------------------------------------
# Public entry points
# ---------------------------------------------------------------------------


def load_obj(path, *, precision: int | str = 32, **options) -> ObjScene:
    """Load an `.obj` file (and its `.mtl` libraries) from disk."""
    bits = _precision_tag(precision)
    loader = _core.load_from_file_d if bits == 64 else _core.load_from_file_f
    return _scene_from_raw(loader(_os.fspath(path), **options), bits)


def load_obj_from_memory(data, *, precision: int | str = 32, mtl=None, **options) -> ObjScene:
    """Load an `.obj` buffer.

    ``mtl`` may be a single bytes-like `.mtl` blob or a mapping of
    ``name -> bytes``; names are matched against the ``mtllib`` line.
    """
    bits = _precision_tag(precision)
    if isinstance(data, str):
        data = data.encode()
    loader = (
        _core.load_from_memory_d if bits == 64 else _core.load_from_memory_f
    )
    return _scene_from_raw(loader(data, mtl=mtl, **options), bits)


def parse_mtl(data, *, precision: int | str = 32) -> list[Material]:
    """Parse a `.mtl` buffer into materials without loading any geometry."""
    bits = _precision_tag(precision)
    if isinstance(data, str):
        data = data.encode()
    parser = _core.parse_mtl_d if bits == 64 else _core.parse_mtl_f
    return [_material(raw) for raw in parser(data)]


def write_obj(scene: ObjScene) -> bytes:
    """Write a loaded scene back out as canonical Wavefront `.obj` text."""
    if scene._capsule is None:
        raise ValueError("the scene has been closed")
    writer = _core.write_obj_d if scene.precision == 64 else _core.write_obj_f
    return writer(scene._capsule)
