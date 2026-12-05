"""Extension wrappers: tessellation, subdivision tags, skeletons, MaterialX."""

from __future__ import annotations

import array as _array_module
from dataclasses import dataclass

from . import _core
from ._api import Array, Mesh, ObjScene, Shape, _array, _np, _precision_tag

__all__ = [
    "MtlxColorSpace",
    "MtlxConn",
    "MtlxDoc",
    "MtlxInput",
    "MtlxMaterial",
    "MtlxNode",
    "SkelInfo",
    "SkelJoint",
    "SubdInfo",
    "TessResult",
    "mtlx_render",
    "parse_mtlx",
    "parse_skel",
    "parse_subd",
    "tessellate",
]


# ---------------------------------------------------------------------------
# Tessellation
# ---------------------------------------------------------------------------


@dataclass(slots=True)
class TessResult:
    """Result of triangulating one polygon ring.

    ``indices`` is an ``(num_triangles, 3)`` array of ring-local corner
    indices. ``status`` is one of ``"ok"``, ``"degenerate_besteffort"``,
    ``"invalid"`` or ``"oom"``.
    """

    indices: Array
    num_triangles: int
    status: str

    @property
    def ok(self) -> bool:
        return self.status in ("ok", "degenerate_besteffort")

    def __repr__(self) -> str:
        return f"TessResult(num_triangles={self.num_triangles}, status={self.status!r})"


def _coerce_points(points, precision):
    if _np is not None:
        array = _np.asarray(points)
        if precision is None:
            precision = 64 if array.dtype == _np.float64 else 32
        dtype = _np.float64 if precision == 64 else _np.float32
        if array.dtype != dtype or not array.flags["C_CONTIGUOUS"]:
            array = _np.ascontiguousarray(array, dtype=dtype)
        return array, precision
    try:
        view = memoryview(points)
    except TypeError:
        bits = 64 if precision == 64 else 32
        values = []
        for point in points:
            if isinstance(point, (int, float)):
                values.append(float(point))
            else:
                values.extend(float(value) for value in point)
        flat = _array_module.array("d" if bits == 64 else "f", values)
        return memoryview(flat), bits
    inferred = 64 if view.itemsize == 8 else 32 if view.itemsize == 4 else None
    if inferred is None:
        raise TypeError("points must be a float32 or float64 buffer")
    if precision is None:
        precision = inferred
    if precision != inferred:
        # Match the numpy path, which converts to the requested precision.
        values = view.tolist()
        if values and isinstance(values[0], list):
            values = [value for row in values for value in row]
        converted = _array_module.array(
            "d" if precision == 64 else "f", (float(value) for value in values)
        )
        return memoryview(converted), precision
    return view, precision


def tessellate(
    points,
    *,
    precision: int | str | None = None,
    normal=None,
    assume_convex: bool = False,
    force_fan: bool = False,
) -> TessResult:
    """Triangulate one polygon ring given its ``(n, 3)`` corner positions."""
    if precision is not None:
        precision = _precision_tag(precision)
    points, precision = _coerce_points(points, precision)
    if normal is not None:
        normal, _ = _coerce_points(normal, precision)
    func = _core.tess_polygon_d if precision == 64 else _core.tess_polygon_f
    raw = func(
        points, normal=normal, assume_convex=assume_convex, force_fan=force_fan
    )
    return TessResult(
        indices=_array(raw["indices"], "I", 3),
        num_triangles=raw["num_triangles"],
        status=raw["status_name"],
    )


# ---------------------------------------------------------------------------
# Subdivision tags
# ---------------------------------------------------------------------------


@dataclass(slots=True)
class SubdInfo:
    ok: bool
    errors: list[str]
    scheme: str | None
    scheme_id: int
    interpolate_boundary: int | None
    fvar_interpolate_boundary: int | None
    crease_method: str | None
    smooth_triangles: str | None
    creases: list[tuple[int, int, float]]
    corners: list[tuple[int, float]]
    holes: list[int]
    unknown: list[str]
    canonical: bytes

    def __repr__(self) -> str:
        return (
            f"SubdInfo(ok={self.ok}, scheme={self.scheme!r}, "
            f"creases={len(self.creases)}, corners={len(self.corners)}, "
            f"holes={len(self.holes)})"
        )


def parse_subd(shape_or_mesh: Shape | Mesh) -> SubdInfo:
    """Parse and check a mesh's subdivision tags (``t`` lines).

    The mesh must come from a load with ``triangulate=False``.
    """
    mesh = shape_or_mesh.mesh if isinstance(shape_or_mesh, Shape) else shape_or_mesh
    raw = _core.subd_analyze(
        mesh.tag_lines, mesh.num_face_vertices, mesh.indices
    )
    return SubdInfo(
        ok=raw["ok"],
        errors=raw["errors"],
        scheme=raw["scheme"],
        scheme_id=raw["scheme_id"],
        interpolate_boundary=raw["interpolate_boundary"],
        fvar_interpolate_boundary=raw["fvar_interpolate_boundary"],
        crease_method=raw["crease_method"],
        smooth_triangles=raw["smooth_triangles"],
        creases=[(int(v0), int(v1), sharp) for v0, v1, sharp in raw["creases"]],
        corners=[(int(v), sharp) for v, sharp in raw["corners"]],
        holes=[int(v) for v in raw["holes"]],
        unknown=raw["unknown"],
        canonical=raw["canonical"],
    )


# ---------------------------------------------------------------------------
# Skeletons / skinning
# ---------------------------------------------------------------------------


@dataclass(slots=True)
class SkelJoint:
    name: str
    parent: int
    bind: list[float] | None
    rest: list[float] | None


@dataclass(slots=True)
class SkelInfo:
    ok: bool
    ext: bool
    errors: list[str]
    joints: list[SkelJoint]
    lib: str | None
    lib_skeleton: str | None
    anim: str | None
    anim_name: str | None
    canonical: bytes

    def __repr__(self) -> str:
        return (
            f"SkelInfo(ok={self.ok}, joints={len(self.joints)}, "
            f"lib={self.lib!r}, anim={self.anim!r})"
        )


def parse_skel(scene: ObjScene) -> SkelInfo:
    """Parse and check the scene's ``skel_*`` lines and ``vw`` joint ids."""
    skin = scene.attrib.skin_weights
    max_joint_id = skin.max_joint_id if skin is not None else -1
    raw = _core.skel_analyze(scene.attrib.skel_lines, max_joint_id)
    return SkelInfo(
        ok=raw["ok"],
        ext=raw["ext"],
        errors=raw["errors"],
        joints=[
            SkelJoint(
                name=joint["name"],
                parent=joint["parent"],
                bind=joint["bind"],
                rest=joint["rest"],
            )
            for joint in raw["joints"]
        ],
        lib=raw["lib"],
        lib_skeleton=raw["lib_skeleton"],
        anim=raw["anim"],
        anim_name=raw["anim_name"],
        canonical=raw["canonical"],
    )


# ---------------------------------------------------------------------------
# MaterialX-in-MTL
# ---------------------------------------------------------------------------


@dataclass(slots=True)
class MtlxNode:
    name: str
    category: str
    type: str


@dataclass(slots=True)
class MtlxInput:
    node: str
    port: str
    type: str
    value: str


@dataclass(slots=True)
class MtlxConn:
    src: str
    src_out: str | None
    dst: str
    port: str
    type: str


@dataclass(slots=True)
class MtlxColorSpace:
    node: str
    port: str
    colorspace: str


@dataclass(slots=True)
class MtlxMaterial:
    name: str
    ext: bool
    ok: bool
    versions: list[str]
    surface: list[tuple[str, str]]
    nodes: list[MtlxNode]
    inputs: list[MtlxInput]
    conns: list[MtlxConn]
    includes: list[str]
    colorspaces: list[MtlxColorSpace]
    errors: list[str]

    def __repr__(self) -> str:
        return (
            f"MtlxMaterial(name={self.name!r}, ok={self.ok}, "
            f"nodes={len(self.nodes)}, inputs={len(self.inputs)}, "
            f"conns={len(self.conns)})"
        )


@dataclass(slots=True)
class MtlxDoc:
    materials: list[MtlxMaterial]

    def __repr__(self) -> str:
        return f"MtlxDoc(materials={len(self.materials)})"


def _mtlx_material(raw: dict) -> MtlxMaterial:
    return MtlxMaterial(
        name=raw["name"],
        ext=raw["ext"],
        ok=raw["ok"],
        versions=list(raw["versions"]),
        surface=[tuple(pair) for pair in raw["surface"]],
        nodes=[MtlxNode(**node) for node in raw["nodes"]],
        inputs=[MtlxInput(**value) for value in raw["inputs"]],
        conns=[
            MtlxConn(
                src=value["src"],
                src_out=value["src_out"] or None,
                dst=value["dst"],
                port=value["port"],
                type=value["type"],
            )
            for value in raw["conns"]
        ],
        includes=list(raw["includes"]),
        colorspaces=[MtlxColorSpace(**value) for value in raw["colorspaces"]],
        errors=list(raw["errors"]),
    )


def parse_mtlx(text: str | bytes) -> MtlxDoc:
    """Parse MaterialX-in-MTL (``mtlx_*``) lines from a whole `.mtl` text."""
    raw = _core.mtlx_parse(text)
    return MtlxDoc(materials=[_mtlx_material(m) for m in raw["materials"]])


def mtlx_render(text: str | bytes, fmt: str = "xml") -> bytes:
    """Parse MaterialX-in-MTL text and render it as ``xml``, ``mtl`` or ``dump``."""
    if fmt not in ("xml", "mtl", "dump"):
        raise ValueError("fmt must be 'xml', 'mtl' or 'dump'")
    return _core.mtlx_render(text, fmt)
