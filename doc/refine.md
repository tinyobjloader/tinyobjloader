# Face refinement (`tobj_refine`)

`tobj_refine` remeshes the polygonal faces of a loaded scene into triangles of
a chosen size. Unlike `tobj_tess`, it adds new vertices: some on the edges,
some inside each face. Use it when the output needs triangles of near-equal
area or near-equilateral shape, for example for simulation, baking or
displacement. It is a hosted sidecar (`malloc`, libm) built on `tobj_tess`'s
exact predicates. It is not part of the freestanding core.

```c
tobj_load_config cfg = tobj_default_config();
cfg.triangulate = false;                  /* faces must arrive as polygons */
tobj_scene_d scene;
tobj_load_obj_from_file_d(&scene, "in.obj", &cfg, NULL);

tobj_refine_options o = tobj_refine_default_options();
o.target_edge = 0.25;                     /* or o.target_area */
tobj_refine_mesh mesh;
tobj_refine_report report;
tobj_refine_scene_d(&scene, &o, &mesh, &report);
/* ... */
tobj_refine_mesh_free(&mesh);
tobj_scene_free_d(&scene);
```

CMake builds it as `tinyobjloader_refine` (`TINYOBJLOADER_BUILD_REFINE_LIBRARY`,
ON by default). `examples/refine_obj` is a small command line tool, and
`cd tests && make check_refine` runs the tests (it is part of `make check`).

## Options

| Field | Meaning |
| --- | --- |
| `target_area` | Target triangle area. When 0, `target_edge` sets it as the area of an equilateral triangle with that edge length. |
| `objective` | `TOBJ_REFINE_EQUAL_AREA` (default) smooths each new vertex toward the area centroid of the triangles around it. `TOBJ_REFINE_SHAPE` smooths toward the mean of its neighbours (Laplacian). |
| `split_boundary` | 1 (default): edges are cut into pieces close to the lattice spacing. 0: face boundaries are left as they are. |
| `fallback_quality` | `TOBJ_TESS_QUALITY_*` used for faces that are not refined. |
| `max_vertices_per_face` | Cap on the vertices of one face, including the corners (0 means 10000). Faces that exceed the boundary split budget veto those splits for every incident face. Interior lattice scans fall back when the bounding box would require more than 64 probes per remaining vertex slot. |

## Algorithm, per face

1. **Frame.** Project the face onto the plane of its Newell normal, using an
   orthonormal frame so angles are not distorted. The ring then turns
   counterclockwise.
2. **Boundary.** With `split_boundary`, the edge between positions `a` and
   `b` is cut into `k = round(|ab| / h)` equal pieces, where `h` is the
   lattice spacing. The cut points are created once per edge, keyed by
   `(min(a, b), max(a, b))`, and are computed only from the two endpoint
   positions. Every face using that edge therefore gets the same position
   indices, and the mesh stays watertight. Normals and texture coordinates
   on the cut points come from each face's own corners, so UV seams survive.
3. **Seed.** The face is triangulated by `tobj_tess` with SHAPE quality. On
   the ring this gives a constrained Delaunay triangulation. A face that is
   not cleanly triangulable (status other than OK) is not refined.
4. **Lattice.** A hexagonal lattice with spacing `h = sqrt(4A / sqrt(3))` is
   laid over the face. Its triangles are equilateral with area `A`. Only
   points at least `h / 2` from every boundary edge are kept.
5. **Insertion.** Each point is located by a walk, or by a scan if the walk
   fails. It is inserted into the triangle that strictly contains it.
   Points that land exactly on an edge are skipped. Then exact Lawson flips
   run, using `tobj_tess_incircle2d` and `tobj_tess_orient2d`. A flip
   requires a strictly convex quad, and boundary edges are never flipped.
6. **Smoothing.** Six passes move each new vertex toward its objective's
   target. If any triangle around the vertex would stop turning
   counterclockwise (exact orientation), the step is halved, at most twice,
   and otherwise the move is dropped. Each pass ends with a full Lawson
   pass.
7. **Lifting.** The 3D position, normal and texture coordinate of each new
   vertex are interpolated barycentrically in the corners-only triangulation
   of the ring. A non-planar face keeps its piecewise-linear shape, and
   linear attribute fields are reproduced exactly (up to rounding).

Faces with area at most the target, or with no lattice point in them, are
reported as `small` and emitted by `tobj_tess` alone (with their split
edges). Faces with invalid indices or non-finite coordinates are emitted as
a fan of their original corners and reported as `fallback`. Such faces do
not split their edges, so a neighbour that does split will leave a T-junction
along that edge.

## Output

`tobj_refine_mesh` is one triangle list for the whole scene. `positions`,
`normals` and `texcoords` start with the scene's arrays unchanged, so
original indices keep their meaning, and new entries follow. Each triangle
has a `tobj_index` per corner plus `material_ids`, `shape_ids` and
`source_faces` (the face index within its shape). Triangles keep the face's
winding.

## Guarantees

- Each refined face's triangles are strictly counterclockwise in its frame,
  and their total area equals the face's area up to rounding.
- With `split_boundary`, two valid faces sharing an edge use identical
  position indices along it. A closed input surface stays closed: every
  edge is used exactly twice.
- No failure or loop on arbitrary input: walks, flips and smoothing all have
  fixed budgets. Allocation failure returns -1 and an empty mesh.

## Measured (tests/refine_tester.c, two 10 x 10 squares and an L of area 80)

| Target area | Boundary | Area CV | Min angle |
| --- | --- | --- | --- |
| 4 | split | 0.12 to 0.18 | 32 to 33 degrees |
| 1 | split | 0.13 to 0.21 | 35 degrees |
| 0.05 | split | 0.05 to 0.08 | 30 degrees |
| 1 | kept | 0.65 | 8 degrees |

Keeping long boundary edges forces fans of slivers along them, which is why
splitting is the default. The two objectives differ only slightly. The
lattice does most of the work.
