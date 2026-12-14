/*
 * tobj_refine.h -- opt-in remeshing of loaded OBJ faces with new interior
 * vertices, toward equal-area or well-shaped triangles.
 *
 * A hosted sidecar (malloc, libm) on top of tobj_tess; not part of the
 * freestanding core.
 *
 * Load the scene with triangulate = false, so faces arrive as polygons. Per
 * face: the corners-only SHAPE triangulation (constrained Delaunay) gets
 * interior points on a hexagonal lattice sized to the target area, each
 * inserted with exact Lawson flips that never touch boundary edges, then a
 * few smoothing passes (area-balancing or Laplacian, per objective). With
 * split_boundary, every edge of a valid face is first cut into pieces of
 * about the lattice spacing; the cut points are created once per edge
 * (keyed by its two position indices) and shared by every face using it,
 * so the mesh stays watertight. Without it boundaries are kept as is. New
 * vertices, normals and texture coordinates are interpolated barycentrically
 * in the face's corners-only triangulation (so non-planar faces keep their
 * piecewise-linear shape). Faces too small for a lattice point, and faces
 * tobj_tess cannot triangulate cleanly, use the corners-only result
 * (fallback_quality).
 *
 * See doc/refine.md.
 */
#ifndef TOBJ_REFINE_H_
#define TOBJ_REFINE_H_

#include <stddef.h>
#include <stdint.h>

#include "tiny_obj_c.h"

#ifdef __cplusplus
extern "C" {
#endif

enum {
  TOBJ_REFINE_EQUAL_AREA = 0, /* smoothing toward each star's centroid */
  TOBJ_REFINE_SHAPE = 1       /* Laplacian smoothing (rounder angles) */
};

typedef struct tobj_refine_options {
  double target_area; /* > 0: target triangle area */
  double target_edge; /* if target_area == 0: area of an equilateral
                         triangle with this edge length */
  int objective;      /* TOBJ_REFINE_* */
  uint32_t fallback_quality;    /* TOBJ_TESS_QUALITY_* for unrefined faces */
  size_t max_vertices_per_face; /* 0: 10000 */
  int split_boundary; /* split edges into ~target-length pieces (default 1);
                         points depend on the edge's two vertex indices
                         only and are shared, so meshes stay watertight */
} tobj_refine_options;

/* One triangle mesh for the whole scene. positions start with the scene's
 * vertices in their original order (so original indices stay valid), then
 * the new ones; likewise normals and texcoords. */
typedef struct tobj_refine_mesh {
  double *positions; /* xyz */
  size_t num_positions;
  double *normals; /* xyz */
  size_t num_normals;
  double *texcoords; /* uv */
  size_t num_texcoords;
  tobj_index *indices; /* 3 per triangle */
  size_t num_triangles;
  int *material_ids;    /* per triangle */
  uint32_t *shape_ids;  /* per triangle */
  size_t *source_faces; /* per triangle: face index within its shape */
} tobj_refine_mesh;

typedef struct tobj_refine_report {
  size_t faces;          /* faces read */
  size_t refined;        /* got interior vertices */
  size_t small;          /* no lattice point fits: corners only */
  size_t fallback;       /* invalid or self-intersecting: corners only */
  size_t vertices_added; /* new positions (interior and edge points) */
} tobj_refine_report;

tobj_refine_options tobj_refine_default_options(void);

/* 0 on success; -1 on bad arguments or allocation failure (out is then
 * empty). report may be NULL. */
int tobj_refine_scene_d(const tobj_scene_d *scene, const tobj_refine_options *opt,
                        tobj_refine_mesh *out, tobj_refine_report *report);

void tobj_refine_mesh_free(tobj_refine_mesh *mesh);

#ifdef __cplusplus
}
#endif

#endif /* TOBJ_REFINE_H_ */
