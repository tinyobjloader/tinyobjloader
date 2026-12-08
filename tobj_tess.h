/*
 * tobj_tess.h -- robust & fast polygon tessellation for tiny_obj_c.
 *
 * Triangulates a single polygon ring (the corner loop of an .obj face),
 * including pathological / degenerate input: concave, collinear, coincident,
 * zero-area, non-planar, and self-intersecting polygons. It never crashes or
 * loops forever and, for any n >= 3, always emits exactly n-2 triangles.
 *
 * Output indices are ring-local (0..n-1); the caller maps them back to its
 * own per-corner attribute records.
 *
 * Pure C11, no libc dependency (no malloc, no math.h). Reentrant: all state
 * lives on the stack or in caller-provided scratch, so it is safe to call
 * from worker threads concurrently.
 *
 * SPDX-License-Identifier: MIT
 */
#ifndef TOBJ_TESS_H_
#define TOBJ_TESS_H_

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef enum tobj_tess_status {
  TOBJ_TESS_OK = 0,                 /* clean triangulation */
  TOBJ_TESS_DEGENERATE_BESTEFFORT,  /* n-2 tris emitted, but input was bad */
  TOBJ_TESS_INVALID,                /* n<3 / bad args / non-finite: 0 tris */
  TOBJ_TESS_OOM                     /* needed allocation but none available */
} tobj_tess_status;

enum {
  TOBJ_TESS_FLAG_NONE = 0,
  TOBJ_TESS_FLAG_ASSUME_CONVEX = 1u << 0, /* skip convexity test, fan */
  TOBJ_TESS_FLAG_FORCE_FAN = 1u << 1,     /* always fan from corner 0 */
  TOBJ_TESS_FLAG_NORMAL_GIVEN = 1u << 2,  /* use desc->normal, skip Newell */
  TOBJ_TESS_FLAG_NO_DP = 1u << 3          /* never use the optimal DP path */
};

/* Triangle-quality objective (tobj_tess_desc.quality). Only the choice of
 * diagonals changes: the output still has n-2 triangles over the face's
 * own corners. DEFAULT is the plain exact triangulation. The others need
 * scratch of at least tobj_tess_scratch_size_quality(n) (silently DEFAULT
 * otherwise), use the DP on every face of 5..TOBJ_TESS_DP_MAX corners
 * (SHAPE and QUAD skip it on strictly convex faces, where the flips alone
 * reach the Delaunay result), then improve any face by diagonal flips that
 * keep every triangle strictly convex (exact orientation):
 *   SHAPE  near-equilateral: Delaunay flips. Faces lying in an axis plane
 *          use the exact incircle test (max-min-angle triangulation); other
 *          faces the 3D criterion (opposite angles summing past 180 deg).
 *   AREA   equal areas: DP minimising the sum of squared areas (= the area
 *          variance, the total being fixed), then flips that lower it.
 *   QUAD   SHAPE, then the triangles paired into strictly convex quads: a
 *          maximum matching of the dual tree (most pairs, then the most
 *          rectangular). Each pair is emitted consecutively, sharing its
 *          diagonal as the first triangle's edge 1->2 and the second's
 *          2->1, and flagged in tobj_tess_desc.out_pair.
 * Other values behave as DEFAULT. */
enum {
  TOBJ_TESS_QUALITY_DEFAULT = 0,
  TOBJ_TESS_QUALITY_SHAPE = 1,
  TOBJ_TESS_QUALITY_AREA = 2,
  TOBJ_TESS_QUALITY_QUAD = 3
};

/* Faces with 5..TOBJ_TESS_DP_MAX corners are triangulated by an exact
 * O(n^3) dynamic program that minimises the summed 3D shape penalty
 * (sum of squared edge lengths squared over squared doubled area; slivers
 * cost without bound) over all valid triangulations, when the scratch buffer has room
 * for its tables (see tobj_tess_scratch_size_dp). Larger faces, too-small
 * scratch, FLAG_NO_DP and non-simple rings use exact ear clipping. */
#ifndef TOBJ_TESS_DP_MAX
#define TOBJ_TESS_DP_MAX 16u
#endif

/* Strictly convex faces use the DP only up to this many corners; above it
 * the O(n^3) cost outweighs the better triangle shapes, and they take the
 * O(n) fan path instead. */
#ifndef TOBJ_TESS_DP_CONVEX_MAX
#define TOBJ_TESS_DP_CONVEX_MAX 8u
#endif

/* Ear clipping of faces with at least TOBJ_TESS_Z_MIN corners finds the
 * reflex corners near a candidate ear through a z-order (Morton) index,
 * when the scratch buffer has room for it (tobj_tess_scratch_size_dp).
 * Only the search is pruned; the ear test stays exact, so the output is
 * identical to the linear search. */
#ifndef TOBJ_TESS_Z_MIN
#define TOBJ_TESS_Z_MIN 64u
#endif

/* Optional allocator (used only when scratch / out_indices are not supplied). */
typedef struct tobj_tess_allocator {
  void *(*alloc)(void *ud, size_t size);
  void (*free)(void *ud, void *ptr);
  void *ud;
} tobj_tess_allocator;

/* Worst-case scratch size (in bytes) needed to tessellate n vertices with no
 * dynamic allocation. Pure function. */
size_t tobj_tess_scratch_size(uint32_t n);

/* Scratch size that also enables the DP path for n <= TOBJ_TESS_DP_MAX and
 * the z-order ear search for n >= TOBJ_TESS_Z_MIN. Monotone in n. */
size_t tobj_tess_scratch_size_dp(uint32_t n);

/* Scratch for a quality objective other than DEFAULT: the DP size plus the
 * flip pass's adjacency (about 21 * 3 * n bytes). Monotone in n. */
size_t tobj_tess_scratch_size_quality(uint32_t n);

/* Exact signs on 2D points (x, y), as used inside the tessellator.
 * orient2d: > 0 iff a, b, c turn counterclockwise; exact for coordinate
 * magnitudes in [2^-400, 2^400] or zero. incircle2d: > 0 iff d lies
 * strictly inside the circle through counterclockwise a, b, c; exact for
 * magnitudes in [2^-180, 2^180] or zero. */
int tobj_tess_orient2d(const double *a, const double *b, const double *c);
int tobj_tess_incircle2d(const double *a, const double *b, const double *c,
                         const double *d);

typedef struct tobj_tess_result {
  uint32_t *indices;      /* == desc->out_indices, or an allocated block */
  uint32_t num_triangles; /* n-2 on success */
  int indices_allocated;  /* 1 => free indices with the allocator */
  tobj_tess_status status;
} tobj_tess_result;

#define TOBJ_TESS_CAT_(a, b) a##b
#define TOBJ_TESS_CAT(a, b) TOBJ_TESS_CAT_(a, b)
#define TOBJ_TESS_T(name) TOBJ_TESS_CAT(name, TOBJ_TESS_SUF)

#define TOBJ_TESS_REAL float
#define TOBJ_TESS_SUF _f
#include "tobj_tess_pub.inc"
#undef TOBJ_TESS_REAL
#undef TOBJ_TESS_SUF

#define TOBJ_TESS_REAL double
#define TOBJ_TESS_SUF _d
#include "tobj_tess_pub.inc"
#undef TOBJ_TESS_REAL
#undef TOBJ_TESS_SUF

#ifdef __cplusplus
}
#endif

#endif /* TOBJ_TESS_H_ */
