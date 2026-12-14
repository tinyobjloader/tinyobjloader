/*
 * tobj_tess_pub.inc -- per-precision tessellation descriptor + entry point.
 * Included twice from tobj_tess.h. Do not include directly.
 */

typedef struct TOBJ_TESS_T(tobj_tess_desc) {
  const TOBJ_TESS_REAL *points; /* n*3 xyz, stride 3 */
  uint32_t n;
  const TOBJ_TESS_REAL *normal; /* [3]; used iff FLAG_NORMAL_GIVEN */
  uint32_t flags;

  uint32_t *out_indices; /* caller buffer; cap >= 3*(n-2), or NULL to alloc */
  uint32_t out_cap;      /* capacity of out_indices in uint32 units */

  void *scratch;       /* >= tobj_tess_scratch_size(n), or NULL to alloc */
  size_t scratch_size; /* size of scratch in bytes */

  const tobj_tess_allocator *alloc; /* used only when buffers are missing */

  uint32_t quality; /* TOBJ_TESS_QUALITY_*; 0 = DEFAULT */
  uint8_t *out_pair; /* optional, n-2 entries: 1 = this triangle and the
                        next form a convex quad (QUAD; else all 0) */
} TOBJ_TESS_T(tobj_tess_desc);

/* Triangulate one polygon ring. Never crashes/loops for n >= 3. */
tobj_tess_status TOBJ_TESS_T(tobj_tess_polygon)(
    const TOBJ_TESS_T(tobj_tess_desc) * desc, tobj_tess_result *result);

/* Per-face status written by tobj_tess_faces (out_status). */
#ifndef TOBJ_TESS_FACE_STATUS_DEFINED
#define TOBJ_TESS_FACE_STATUS_DEFINED
#define TOBJ_TESS_FACE_OK 0u          /* clean triangulation (or n == 3) */
#define TOBJ_TESS_FACE_DEGENERATE 1u  /* n-2 triangles, best effort */
#define TOBJ_TESS_FACE_INVALID 2u     /* non-finite coordinates: 0 triangles */
#define TOBJ_TESS_FACE_FAN 3u         /* invalid vertex index: fan 0,i,i+1 */
#endif

/* Batch-triangulate the faces of a mesh (allocation-free; verified core).
 *
 *   points[3*npts]        vertex positions
 *   corner_v[cstride*k]   vertex index of corner k (faces are consecutive)
 *   arity[f], posok[f]    corner count (>= 3) and "all vertex indices of
 *                         face f lie in [0, npts)" (else fan fallback)
 *   ring[ring_cap]        >= 3*max_arity reals of scratch
 *   scratch[scratch_size] >= tobj_tess_scratch_size(max_arity) bytes,
 *                         16-byte aligned
 *   ftri[3*max_arity]     per-face triangle buffer (polygon output is staged
 *                         here, then copied to out)
 *   out[out_cap]          face-local corner triples, faces consecutive
 *   out_ntri[f], out_status[f]  triangles emitted and TOBJ_TESS_FACE_*
 *
 * Faces with n == 3 emit (0,1,2) without calling the tessellator. Returns 0
 * and sets *out_count (uint32 units written), or -1 if a buffer is too small
 * or an argument is invalid. */
int TOBJ_TESS_T(tobj_tess_faces)(
    const TOBJ_TESS_REAL *points, size_t npts, const int *corner_v,
    size_t cstride, const uint32_t *arity, const uint8_t *posok, size_t nf,
    TOBJ_TESS_REAL *ring, size_t ring_cap, void *scratch, size_t scratch_size,
    uint32_t *ftri, uint32_t *out, size_t out_cap, uint32_t *out_ntri,
    uint8_t *out_status, size_t *out_count);

/* tobj_tess_faces with TOBJ_TESS_FLAG_* applied to every face with n > 3
 * (NORMAL_GIVEN is ignored: the batch has no per-face normals). */
int TOBJ_TESS_T(tobj_tess_faces_flags)(
    const TOBJ_TESS_REAL *points, size_t npts, const int *corner_v,
    size_t cstride, const uint32_t *arity, const uint8_t *posok, size_t nf,
    TOBJ_TESS_REAL *ring, size_t ring_cap, void *scratch, size_t scratch_size,
    uint32_t *ftri, uint32_t *out, size_t out_cap, uint32_t *out_ntri,
    uint8_t *out_status, size_t *out_count, uint32_t flags);

/* tobj_tess_faces_flags with a TOBJ_TESS_QUALITY_* objective for every face;
 * it takes effect only when scratch_size >= tobj_tess_scratch_size_quality
 * of the largest face. out_pair (optional, one entry per output triangle)
 * receives the QUAD pairing flags, 0 elsewhere. */
int TOBJ_TESS_T(tobj_tess_faces_quality)(
    const TOBJ_TESS_REAL *points, size_t npts, const int *corner_v,
    size_t cstride, const uint32_t *arity, const uint8_t *posok, size_t nf,
    TOBJ_TESS_REAL *ring, size_t ring_cap, void *scratch, size_t scratch_size,
    uint32_t *ftri, uint32_t *out, size_t out_cap, uint32_t *out_ntri,
    uint8_t *out_status, size_t *out_count, uint32_t flags, uint32_t quality,
    uint8_t *out_pair);
