/*
 * tobj_tess_impl.inc -- per-precision projection + dispatch.
 * Included twice from tobj_tess.c. Do not include directly.
 */

/* Project the 3D ring into w->p2d (double). Returns 1 normally, 0 if the
 * polygon is fully degenerate (collinear/zero-area) and a bbox fallback was
 * used. Never fails. */
static int TOBJ_TESS_T(tobj_tess_project)(const TOBJ_TESS_REAL *pts, uint32_t n,
                                          const TOBJ_TESS_REAL *given_normal,
                                          uint32_t flags, tobj_tess_work *w) {
  double cx = (double)pts[0], cy = (double)pts[1], cz = (double)pts[2];
  double coordmax = 0.0;
  for (uint32_t i = 0; i < 3u * n; i++) {
    double a = tobj_dabs((double)pts[i]);
    if (a > coordmax) coordmax = a;
  }

  double nx = 0, ny = 0, nz = 0;
  if (flags & TOBJ_TESS_FLAG_NORMAL_GIVEN) {
    nx = (double)given_normal[0];
    ny = (double)given_normal[1];
    nz = (double)given_normal[2];
  } else {
    for (uint32_t k = 0; k < n; k++) {
      uint32_t j = (k + 1u) % n;
      double ax = (double)pts[3 * k], ay = (double)pts[3 * k + 1],
             az = (double)pts[3 * k + 2];
      double bx = (double)pts[3 * j], by = (double)pts[3 * j + 1],
             bz = (double)pts[3 * j + 2];
      nx += (ay - by) * (az + bz);
      ny += (az - bz) * (ax + bx);
      nz += (ax - bx) * (ay + by);
    }
  }
  double len2 = nx * nx + ny * ny + nz * nz;
  double cm2 = coordmax * coordmax;
  double thresh = cm2 * cm2 * TOBJ_TESS_REL_N;

  if (tobj_is_finite(len2) && len2 > thresh && len2 > 0.0) {
    /* in-plane basis (unnormalized: only orientation signs matter) */
    double wx = nx, wy = ny, wz = nz;
    double ax = tobj_dabs(wx), ay = tobj_dabs(wy), az = tobj_dabs(wz);
    double sx = 0, sy = 0, sz = 0;
    if (ax <= ay && ax <= az)
      sx = 1;
    else if (ay <= az)
      sy = 1;
    else
      sz = 1;
    /* u = w x s, v = w x u */
    double ux = wy * sz - wz * sy;
    double uy = wz * sx - wx * sz;
    double uz = wx * sy - wy * sx;
    double vx = wy * uz - wz * uy;
    double vy = wz * ux - wx * uz;
    double vz = wx * uy - wy * ux;
    for (uint32_t k = 0; k < n; k++) {
      double dx = (double)pts[3 * k] - cx;
      double dy = (double)pts[3 * k + 1] - cy;
      double dz = (double)pts[3 * k + 2] - cz;
      w->p2d[2 * k] = dx * ux + dy * uy + dz * uz;
      w->p2d[2 * k + 1] = dx * vx + dy * vy + dz * vz;
    }
    return 1;
  }

  /* Fallback: drop the smallest-extent axis, keep the other two raw axes. */
  double mn0 = (double)pts[0], mx0 = mn0;
  double mn1 = (double)pts[1], mx1 = mn1;
  double mn2 = (double)pts[2], mx2 = mn2;
  for (uint32_t k = 0; k < n; k++) {
    double v0 = (double)pts[3 * k + 0];
    if (v0 < mn0) mn0 = v0;
    if (v0 > mx0) mx0 = v0;
    double v1 = (double)pts[3 * k + 1];
    if (v1 < mn1) mn1 = v1;
    if (v1 > mx1) mx1 = v1;
    double v2 = (double)pts[3 * k + 2];
    if (v2 < mn2) mn2 = v2;
    if (v2 > mx2) mx2 = v2;
  }
  double span0 = mx0 - mn0;
  double span1 = mx1 - mn1;
  double span2 = mx2 - mn2;
  int drop = 0;
  if (span1 < span0) drop = 1;
  if (span2 < (drop == 0 ? span0 : (drop == 1 ? span1 : span2))) drop = 2;
  int a0 = (drop == 0) ? 1 : 0;
  int a1 = (drop == 2) ? 1 : 2;
  for (uint32_t k = 0; k < n; k++) {
    double p0 = (double)pts[3 * k + 0];
    double p1 = (double)pts[3 * k + 1];
    double p2 = (double)pts[3 * k + 2];
    double x = (drop == 0) ? p1 : p0;
    double y = (drop == 2) ? p1 : p2;
    w->p2d[2 * k] = x - (drop == 0 ? cy : cx);
    w->p2d[2 * k + 1] = y - ((drop == 2) ? cy : cz);
  }
  return 0;
}

/* Shape penalty of 3D triangle (a,b,c): S^2 / |cross|^2 with S the sum of
 * squared edge lengths (no sqrt). 12 for an equilateral triangle, growing
 * without bound for slivers; scale invariant. */
static double TOBJ_TESS_T(tobj_tess_penalty)(const TOBJ_TESS_REAL *p, uint32_t a,
                                             uint32_t b, uint32_t c) {
  double ux = (double)p[3 * b] - (double)p[3 * a];
  double uy = (double)p[3 * b + 1] - (double)p[3 * a + 1];
  double uz = (double)p[3 * b + 2] - (double)p[3 * a + 2];
  double vx = (double)p[3 * c] - (double)p[3 * a];
  double vy = (double)p[3 * c + 1] - (double)p[3 * a + 1];
  double vz = (double)p[3 * c + 2] - (double)p[3 * a + 2];
  double wx = vx - ux, wy = vy - uy, wz = vz - uz;
  double cx = uy * vz - uz * vy, cy = uz * vx - ux * vz, cz = ux * vy - uy * vx;
  double s = ux * ux + uy * uy + uz * uz + vx * vx + vy * vy + vz * vz +
             wx * wx + wy * wy + wz * wz;
  double c2 = cx * cx + cy * cy + cz * cz;
  if (!(c2 > 0.0) || !tobj_is_finite(s) || !tobj_is_finite(c2)) return 1e300;
  double r = (s * s) / c2;
  return tobj_is_finite(r) ? r : 1e300;
}

/* Optimal triangulation of a simple ring (5 <= n <= TOBJ_TESS_DP_MAX) by
 * interval DP over valid chords, minimising the summed 3D shape penalty
 * (additive, so the DP is exact). Every triangle is strictly convex in 2D.
 * Returns 1 and writes n-2 triangles, or 0 when the ring admits no such
 * triangulation (non-simple / degenerate input), leaving `out` to the ear
 * clipper. */
static int TOBJ_TESS_T(tobj_tess_try_dp)(const TOBJ_TESS_REAL *pts,
                                          tobj_tess_work *w, uint32_t n,
                                          uint32_t *out, uint32_t flags) {
  if (flags & (TOBJ_TESS_FLAG_FORCE_FAN | TOBJ_TESS_FLAG_ASSUME_CONVEX |
               TOBJ_TESS_FLAG_NO_DP))
    return 0;
  if (n < 5u || n > TOBJ_TESS_DP_MAX || w->dpq == NULL) return 0;
  int ws = tobj_tess_winding(w, n);
  if (n > TOBJ_TESS_DP_CONVEX_MAX) {
    uint32_t convex = 0;
    for (uint32_t i = 0; i < n; i++)
      if (ws * tobj_orient_sign(tobj_tess_pt(w, (i + n - 1u) % n),
                                tobj_tess_pt(w, i),
                                tobj_tess_pt(w, (i + 1u) % n)) > 0)
        convex++;
    if (convex == n) return 0;
  }
  tobj_tess_dp_chords(w, n, ws);
  for (uint32_t d = 1; d < n; d++) {
    for (uint32_t i = 0; i + d < n; i++) {
      uint32_t j = i + d;
      double best = -1.0; /* -1: infeasible */
      uint32_t bk = 0;
      if (d == 1) {
        best = 0.0;
      } else if (w->dpv[i * n + j]) {
        for (uint32_t m = i + 1u; m < j; m++) {
          if (!w->dpv[i * n + m] || !w->dpv[m * n + j]) continue;
          double cl = w->dpq[i * n + m], cr = w->dpq[m * n + j];
          if (cl < 0.0 || cr < 0.0) continue;
          if (ws * tobj_orient_sign(tobj_tess_pt(w, i), tobj_tess_pt(w, m),
                                    tobj_tess_pt(w, j)) <= 0)
            continue;
          double c = cl + cr + TOBJ_TESS_T(tobj_tess_penalty)(pts, i, m, j);
          if (bk == 0 || c < best) {
            best = c;
            bk = m;
          }
        }
        if (bk == 0) best = -1.0;
      }
      w->dpq[i * n + j] = best;
      w->dpk[i * n + j] = (uint8_t)bk;
    }
  }
  if (w->dpq[n - 1u] < 0.0) return 0;
  tobj_tess_dp_emit(w, n, out);
  return 1;
}

/* Verified-friendly result initialisation: a single zeroing call plus one
 * typed status store, so its MiniC body refines as one simple sequence. */
static void TOBJ_TESS_T(tobj_tess_result_init)(tobj_tess_result * r) {
  r->indices = NULL;
  r->num_triangles = 0;
  r->indices_allocated = 0;
  r->status = TOBJ_TESS_INVALID;
}

/* Verified-friendly core: caller provides output and scratch buffers. */
static tobj_tess_status TOBJ_TESS_T(tobj_tess_polygon_core)(
    const TOBJ_TESS_T(tobj_tess_desc) * desc, tobj_tess_result *result) {
  result->indices = NULL;
  result->num_triangles = 0;
  result->indices_allocated = 0;
  result->status = TOBJ_TESS_INVALID;

  if (!desc || !desc->points) return TOBJ_TESS_INVALID;
  uint32_t n = desc->n;
  if (n < 3) return TOBJ_TESS_INVALID;

  for (uint32_t i = 0; i < 3u * n; i++) {
    if (!tobj_is_finite((double)desc->points[i])) return TOBJ_TESS_INVALID;
  }

  uint32_t tri = n - 2u;
  uint32_t need_out = tri * 3u;

  if (!desc->out_indices || desc->out_cap < need_out) {
    result->status = TOBJ_TESS_OOM;
    return TOBJ_TESS_OOM;
  }
  uint32_t *out = desc->out_indices;

  size_t need_scratch = tobj_tess_scratch_size(n);
  if (!desc->scratch || desc->scratch_size < need_scratch) {
    result->status = TOBJ_TESS_OOM;
    return TOBJ_TESS_OOM;
  }
  unsigned char *sb = (unsigned char *)desc->scratch;
  tobj_tess_work *w = (tobj_tess_work *)sb;
  size_t wsize = tobj_tess_align(sizeof(tobj_tess_work), 16);
  tobj_tess_work_bind(w, (void *)(sb + wsize), desc->scratch_size, n);

  /* Declaration split from initialisation: `proj_ok = ...` is translated as a
   * statement-level call, preserving the memory the callee writes. */
  int proj_ok;
  proj_ok = TOBJ_TESS_T(tobj_tess_project)(desc->points, n, desc->normal,
                                           desc->flags, w);

  tobj_tess_status status;
  uint32_t k = 0;

  if (n == 3) {
    tobj_tess_emit(out, &k, 0, 1, 2);
    /* Calls in declaration initialisers would be lowered to read-only
     * expression calls by the MiniC translator; split them (they write no
     * memory, but the callee's frame must still be a statement call). */
    double ar;
    double scale;
    ar = tobj_dabs(tobj_orient2d(&w->p2d[0], &w->p2d[2], &w->p2d[4]));
    scale = tobj_tess_scale2d(w->p2d, n);
    status = ar <= scale * scale * TOBJ_TESS_REL ? TOBJ_TESS_DEGENERATE_BESTEFFORT
                                                 : TOBJ_TESS_OK;
  } else if (n == 4) {
    double scale;
    double eps;
    scale = tobj_tess_scale2d(w->p2d, n);
    eps = scale * scale * TOBJ_TESS_REL;
    const double *p0 = &w->p2d[0], *p1 = &w->p2d[2], *p2 = &w->p2d[4],
                 *p3 = &w->p2d[6];
    double o012 = tobj_orient2d(p0, p1, p2);
    double o023 = tobj_orient2d(p0, p2, p3);
    double o123 = tobj_orient2d(p1, p2, p3);
    double o130 = tobj_orient2d(p1, p3, p0);
    int d02 = (tobj_dabs(o012) > eps && tobj_dabs(o023) > eps &&
               ((o012 > 0) == (o023 > 0)));
    int d13 = (tobj_dabs(o123) > eps && tobj_dabs(o130) > eps &&
               ((o123 > 0) == (o130 > 0)));
    int split02;
    status = TOBJ_TESS_OK;
    if (d02 && !d13) {
      split02 = 1;
    } else if (d13 && !d02) {
      split02 = 0;
    } else {
      const TOBJ_TESS_REAL *q = desc->points;
      double e02x = (double)q[6] - (double)q[0];
      double e02y = (double)q[7] - (double)q[1];
      double e02z = (double)q[8] - (double)q[2];
      double e13x = (double)q[9] - (double)q[3];
      double e13y = (double)q[10] - (double)q[4];
      double e13z = (double)q[11] - (double)q[5];
      double s02 = e02x * e02x + e02y * e02y + e02z * e02z;
      double s13 = e13x * e13x + e13y * e13y + e13z * e13z;
      split02 = s02 <= s13;
      if (!d02 && !d13) status = TOBJ_TESS_DEGENERATE_BESTEFFORT;
    }
    if (split02) {
      tobj_tess_emit(out, &k, 0, 1, 2);
      tobj_tess_emit(out, &k, 0, 2, 3);
    } else {
      tobj_tess_emit(out, &k, 0, 1, 3);
      tobj_tess_emit(out, &k, 1, 2, 3);
    }
  } else if (TOBJ_TESS_T(tobj_tess_try_dp)(desc->points, w, n, out,
                                           desc->flags)) {
    status = TOBJ_TESS_OK;
  } else {
    status = tobj_tess_run2d(w, n, out, desc->flags);
  }

  if (!proj_ok && status == TOBJ_TESS_OK) status = TOBJ_TESS_DEGENERATE_BESTEFFORT;

  result->indices = out;
  result->num_triangles = tri;
  result->indices_allocated = 0;
  result->status = status;
  return status;
}

tobj_tess_status TOBJ_TESS_T(tobj_tess_polygon)(
    const TOBJ_TESS_T(tobj_tess_desc) * desc, tobj_tess_result *result) {
  TOBJ_TESS_T(tobj_tess_result_init)(result);

  if (!desc || !desc->points) return TOBJ_TESS_INVALID;
  uint32_t n = desc->n;
  if (n < 3) return TOBJ_TESS_INVALID;

  uint32_t tri = n - 2u;
  uint32_t need_out = tri * 3u;
  size_t need_scratch = tobj_tess_scratch_size(n);

  /* Verified path: caller supplies both output and scratch buffers. The
   * allocation-free core validates the coordinates itself. */
  if (desc->out_indices && desc->out_cap >= need_out &&
      desc->scratch && desc->scratch_size >= need_scratch) {
    tobj_tess_status core_status =
        TOBJ_TESS_T(tobj_tess_polygon_core)(desc, result);
    return core_status;
  }

  /* reject non-finite coordinates */
  for (uint32_t i = 0; i < 3u * n; i++) {
    if (!tobj_is_finite((double)desc->points[i])) return TOBJ_TESS_INVALID;
  }

  /* resolve output buffer */
  uint32_t *out = NULL;
  int out_alloc = 0;
  if (desc->out_indices && desc->out_cap >= need_out) {
    out = desc->out_indices;
  } else if (desc->alloc && desc->alloc->alloc) {
    out = (uint32_t *)desc->alloc->alloc(desc->alloc->ud,
                                         need_out * sizeof(uint32_t));
    if (!out) {
      result->status = TOBJ_TESS_OOM;
      return TOBJ_TESS_OOM;
    }
    out_alloc = 1;
  } else {
    result->status = TOBJ_TESS_OOM;
    return TOBJ_TESS_OOM;
  }

  /* resolve scratch */
  void *scratch = NULL;
  size_t scratch_have = need_scratch;
  int scratch_alloc = 0;
  unsigned char stackbuf[TOBJ_TESS_STACK_BYTES];
  if (desc->scratch && desc->scratch_size >= need_scratch) {
    scratch = desc->scratch;
    scratch_have = desc->scratch_size;
  } else if (n <= TOBJ_TESS_STACK_N && need_scratch <= sizeof(stackbuf)) {
    scratch = stackbuf;
    scratch_have = sizeof(stackbuf);
  } else if (desc->alloc && desc->alloc->alloc) {
    scratch_have = tobj_tess_scratch_size_dp(n);
    scratch = desc->alloc->alloc(desc->alloc->ud, scratch_have);
    if (!scratch) {
      if (out_alloc) desc->alloc->free(desc->alloc->ud, out);
      result->status = TOBJ_TESS_OOM;
      return TOBJ_TESS_OOM;
    }
    scratch_alloc = 1;
  } else {
    if (out_alloc && desc->alloc) desc->alloc->free(desc->alloc->ud, out);
    result->status = TOBJ_TESS_OOM;
    return TOBJ_TESS_OOM;
  }

  tobj_tess_work w;
  tobj_tess_work_bind(&w, scratch, scratch_have, n);

  int proj_ok;
  proj_ok = TOBJ_TESS_T(tobj_tess_project)(desc->points, n, desc->normal,
                                           desc->flags, &w);

  tobj_tess_status status;
  uint32_t k = 0;

  if (n == 3) {
    tobj_tess_emit(out, &k, 0, 1, 2);
    double ar;
    double scale;
    ar = tobj_dabs(tobj_orient2d(&w.p2d[0], &w.p2d[2], &w.p2d[4]));
    scale = tobj_tess_scale2d(w.p2d, n);
    status = ar <= scale * scale * TOBJ_TESS_REL ? TOBJ_TESS_DEGENERATE_BESTEFFORT
                                                 : TOBJ_TESS_OK;
  } else if (n == 4) {
    double scale;
    double eps;
    scale = tobj_tess_scale2d(w.p2d, n);
    eps = scale * scale * TOBJ_TESS_REL;
    const double *p0 = &w.p2d[0], *p1 = &w.p2d[2], *p2 = &w.p2d[4],
                 *p3 = &w.p2d[6];
    double o012 = tobj_orient2d(p0, p1, p2);
    double o023 = tobj_orient2d(p0, p2, p3);
    double o123 = tobj_orient2d(p1, p2, p3);
    double o130 = tobj_orient2d(p1, p3, p0);
    int d02 = (tobj_dabs(o012) > eps && tobj_dabs(o023) > eps &&
               ((o012 > 0) == (o023 > 0)));
    int d13 = (tobj_dabs(o123) > eps && tobj_dabs(o130) > eps &&
               ((o123 > 0) == (o130 > 0)));
    int split02;
    status = TOBJ_TESS_OK;
    if (d02 && !d13) {
      split02 = 1;
    } else if (d13 && !d02) {
      split02 = 0;
    } else {
      /* convex (both internal) or degenerate (neither): shorter 3D diagonal */
      const TOBJ_TESS_REAL *q = desc->points;
      double e02x = (double)q[6] - (double)q[0];
      double e02y = (double)q[7] - (double)q[1];
      double e02z = (double)q[8] - (double)q[2];
      double e13x = (double)q[9] - (double)q[3];
      double e13y = (double)q[10] - (double)q[4];
      double e13z = (double)q[11] - (double)q[5];
      double s02 = e02x * e02x + e02y * e02y + e02z * e02z;
      double s13 = e13x * e13x + e13y * e13y + e13z * e13z;
      split02 = s02 <= s13;
      if (!d02 && !d13) status = TOBJ_TESS_DEGENERATE_BESTEFFORT;
    }
    if (split02) {
      tobj_tess_emit(out, &k, 0, 1, 2);
      tobj_tess_emit(out, &k, 0, 2, 3);
    } else {
      tobj_tess_emit(out, &k, 0, 1, 3);
      tobj_tess_emit(out, &k, 1, 2, 3);
    }
  } else if (TOBJ_TESS_T(tobj_tess_try_dp)(desc->points, &w, n, out,
                                           desc->flags)) {
    status = TOBJ_TESS_OK;
  } else {
    status = tobj_tess_run2d(&w, n, out, desc->flags);
  }

  if (!proj_ok && status == TOBJ_TESS_OK) status = TOBJ_TESS_DEGENERATE_BESTEFFORT;

  if (scratch_alloc) desc->alloc->free(desc->alloc->ud, scratch);

  result->indices = out;
  result->num_triangles = tri;
  result->indices_allocated = out_alloc;
  result->status = status;
  return status;
}

/* Fan triangles (0, t+1, t+2), t < ntri, at out[k..]. */
static void TOBJ_TESS_T(tobj_tess_fan_fill)(uint32_t *out, size_t k, uint32_t ntri) {
  for (uint32_t t = 0; t < ntri; t = t + 1u) {
    out[k + 3u * t + 0u] = 0u;
    out[k + 3u * t + 1u] = t + 1u;
    out[k + 3u * t + 2u] = t + 2u;
  }
}

/* Copy the n corner positions of a face into ring; -1 on a bad index. */
static int TOBJ_TESS_T(tobj_tess_gather)(const TOBJ_TESS_REAL *points, size_t npts,
                                         const int *corner_v, size_t cstride,
                                         size_t c, uint32_t n,
                                         TOBJ_TESS_REAL *ring) {
  for (uint32_t j = 0; j < n; j = j + 1u) {
    int vi = corner_v[(c + j) * cstride];
    if (vi < 0 || (size_t)vi >= npts) return -1;
    size_t s = 3u * (size_t)vi;
    /* bytewise copy: the ring holds exactly the input coordinate bits */
    tobj_memcpy(ring + 3u * j, points + s, 3u * sizeof(TOBJ_TESS_REAL));
  }
  return 0;
}

/* Tessellate one gathered ring of n >= 4 corners into out[k..]; writes the
 * face's triangle count and status. Returns -1 on OOM. The triangle count is
 * n - 2 unless the ring is invalid (tobj_tess_polygon_core reports exactly
 * that in result.num_triangles). */
static int TOBJ_TESS_T(tobj_tess_face_poly)(TOBJ_TESS_REAL *ring, uint32_t n,
                                            uint32_t *out, size_t k,
                                            void *scratch, size_t scratch_size,
                                            uint32_t *ftri, uint32_t *out_ntri,
                                            uint8_t *out_status, size_t f) {
  TOBJ_TESS_T(tobj_tess_desc) desc;
  desc.points = ring;
  desc.n = n;
  /* Never read (flags has no NORMAL_GIVEN); a valid non-null pointer keeps
   * the verified polygon-core precondition uniform. */
  desc.normal = ring;
  desc.flags = 0u;
  desc.out_indices = ftri; /* per-face buffer; copied to out[k..] below */
  desc.out_cap = 3u * (n - 2u);
  desc.scratch = scratch;
  desc.scratch_size = scratch_size;
  desc.alloc = NULL;
  tobj_tess_result res;
  tobj_tess_status ts;
  ts = TOBJ_TESS_T(tobj_tess_polygon_core)(&desc, &res);
  if (ts == TOBJ_TESS_OOM) return -1;
  uint32_t ntri = ts == TOBJ_TESS_INVALID ? 0u : n - 2u;
  uint8_t st = (uint8_t)TOBJ_TESS_FACE_OK;
  if (ts == TOBJ_TESS_INVALID) {
    st = (uint8_t)TOBJ_TESS_FACE_INVALID;
  } else if (ts == TOBJ_TESS_DEGENERATE_BESTEFFORT) {
    st = (uint8_t)TOBJ_TESS_FACE_DEGENERATE;
  }
  tobj_memcpy(out + k, ftri, 3u * (size_t)ntri * sizeof(uint32_t));
  out_ntri[f] = ntri;
  out_status[f] = st;
  return 0;
}

/* Batch face triangulation over caller buffers; see tobj_tess_pub.inc. */
int TOBJ_TESS_T(tobj_tess_faces)(
    const TOBJ_TESS_REAL *points, size_t npts, const int *corner_v,
    size_t cstride, const uint32_t *arity, const uint8_t *posok, size_t nf,
    TOBJ_TESS_REAL *ring, size_t ring_cap, void *scratch, size_t scratch_size,
    uint32_t *ftri, uint32_t *out, size_t out_cap, uint32_t *out_ntri,
    uint8_t *out_status, size_t *out_count) {
  size_t k = 0; /* uint32 units written to out */
  size_t c = 0; /* first corner of the current face */
  for (size_t f = 0; f < nf; f = f + 1) {
    uint32_t n = arity[f];
    if (n < 3u) return -1;
    uint32_t ntri = n - 2u;
    if (k + 3u * (size_t)ntri > out_cap) return -1;
    if (n == 3u) {
      out[k + 0] = 0u;
      out[k + 1] = 1u;
      out[k + 2] = 2u;
      out_ntri[f] = 1u;
      out_status[f] = (uint8_t)TOBJ_TESS_FACE_OK;
    } else if (!posok[f]) {
      TOBJ_TESS_T(tobj_tess_fan_fill)(out, k, ntri);
      out_ntri[f] = ntri;
      out_status[f] = (uint8_t)TOBJ_TESS_FACE_FAN;
    } else {
      if (3u * (size_t)n > ring_cap) return -1;
      int g;
      g = TOBJ_TESS_T(tobj_tess_gather)(points, npts, corner_v, cstride, c, n, ring);
      if (g != 0) return -1;
      int r;
      r = TOBJ_TESS_T(tobj_tess_face_poly)(ring, n, out, k, scratch, scratch_size,
                                          ftri, out_ntri, out_status, f);
      if (r != 0) return -1;
    }
    k = k + 3u * (size_t)out_ntri[f];
    c = c + n;
  }
  *out_count = k;
  return 0;
}
