/*
 * tobj_tess_impl.inc -- per-precision projection + dispatch.
 * Included twice from tobj_tess.c. Do not include directly.
 */

static void TOBJ_TESS_T(tobj_tess_drop_fill)(const TOBJ_TESS_REAL *pts,
                                             uint32_t n, int drop,
                                             tobj_tess_work *w) {
  for (uint32_t k = 0; k < n; k++) {
    double p0 = (double)pts[3 * k + 0];
    double p1 = (double)pts[3 * k + 1];
    double p2 = (double)pts[3 * k + 2];
    w->p2d[2 * k] = (drop == 0) ? p1 : p0;
    w->p2d[2 * k + 1] = (drop == 2) ? p1 : p2;
  }
}

/* Project the 3D ring into w->p2d (double) by dropping one axis and copying
 * the other two coordinates unchanged, so the exact 2D predicates see
 * exactly the input's collinearities and turns (an affine map that rounds
 * would not preserve them). Axes are tried in order of decreasing normal
 * component, and the first whose projection is not exactly collinear is
 * kept: a planar face with nonzero area projects collinearly only onto a
 * plane its normal is perpendicular to, so rounding in the floating-point
 * normal cannot pick a collapsing axis. If every projection is collinear
 * the face is degenerate and the smallest-extent axis is dropped. Never
 * fails; degeneracy is left to the exact predicates of each path. */
static void TOBJ_TESS_T(tobj_tess_project)(const TOBJ_TESS_REAL *pts, uint32_t n,
                                           const TOBJ_TESS_REAL *given_normal,
                                           uint32_t flags, tobj_tess_work *w) {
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
  double ax = tobj_dabs(nx), ay = tobj_dabs(ny), az = tobj_dabs(nz);
  if (!(ax == ax)) ax = 0.0;
  if (!(ay == ay)) ay = 0.0;
  if (!(az == az)) az = 0.0;
  /* order the axes by decreasing normal component (ties: lower axis) */
  int d0 = 0, d1 = 1, d2 = 2;
  if (ay > ax) {
    d0 = 1;
    d1 = 0;
  }
  double a0 = d0 == 0 ? ax : ay, a1 = d1 == 0 ? ax : ay;
  if (az > a0) {
    d2 = d1;
    d1 = d0;
    d0 = 2;
  } else if (az > a1) {
    d2 = d1;
    d1 = 2;
  }
  TOBJ_TESS_T(tobj_tess_drop_fill)(pts, n, d0, w);
  if (!tobj_tess_flat(w, n)) return;
  TOBJ_TESS_T(tobj_tess_drop_fill)(pts, n, d1, w);
  if (!tobj_tess_flat(w, n)) return;
  TOBJ_TESS_T(tobj_tess_drop_fill)(pts, n, d2, w);
  if (!tobj_tess_flat(w, n)) return;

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
  if (span2 < (drop == 0 ? span0 : span1)) drop = 2;
  TOBJ_TESS_T(tobj_tess_drop_fill)(pts, n, drop, w);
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

/* Squared doubled 3D area of triangle (a,b,c): the AREA objective. */
static double TOBJ_TESS_T(tobj_tess_area_sq)(const TOBJ_TESS_REAL *p, uint32_t a,
                                             uint32_t b, uint32_t c) {
  double ux = (double)p[3 * b] - (double)p[3 * a];
  double uy = (double)p[3 * b + 1] - (double)p[3 * a + 1];
  double uz = (double)p[3 * b + 2] - (double)p[3 * a + 2];
  double vx = (double)p[3 * c] - (double)p[3 * a];
  double vy = (double)p[3 * c + 1] - (double)p[3 * a + 1];
  double vz = (double)p[3 * c + 2] - (double)p[3 * a + 2];
  double cx = uy * vz - uz * vy, cy = uz * vx - ux * vz, cz = ux * vy - uy * vx;
  double c2 = cx * cx + cy * cy + cz * cz;
  return tobj_is_finite(c2) ? c2 : 1e300;
}

/* Dot and squared cross of (a - x, b - x): cot(angle at x) = d / sqrt(c). */
static void TOBJ_TESS_T(tobj_tess_dotcross)(const TOBJ_TESS_REAL *p, uint32_t a,
                                            uint32_t b, uint32_t x, double *d,
                                            double *c) {
  double ux = (double)p[3 * a] - (double)p[3 * x];
  double uy = (double)p[3 * a + 1] - (double)p[3 * x + 1];
  double uz = (double)p[3 * a + 2] - (double)p[3 * x + 2];
  double vx = (double)p[3 * b] - (double)p[3 * x];
  double vy = (double)p[3 * b + 1] - (double)p[3 * x + 1];
  double vz = (double)p[3 * b + 2] - (double)p[3 * x + 2];
  double cx = uy * vz - uz * vy, cy = uz * vx - ux * vz, cz = ux * vy - uy * vx;
  *d = ux * vx + uy * vy + uz * vz;
  *c = cx * cx + cy * cy + cz * cz;
}

/* Edge (a,b) with opposite corners x and y is not locally Delaunay in 3D:
 * the angles at x and y sum past 180 degrees, i.e. cot x + cot y < 0, with
 * a relative margin. Squares replace the square roots (no libm). */
static int TOBJ_TESS_T(tobj_tess_angle_flip)(const TOBJ_TESS_REAL *p, uint32_t a,
                                             uint32_t b, uint32_t x, uint32_t y) {
  double dx, cx, dy, cy;
  TOBJ_TESS_T(tobj_tess_dotcross)(p, a, b, x, &dx, &cx);
  TOBJ_TESS_T(tobj_tess_dotcross)(p, a, b, y, &dy, &cy);
  if (!(cx > 0.0) || !(cy > 0.0) || !tobj_is_finite(cx) || !tobj_is_finite(cy))
    return 0;
  /* dx / sqrt(cx) + dy / sqrt(cy) < 0  <=>  dx sqrt(cy) < -dy sqrt(cx) */
  if (dx >= 0.0 && dy >= 0.0) return 0;
  if (dx < 0.0 && dy < 0.0) return 1;
  double l = dx * dx * cy, r = dy * dy * cx;
  if (!tobj_is_finite(l) || !tobj_is_finite(r)) return 0;
  return dx < 0.0 ? l > r * (1.0 + 1e-10) : r > l * (1.0 + 1e-10);
}

/* The face lies in an axis plane and p2d holds its exact other two
 * coordinates, so 2D angles are the true angles. */
static int TOBJ_TESS_T(tobj_tess_axis_plane)(const TOBJ_TESS_REAL *p,
                                             const tobj_tess_work *w,
                                             uint32_t n) {
  for (int ax = 0; ax < 3; ax++) {
    int u = ax == 0 ? 1 : 0, v = ax == 2 ? 1 : 2, same = 1;
    for (uint32_t i = 1; i < n && same; i++)
      same = (double)p[3 * i + ax] == (double)p[ax];
    if (!same) continue;
    if (w->p2d[0] == (double)p[u] && w->p2d[1] == (double)p[v]) return 1;
  }
  return 0;
}

/* Rectangularity of the 3D quad a,b,c,d (in ring order): 1 - the largest
 * squared corner cosine, so 1 for a rectangle and near 0 for a sliver. */
static double TOBJ_TESS_T(tobj_tess_quad_score)(const TOBJ_TESS_REAL *p,
                                                const uint32_t *q) {
  double worst = 0.0;
  for (uint32_t k = 0; k < 4u; k++) {
    uint32_t c = q[k], a = q[(k + 3u) % 4u], b = q[(k + 1u) % 4u];
    double d, c2;
    TOBJ_TESS_T(tobj_tess_dotcross)(p, a, b, c, &d, &c2);
    double l = d * d + c2; /* |u|^2 |v|^2 */
    if (!(l > 0.0) || !tobj_is_finite(l)) return 0.0;
    double cs = d * d / l;
    if (cs > worst) worst = cs;
  }
  return 1.0 - worst;
}

/* The quad of triangle t's half-edge e and its twin, as (x, A, y, B) for
 * t = (A, B, x) around e = A->B and the twin's apex y; 1 if it is strictly
 * convex (both other-diagonal triangles turn with the winding). */
static int TOBJ_TESS_T(tobj_tess_pair_quad)(const tobj_tess_work *w,
                                            const uint32_t *out,
                                            const uint32_t *nb, uint32_t e,
                                            int ws, uint32_t *q) {
  uint32_t t = e / 3u, s = e % 3u, g = nb[e], u = g / 3u, r = g % 3u;
  uint32_t A = out[3u * t + s], B = out[3u * t + (s + 1u) % 3u];
  uint32_t x = out[3u * t + (s + 2u) % 3u], y = out[3u * u + (r + 2u) % 3u];
  q[0] = x;
  q[1] = A;
  q[2] = y;
  q[3] = B;
  return ws * tobj_orient_sign(tobj_tess_pt((tobj_tess_work *)w, A),
                               tobj_tess_pt((tobj_tess_work *)w, y),
                               tobj_tess_pt((tobj_tess_work *)w, x)) > 0 &&
         ws * tobj_orient_sign(tobj_tess_pt((tobj_tess_work *)w, y),
                               tobj_tess_pt((tobj_tess_work *)w, B),
                               tobj_tess_pt((tobj_tess_work *)w, x)) > 0;
}

/* Pair the triangles into convex quads: a maximum matching of the dual
 * tree (a polygon triangulation's dual is a tree), by the number of pairs
 * first and the summed rectangularity second (leaf-up DP, no recursion).
 * Rewrites out so each pair is consecutive, the first triangle's edge
 * 1->2 being the second's edge 2->1 (their shared diagonal), and sets
 * out_pair[t] = 1 on the first of each pair. The arrays are the flip
 * pass's, reused: nb (twins) is read, the others are free. */
static void TOBJ_TESS_T(tobj_tess_pair)(const TOBJ_TESS_REAL *pts,
                                        const tobj_tess_work *w, uint32_t n,
                                        uint32_t *out, int ws,
                                        const uint32_t *nb, uint32_t *stk,
                                        uint32_t *idx, uint8_t *mark,
                                        uint64_t *key, uint8_t *out_pair) {
  const uint32_t NONE = 0xffffffffu;
  uint32_t T = n - 2u;
  uint32_t *parent = stk, *order = stk + T, *choice = stk + 2u * T;
  uint32_t *pe = idx; /* half-edge from a triangle to its parent */
  double *fs = (double *)key, *as = fs + T;
  uint32_t *fc = (uint32_t *)(as + T), *ac = fc + T;
  uint32_t q[4];
  for (uint32_t t = 0; t < T; t++) {
    mark[t] = 0;
    parent[t] = NONE;
    choice[t] = NONE;
  }
  uint32_t head = 0, tail = 1;
  order[0] = 0;
  mark[0] = 1;
  while (head < tail) {
    uint32_t v = order[head];
    head++;
    for (uint32_t s = 0; s < 3u; s++) {
      uint32_t g = nb[3u * v + s];
      if (g == NONE || mark[g / 3u]) continue;
      mark[g / 3u] = 1;
      parent[g / 3u] = v;
      pe[g / 3u] = g;
      order[tail] = g / 3u;
      tail++;
    }
  }
  for (uint32_t i = tail; i > 0u; i--) {
    uint32_t v = order[i - 1u];
    uint32_t c0 = 0;
    double s0 = 0.0;
    for (uint32_t s = 0; s < 3u; s++) {
      uint32_t g = nb[3u * v + s];
      if (g == NONE || g / 3u == parent[v] || parent[g / 3u] != v) continue;
      c0 += ac[g / 3u];
      s0 += as[g / 3u];
    }
    fc[v] = c0;
    fs[v] = s0;
    ac[v] = c0;
    as[v] = s0;
    for (uint32_t s = 0; s < 3u; s++) {
      uint32_t g = nb[3u * v + s];
      if (g == NONE || g / 3u == parent[v] || parent[g / 3u] != v) continue;
      uint32_t c = g / 3u;
      if (!TOBJ_TESS_T(tobj_tess_pair_quad)(w, out, nb, pe[c], ws, q)) continue;
      uint32_t cc = c0 - ac[c] + fc[c] + 1u;
      double cs = s0 - as[c] + fs[c] + TOBJ_TESS_T(tobj_tess_quad_score)(pts, q);
      if (cc > ac[v] || (cc == ac[v] && cs > as[v] + 1e-12)) {
        ac[v] = cc;
        as[v] = cs;
        choice[v] = c;
      }
    }
  }
  /* top-down: mark[t] = 1 if t is paired with its parent */
  for (uint32_t t = 0; t < T; t++) {
    mark[t] = 0;
    pe[t] = NONE; /* now: partner */
  }
  for (uint32_t i = 0; i < tail; i++) {
    uint32_t v = order[i];
    if (mark[v] || choice[v] == NONE) continue;
    mark[choice[v]] = 1;
    pe[v] = choice[v];
    pe[choice[v]] = v;
  }
  uint32_t *tmp = (uint32_t *)key;
  uint32_t k = 0;
  for (uint32_t t = 0; t < T; t++) mark[t] = 0;
  for (uint32_t t = 0; t < T; t++) {
    if (mark[t]) continue;
    mark[t] = 1;
    uint32_t pt = pe[t];
    if (pt == NONE) {
      tmp[3u * k] = out[3u * t];
      tmp[3u * k + 1u] = out[3u * t + 1u];
      tmp[3u * k + 2u] = out[3u * t + 2u];
      if (out_pair) out_pair[k] = 0;
      k++;
      continue;
    }
    mark[pt] = 1;
    uint32_t pair2[2] = {t, pt};
    for (uint32_t z = 0; z < 2u; z++) {
      uint32_t a = pair2[z], b = pair2[1u - z], s = 0;
      while (s < 2u && (nb[3u * a + s] == NONE || nb[3u * a + s] / 3u != b)) s++;
      tmp[3u * k] = out[3u * a + (s + 2u) % 3u];
      tmp[3u * k + 1u] = out[3u * a + s];
      tmp[3u * k + 2u] = out[3u * a + (s + 1u) % 3u];
      if (out_pair) out_pair[k] = z == 0 ? 1u : 0u;
      k++;
    }
  }
  for (uint32_t i = 0; i < 3u * T; i++) out[i] = tmp[i];
}

/* For SHAPE / QUAD on a strictly convex ring whose triangulation is the
 * fan from corner 0 (the convex fast path), rewrite it as a balanced one:
 * clip every other ear of the remaining corners, level by level (corners
 * at multiples of s, plus n - 1, for s = 1, 2, 4, ...). Lawson flipping
 * from the fan needs about n^2 / 4 flips on round faces; from here it needs
 * far fewer. Any triangulation of a strictly convex ring is valid. */
static void TOBJ_TESS_T(tobj_tess_balance)(tobj_tess_work *w, uint32_t n,
                                            uint32_t *out, uint32_t quality) {
  if ((quality != TOBJ_TESS_QUALITY_SHAPE && quality != TOBJ_TESS_QUALITY_QUAD) ||
      n < 6u)
    return;
  for (uint32_t t = 0; t + 2u < n; t++)
    if (out[3u * t] != 0u || out[3u * t + 1u] != t + 1u || out[3u * t + 2u] != t + 2u)
      return;
  int ws = tobj_tess_winding(w, n);
  for (uint32_t i = 0; i < n; i++)
    if (ws * tobj_orient_sign(tobj_tess_pt(w, (i + n - 1u) % n), tobj_tess_pt(w, i),
                              tobj_tess_pt(w, (i + 1u) % n)) <= 0)
      return;
  uint32_t k = 0;
  for (uint32_t s = 1u; s < n; s *= 2u) {
    uint32_t m = (n - 2u) / s + 2u; /* multiples of s below n - 1, then n - 1 */
    if (m < 3u) break;
    for (uint32_t j = 0; j + 2u < m; j += 2u) {
      uint32_t c = j + 2u == m - 1u ? n - 1u : (j + 2u) * s;
      tobj_tess_emit(out, &k, j * s, (j + 1u) * s, c);
    }
    if (s > n / 2u) break;
  }
}

/* Diagonal flips on the n-2 triangles in `out` (each strictly convex with
 * the ring's winding) toward the quality objective. Boundary edges never
 * change and a flip is taken only if both new triangles are strictly
 * convex (exact), so the result stays a valid triangulation of the ring.
 * buf holds tobj_tess_flip_bytes(n). */
static void TOBJ_TESS_T(tobj_tess_improve)(const TOBJ_TESS_REAL *pts,
                                           tobj_tess_work *w, uint32_t n,
                                           uint32_t *out, uint32_t quality,
                                           unsigned char *buf, uint8_t *out_pair) {
  const uint32_t NONE = 0xffffffffu;
  uint32_t h = 3u * (n - 2u);
  size_t q4 = tobj_tess_align((size_t)h * sizeof(uint32_t), 16);
  uint32_t *nb = (uint32_t *)buf;
  uint32_t *stk = (uint32_t *)(buf + q4);
  uint32_t *idx = (uint32_t *)(buf + 2u * q4);
  uint8_t *mark = buf + 3u * q4;
  uint64_t *key = (uint64_t *)(buf + 3u * q4 + tobj_tess_align(h, 16));
  int ws = tobj_tess_winding(w, n);
  int exact = quality == TOBJ_TESS_QUALITY_AREA
                  ? 0
                  : TOBJ_TESS_T(tobj_tess_axis_plane)(pts, w, n);

  /* half-edge e = 3t+s runs out[e] -> out[3t+(s+1)%3]; pair twins by
   * sorting undirected keys (heap sort: no recursion, O(h log h)) */
  for (uint32_t e = 0; e < h; e++) {
    uint32_t a = out[e], b = out[e - e % 3u + (e % 3u + 1u) % 3u];
    key[e] = a < b ? ((uint64_t)a << 32) | b : ((uint64_t)b << 32) | a;
    idx[e] = e;
    nb[e] = NONE;
    mark[e] = 0;
  }
  tobj_tess_key_sort(idx, key, h);
  for (uint32_t i = 0; i < h;) {
    uint32_t j = i + 1u;
    while (j < h && key[idx[j]] == key[idx[i]]) j++;
    if (j == i + 2u) {
      nb[idx[i]] = idx[i + 1u];
      nb[idx[i + 1u]] = idx[i];
    }
    i = j;
  }

  uint32_t sp = 0;
  for (uint32_t e = 0; e < h; e++)
    if (nb[e] != NONE && e < nb[e]) {
      stk[sp] = e;
      sp++;
      mark[e] = 1;
    }
  uint64_t cap = quality == TOBJ_TESS_QUALITY_AREA ? (uint64_t)n * n
                                                   : 3u * (uint64_t)n * n;
  uint64_t flips = 0;
  while (sp > 0 && flips < cap) {
    sp--;
    uint32_t e = stk[sp];
    mark[e] = 0;
    uint32_t g = nb[e];
    if (g == NONE) continue;
    uint32_t t = e / 3u, s = e % 3u, u = g / 3u, r = g % 3u;
    uint32_t A = out[3u * t + s], B = out[3u * t + (s + 1u) % 3u];
    uint32_t x = out[3u * t + (s + 2u) % 3u], y = out[3u * u + (r + 2u) % 3u];
    if (ws * tobj_orient_sign(tobj_tess_pt(w, A), tobj_tess_pt(w, y),
                              tobj_tess_pt(w, x)) <= 0 ||
        ws * tobj_orient_sign(tobj_tess_pt(w, y), tobj_tess_pt(w, B),
                              tobj_tess_pt(w, x)) <= 0)
      continue;
    int flip;
    if (quality == TOBJ_TESS_QUALITY_AREA) {
      double o = TOBJ_TESS_T(tobj_tess_area_sq)(pts, A, B, x) +
                 TOBJ_TESS_T(tobj_tess_area_sq)(pts, B, A, y);
      double nw = TOBJ_TESS_T(tobj_tess_area_sq)(pts, A, y, x) +
                  TOBJ_TESS_T(tobj_tess_area_sq)(pts, y, B, x);
      flip = nw < o * (1.0 - 1e-12);
    } else if (exact) {
      flip = ws * tobj_incircle_sign(tobj_tess_pt(w, A), tobj_tess_pt(w, B),
                                     tobj_tess_pt(w, x), tobj_tess_pt(w, y)) > 0;
    } else {
      flip = TOBJ_TESS_T(tobj_tess_angle_flip)(pts, A, B, x, y);
    }
    if (!flip) continue;
    flips++;
    uint32_t t1 = nb[3u * t + (s + 2u) % 3u], t2 = nb[3u * t + (s + 1u) % 3u];
    uint32_t t3 = nb[3u * u + (r + 1u) % 3u], t4 = nb[3u * u + (r + 2u) % 3u];
    /* t = (A, y, x), u = (y, B, x) */
    out[3u * t] = A;
    out[3u * t + 1u] = y;
    out[3u * t + 2u] = x;
    out[3u * u] = y;
    out[3u * u + 1u] = B;
    out[3u * u + 2u] = x;
    uint32_t ne[6] = {t3, 3u * u + 2u, t1, t4, t2, 3u * t + 1u};
    for (uint32_t k = 0; k < 6; k++) {
      uint32_t he = (k < 3 ? 3u * t : 3u * u) + k % 3u;
      nb[he] = ne[k];
      if (ne[k] != NONE) nb[ne[k]] = he;
    }
    uint32_t outer[4] = {3u * t, 3u * t + 2u, 3u * u, 3u * u + 1u};
    for (uint32_t k = 0; k < 4; k++) {
      uint32_t he = outer[k];
      if (nb[he] == NONE) continue;
      uint32_t c = he < nb[he] ? he : nb[he];
      if (!mark[c] && sp < h) {
        mark[c] = 1;
        stk[sp] = c;
        sp++;
      }
    }
  }
  if (quality == TOBJ_TESS_QUALITY_QUAD)
    TOBJ_TESS_T(tobj_tess_pair)(pts, w, n, out, ws, nb, stk, idx, mark, key,
                                out_pair);
}

/* Optimal triangulation of a simple ring (5 <= n <= TOBJ_TESS_DP_MAX) by
 * interval DP over valid chords, minimising the summed 3D shape penalty
 * (additive, so the DP is exact). Every triangle is strictly convex in 2D.
 * Returns 1 and writes n-2 triangles, or 0 when the ring admits no such
 * triangulation (non-simple / degenerate input), leaving `out` to the ear
 * clipper. */
static int TOBJ_TESS_T(tobj_tess_try_dp)(const TOBJ_TESS_REAL *pts,
                                          tobj_tess_work *w, uint32_t n,
                                          uint32_t *out, uint32_t flags,
                                          uint32_t quality) {
  if (flags & (TOBJ_TESS_FLAG_FORCE_FAN | TOBJ_TESS_FLAG_ASSUME_CONVEX |
               TOBJ_TESS_FLAG_NO_DP))
    return 0;
  if (n < 5u || n > TOBJ_TESS_DP_MAX || w->dpq == NULL) return 0;
  int ws = tobj_tess_winding(w, n);
  if (quality == TOBJ_TESS_QUALITY_SHAPE || quality == TOBJ_TESS_QUALITY_QUAD ||
      (n > TOBJ_TESS_DP_CONVEX_MAX && quality != TOBJ_TESS_QUALITY_AREA)) {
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
          double c = cl + cr;
          if (quality == TOBJ_TESS_QUALITY_AREA)
            c += TOBJ_TESS_T(tobj_tess_area_sq)(pts, i, m, j);
          else
            c += TOBJ_TESS_T(tobj_tess_penalty)(pts, i, m, j);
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

  TOBJ_TESS_T(tobj_tess_project)(desc->points, n, desc->normal, desc->flags, w);

  uint32_t quality = desc->quality;
  if (desc->scratch_size < tobj_tess_scratch_size_quality(n))
    quality = TOBJ_TESS_QUALITY_DEFAULT;

  tobj_tess_status status;
  uint32_t k = 0;

  if (n == 3) {
    tobj_tess_emit(out, &k, 0, 1, 2);
    /* Calls in declaration initialisers would be lowered to read-only
     * expression calls by the MiniC translator; split them. */
    int o;
    o = tobj_orient_sign(&w->p2d[0], &w->p2d[2], &w->p2d[4]);
    status = o == 0 ? TOBJ_TESS_DEGENERATE_BESTEFFORT : TOBJ_TESS_OK;
  } else if (n == 4) {
    /* Exact signs: diagonal 0-2 is internal iff (0,1,2) and (0,2,3) turn
     * the same way and neither is degenerate; likewise 1-3. */
    const double *p0 = &w->p2d[0], *p1 = &w->p2d[2], *p2 = &w->p2d[4],
                 *p3 = &w->p2d[6];
    int o012;
    int o023;
    int o123;
    int o130;
    o012 = tobj_orient_sign(p0, p1, p2);
    o023 = tobj_orient_sign(p0, p2, p3);
    o123 = tobj_orient_sign(p1, p2, p3);
    o130 = tobj_orient_sign(p1, p3, p0);
    int d02 = o012 != 0 && o012 == o023;
    int d13 = o123 != 0 && o123 == o130;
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
                                           desc->flags, quality)) {
    status = TOBJ_TESS_OK;
  } else {
    status = tobj_tess_run2d(w, n, out, desc->flags);
    if (status == TOBJ_TESS_OK &&
        !(desc->flags & (TOBJ_TESS_FLAG_FORCE_FAN | TOBJ_TESS_FLAG_ASSUME_CONVEX)))
      TOBJ_TESS_T(tobj_tess_balance)(w, n, out, quality);
  }
  if (desc->out_pair)
    for (uint32_t t = 0; t < tri; t++) desc->out_pair[t] = 0;
  if ((quality == TOBJ_TESS_QUALITY_SHAPE ||
       quality == TOBJ_TESS_QUALITY_AREA ||
       quality == TOBJ_TESS_QUALITY_QUAD) && n >= 4u &&
      status == TOBJ_TESS_OK &&
      !(desc->flags & (TOBJ_TESS_FLAG_FORCE_FAN | TOBJ_TESS_FLAG_ASSUME_CONVEX)) &&
      desc->scratch_size >= tobj_tess_scratch_size_quality(n))
    TOBJ_TESS_T(tobj_tess_improve)(desc->points, w, n, out, quality,
                                   sb + tobj_tess_scratch_size_dp(n),
                                   desc->out_pair);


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
    scratch_have = (desc->quality == TOBJ_TESS_QUALITY_SHAPE ||
                    desc->quality == TOBJ_TESS_QUALITY_AREA ||
                    desc->quality == TOBJ_TESS_QUALITY_QUAD)
                       ? tobj_tess_scratch_size_quality(n)
                       : tobj_tess_scratch_size_dp(n);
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

  uint32_t quality = desc->quality;
  if (scratch_have < tobj_tess_scratch_size_quality(n))
    quality = TOBJ_TESS_QUALITY_DEFAULT;

  tobj_tess_work w;
  tobj_tess_work_bind(&w, scratch, scratch_have, n);

  TOBJ_TESS_T(tobj_tess_project)(desc->points, n, desc->normal, desc->flags,
                                 &w);

  tobj_tess_status status;
  uint32_t k = 0;

  if (n == 3) {
    tobj_tess_emit(out, &k, 0, 1, 2);
    int o;
    o = tobj_orient_sign(&w.p2d[0], &w.p2d[2], &w.p2d[4]);
    status = o == 0 ? TOBJ_TESS_DEGENERATE_BESTEFFORT : TOBJ_TESS_OK;
  } else if (n == 4) {
    /* Exact signs: diagonal 0-2 is internal iff (0,1,2) and (0,2,3) turn
     * the same way and neither is degenerate; likewise 1-3. */
    const double *p0 = &w.p2d[0], *p1 = &w.p2d[2], *p2 = &w.p2d[4],
                 *p3 = &w.p2d[6];
    int o012;
    int o023;
    int o123;
    int o130;
    o012 = tobj_orient_sign(p0, p1, p2);
    o023 = tobj_orient_sign(p0, p2, p3);
    o123 = tobj_orient_sign(p1, p2, p3);
    o130 = tobj_orient_sign(p1, p3, p0);
    int d02 = o012 != 0 && o012 == o023;
    int d13 = o123 != 0 && o123 == o130;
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
                                           desc->flags, quality)) {
    status = TOBJ_TESS_OK;
  } else {
    status = tobj_tess_run2d(&w, n, out, desc->flags);
    if (status == TOBJ_TESS_OK &&
        !(desc->flags & (TOBJ_TESS_FLAG_FORCE_FAN | TOBJ_TESS_FLAG_ASSUME_CONVEX)))
      TOBJ_TESS_T(tobj_tess_balance)(&w, n, out, quality);
  }
  if (desc->out_pair)
    for (uint32_t t = 0; t < tri; t++) desc->out_pair[t] = 0;
  if ((quality == TOBJ_TESS_QUALITY_SHAPE ||
       quality == TOBJ_TESS_QUALITY_AREA ||
       quality == TOBJ_TESS_QUALITY_QUAD) && n >= 4u &&
      status == TOBJ_TESS_OK &&
      !(desc->flags & (TOBJ_TESS_FLAG_FORCE_FAN | TOBJ_TESS_FLAG_ASSUME_CONVEX)) &&
      scratch_have >= tobj_tess_scratch_size_quality(n))
    TOBJ_TESS_T(tobj_tess_improve)(desc->points, &w, n, out, quality,
                                   (unsigned char *)scratch +
                                       tobj_tess_scratch_size_dp(n),
                                   desc->out_pair);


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
                                            uint8_t *out_status, size_t f,
                                            uint32_t flags, uint32_t quality,
                                            uint8_t *pair) {
  TOBJ_TESS_T(tobj_tess_desc) desc;
  desc.points = ring;
  desc.n = n;
  /* Never read (flags has no NORMAL_GIVEN); a valid non-null pointer keeps
   * the verified polygon-core precondition uniform. */
  desc.normal = ring;
  desc.flags = flags & ~(uint32_t)TOBJ_TESS_FLAG_NORMAL_GIVEN;
  desc.out_indices = ftri; /* per-face buffer; copied to out[k..] below */
  desc.out_cap = 3u * (n - 2u);
  desc.scratch = scratch;
  desc.scratch_size = scratch_size;
  desc.alloc = NULL;
  desc.quality = quality;
  desc.out_pair = pair;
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
int TOBJ_TESS_T(tobj_tess_faces_quality)(
    const TOBJ_TESS_REAL *points, size_t npts, const int *corner_v,
    size_t cstride, const uint32_t *arity, const uint8_t *posok, size_t nf,
    TOBJ_TESS_REAL *ring, size_t ring_cap, void *scratch, size_t scratch_size,
    uint32_t *ftri, uint32_t *out, size_t out_cap, uint32_t *out_ntri,
    uint8_t *out_status, size_t *out_count, uint32_t flags, uint32_t quality,
    uint8_t *out_pair) {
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
                                          ftri, out_ntri, out_status, f, flags,
                                          quality,
                                          out_pair ? out_pair + k / 3u : NULL);
      if (r != 0) return -1;
    }
    if (out_pair && (n == 3u || !posok[f]))
      for (uint32_t t = 0; t < out_ntri[f]; t = t + 1u) out_pair[k / 3u + t] = 0u;
    k = k + 3u * (size_t)out_ntri[f];
    c = c + n;
  }
  *out_count = k;
  return 0;
}

int TOBJ_TESS_T(tobj_tess_faces_flags)(
    const TOBJ_TESS_REAL *points, size_t npts, const int *corner_v,
    size_t cstride, const uint32_t *arity, const uint8_t *posok, size_t nf,
    TOBJ_TESS_REAL *ring, size_t ring_cap, void *scratch, size_t scratch_size,
    uint32_t *ftri, uint32_t *out, size_t out_cap, uint32_t *out_ntri,
    uint8_t *out_status, size_t *out_count, uint32_t flags) {
  return TOBJ_TESS_T(tobj_tess_faces_quality)(
      points, npts, corner_v, cstride, arity, posok, nf, ring, ring_cap,
      scratch, scratch_size, ftri, out, out_cap, out_ntri, out_status,
      out_count, flags, 0u, NULL);
}

int TOBJ_TESS_T(tobj_tess_faces)(
    const TOBJ_TESS_REAL *points, size_t npts, const int *corner_v,
    size_t cstride, const uint32_t *arity, const uint8_t *posok, size_t nf,
    TOBJ_TESS_REAL *ring, size_t ring_cap, void *scratch, size_t scratch_size,
    uint32_t *ftri, uint32_t *out, size_t out_cap, uint32_t *out_ntri,
    uint8_t *out_status, size_t *out_count) {
  return TOBJ_TESS_T(tobj_tess_faces_flags)(points, npts, corner_v, cstride, arity,
                                            posok, nf, ring, ring_cap, scratch,
                                            scratch_size, ftri, out, out_cap,
                                            out_ntri, out_status, out_count, 0u);
}
