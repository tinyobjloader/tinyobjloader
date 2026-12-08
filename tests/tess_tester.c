/*
 * tess_tester.c -- unit + property tests for tobj_tess (pure C11).
 * Build via tests/Makefile (`tess_tester`) with ASan+UBSan.
 */
#include "acutest.h"
#include "tobj_tess.h"

#include <math.h>
#include <string.h>

#define MAXN 4096
static uint32_t g_out[3 * MAXN];
static unsigned char g_scratch[1 << 20];

/* Run the double tessellator on an xyz ring; returns the result. */
static tobj_tess_result run_d(const double *pts, uint32_t n) {
  tobj_tess_desc_d d;
  memset(&d, 0, sizeof d);
  d.points = pts;
  d.n = n;
  d.out_indices = g_out;
  d.out_cap = 3 * MAXN;
  d.scratch = g_scratch;
  d.scratch_size = sizeof g_scratch;
  tobj_tess_result r;
  tobj_tess_polygon_d(&d, &r);
  return r;
}

/* Shared invariant checks: count == n-2, all indices in [0,n), no repeats in a
 * triangle, status not OOM/INVALID for n>=3. */
static void check_invariants(const double *pts, uint32_t n) {
  tobj_tess_result r = run_d(pts, n);
  TEST_CHECK_(r.status != TOBJ_TESS_OOM, "n=%u not OOM", n);
  TEST_CHECK_(r.status != TOBJ_TESS_INVALID, "n=%u not INVALID", n);
  TEST_CHECK_(r.num_triangles == n - 2, "n=%u tris=%u expected %u", n,
              r.num_triangles, n - 2);
  for (uint32_t i = 0; i < r.num_triangles * 3; i++)
    TEST_CHECK_(g_out[i] < n, "idx %u in range (<%u)", g_out[i], n);
  for (uint32_t t = 0; t < r.num_triangles; t++) {
    uint32_t a = g_out[3 * t], b = g_out[3 * t + 1], c = g_out[3 * t + 2];
    TEST_CHECK_(a != b && b != c && a != c, "tri %u has distinct corners", t);
  }
}

static void test_n_too_small(void) {
  double p[] = {0, 0, 0, 1, 1, 1};
  tobj_tess_result r = run_d(p, 2);
  TEST_CHECK(r.status == TOBJ_TESS_INVALID);
  TEST_CHECK(r.num_triangles == 0);
}

static void test_triangle(void) {
  double p[] = {0, 0, 0, 1, 0, 0, 0, 1, 0};
  check_invariants(p, 3);
}

static void test_square(void) {
  double p[] = {0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0};
  check_invariants(p, 4);
}

static void test_concave_L(void) {
  double p[] = {0, 0, 0, 2, 0, 0, 2, 1, 0, 1, 1, 0, 1, 2, 0, 0, 2, 0};
  check_invariants(p, 6);
}

static void test_collinear_spike(void) {
  double p[] = {0, 0, 0, 1, 0, 0, 2, 0, 0, 2, 2, 0, 0, 2, 0};
  check_invariants(p, 5);
}

static void test_bowtie(void) {
  double p[] = {0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 2, 0};
  tobj_tess_result r = run_d(p, 4);
  TEST_CHECK(r.num_triangles == 2);
  TEST_CHECK(r.status == TOBJ_TESS_DEGENERATE_BESTEFFORT);
}

static void test_big_coord_sliver(void) {
  /* regression for the absolute-epsilon bug: tiny sliver at magnitude ~14000 */
  double p[] = {14000, 14000, 0,        14000.001, 14000, 0,
                14000.0005, 14000.0008, 0, 14000,   14000.001, 0};
  check_invariants(p, 4);
}

static void test_coincident(void) {
  double p[] = {5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5};
  check_invariants(p, 5);
}

static void test_nonplanar(void) {
  double p[] = {0, 0, 0,    2, 0, 0.3, 3, 1, -0.2,
                2, 2, 0.1,  0, 2, 0.4, -1, 1, -0.3};
  check_invariants(p, 6);
}

static void test_newell_zero(void) {
  /* fully collinear: degenerate but must not crash, still n-2 tris */
  double p[] = {0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4};
  tobj_tess_result r = run_d(p, 5);
  TEST_CHECK(r.num_triangles == 3);
  for (uint32_t i = 0; i < 9; i++) TEST_CHECK(g_out[i] < 5);
}

static void test_big_convex_fan(void) {
  static double p[3 * 1000];
  for (int i = 0; i < 1000; i++) {
    double a = 2.0 * 3.14159265358979323846 * i / 1000.0;
    p[3 * i] = cos(a);
    p[3 * i + 1] = sin(a);
    p[3 * i + 2] = 0;
  }
  check_invariants(p, 1000);
}

static void test_star_concave(void) {
  static double p[3 * 12];
  for (int i = 0; i < 12; i++) {
    double a = 2.0 * 3.14159265358979323846 * i / 12.0;
    double rr = (i & 1) ? 0.4 : 1.0;
    p[3 * i] = rr * cos(a);
    p[3 * i + 1] = rr * sin(a);
    p[3 * i + 2] = 0;
  }
  check_invariants(p, 12);
}

/* Property: total triangle area ~= polygon area for a simple convex polygon. */
static double tri_area(const double *a, const double *b, const double *c) {
  return 0.5 * fabs((b[0] - a[0]) * (c[1] - a[1]) -
                    (b[1] - a[1]) * (c[0] - a[0]));
}
static void test_area_preservation(void) {
  /* planar (z=0) regular heptagon */
  uint32_t n = 7;
  static double p[3 * 7];
  for (uint32_t i = 0; i < n; i++) {
    double a = 2.0 * 3.14159265358979323846 * i / n;
    p[3 * i] = 3.0 * cos(a);
    p[3 * i + 1] = 3.0 * sin(a);
    p[3 * i + 2] = 0;
  }
  /* shoelace area */
  double poly = 0;
  for (uint32_t i = 0; i < n; i++) {
    uint32_t j = (i + 1) % n;
    poly += p[3 * i] * p[3 * j + 1] - p[3 * j] * p[3 * i + 1];
  }
  poly = fabs(poly) * 0.5;
  tobj_tess_result r = run_d(p, n);
  double sum = 0;
  for (uint32_t t = 0; t < r.num_triangles; t++)
    sum += tri_area(&p[3 * g_out[3 * t]], &p[3 * g_out[3 * t + 1]],
                    &p[3 * g_out[3 * t + 2]]);
  TEST_CHECK_(fabs(sum - poly) < 1e-6 * poly, "tri area %.6f vs poly %.6f", sum,
              poly);
}


/* ---------------------------------------------------------------------- */
/* Exact geometric validity (integer-valued planar inputs, z = 0)          */
/* ---------------------------------------------------------------------- */

static int64_t ix(const double *p, uint32_t i) { return (int64_t)p[3 * i]; }
static int64_t iy(const double *p, uint32_t i) { return (int64_t)p[3 * i + 1]; }

static int64_t orient_i(const double *p, uint32_t a, uint32_t b, uint32_t c) {
  return (ix(p, b) - ix(p, a)) * (iy(p, c) - iy(p, a)) -
         (iy(p, b) - iy(p, a)) * (ix(p, c) - ix(p, a));
}
static int sgn64(int64_t v) { return (v > 0) - (v < 0); }

/* Segments (a,b) and (c,d) cross at a point interior to both. */
static int proper_cross(const double *p, uint32_t a, uint32_t b, uint32_t c,
                        uint32_t d) {
  if (a == c || a == d || b == c || b == d) return 0;
  int o1 = sgn64(orient_i(p, a, b, c)), o2 = sgn64(orient_i(p, a, b, d));
  int o3 = sgn64(orient_i(p, c, d, a)), o4 = sgn64(orient_i(p, c, d, b));
  return o1 * o2 < 0 && o3 * o4 < 0;
}

/* For a simple polygon: every triangle has the polygon's orientation and
 * nonzero area, the doubled areas sum exactly to the polygon's, and no
 * triangle edge properly crosses a polygon edge or another triangle edge.
 * Together these imply the triangles tile the polygon. */
static void check_valid_simple(const double *pts, uint32_t n) {
  tobj_tess_result r = run_d(pts, n);
  TEST_CHECK_(r.status == TOBJ_TESS_OK, "n=%u status OK (got %d)", n,
              (int)r.status);
  TEST_CHECK_(r.num_triangles == n - 2, "n=%u tri count", n);
  if (r.num_triangles != n - 2) return;
  int64_t poly = 0;
  for (uint32_t i = 0; i < n; i++) {
    uint32_t j = (i + 1) % n;
    poly += ix(pts, i) * iy(pts, j) - ix(pts, j) * iy(pts, i);
  }
  int ps = sgn64(poly);
  int64_t sum = 0;
  int bad_orient = 0, crossings = 0;
  uint32_t T = r.num_triangles;
  for (uint32_t t = 0; t < T; t++) {
    int64_t o = orient_i(pts, g_out[3 * t], g_out[3 * t + 1], g_out[3 * t + 2]);
    if (sgn64(o) != ps) bad_orient++;
    sum += o;
  }
  for (uint32_t t = 0; t < T && !crossings; t++)
    for (uint32_t e = 0; e < 3 && !crossings; e++) {
      uint32_t a = g_out[3 * t + e], b = g_out[3 * t + (e + 1) % 3];
      for (uint32_t i = 0; i < n && !crossings; i++)
        crossings += proper_cross(pts, a, b, i, (i + 1) % n);
      for (uint32_t u = t + 1; u < T && !crossings; u++)
        for (uint32_t f = 0; f < 3 && !crossings; f++)
          crossings += proper_cross(pts, a, b, g_out[3 * u + f],
                                    g_out[3 * u + (f + 1) % 3]);
    }
  TEST_CHECK_(bad_orient == 0, "n=%u: %d triangles flipped or zero-area", n,
              bad_orient);
  TEST_CHECK_(sum == poly, "n=%u: 2*area sum %lld vs polygon %lld", n,
              (long long)sum, (long long)poly);
  TEST_CHECK_(crossings == 0, "n=%u: triangle edges cross", n);
}

static uint64_t g_rng = 0x9E3779B97F4A7C15ull;
static uint32_t rnd(uint32_t m) {
  g_rng = g_rng * 6364136223846793005ull + 1442695040888963407ull;
  return (uint32_t)(g_rng >> 33) % m;
}

/* Random star-shaped polygons on an integer grid (simple by construction:
 * strictly increasing angles around the origin, positive radii). */
static void test_valid_random_star(void) {
  static double p[3 * 64];
  for (int iter = 0; iter < 400; iter++) {
    uint32_t n = 5 + rnd(60);
    uint32_t m = 0;
    for (uint32_t i = 0; i < n; i++) {
      double a = 2.0 * 3.14159265358979323846 * (i + 0.5) / n;
      double rr = 50.0 + (double)rnd(1000);
      double x = floor(rr * cos(a) + 0.5), y = floor(rr * sin(a) + 0.5);
      if (m > 0 && x == p[3 * (m - 1)] && y == p[3 * (m - 1) + 1]) continue;
      p[3 * m] = x;
      p[3 * m + 1] = y;
      p[3 * m + 2] = 0;
      m++;
    }
    /* reject inputs where rounding produced a collinear or reflex-at-origin
       anomaly that is no longer strictly star-shaped */
    int ok = m >= 5;
    for (uint32_t i = 0; i < m && ok; i++) {
      uint32_t j = (i + 1) % m;
      int64_t c = (int64_t)p[3 * i] * (int64_t)p[3 * j + 1] -
                  (int64_t)p[3 * j] * (int64_t)p[3 * i + 1];
      if (c <= 0) ok = 0;
    }
    if (!ok) continue;
    check_valid_simple(p, m);
    for (uint32_t i = 0; i < m / 2; i++) { /* reversed winding */
      for (int c = 0; c < 3; c++) {
        double t = p[3 * i + c];
        p[3 * i + c] = p[3 * (m - 1 - i) + c];
        p[3 * (m - 1 - i) + c] = t;
      }
    }
    check_valid_simple(p, m);
  }
}

/* Comb: k teeth along the x axis; many reflex vertices, long thin ears. */
static void test_valid_comb(void) {
  static double p[3 * 512];
  for (uint32_t k = 2; k <= 100; k += 7) {
    uint32_t m = 0;
#define PUT(X, Y) (p[3 * m] = (X), p[3 * m + 1] = (Y), p[3 * m + 2] = 0, m++)
    PUT(0, 0);
    PUT(4.0 * k, 0);
    for (uint32_t t = k; t-- > 0;) {
      PUT(4.0 * t + 3, 100);
      PUT(4.0 * t + 2, 100);
      PUT(4.0 * t + 2, 10);
      if (t > 0) PUT(4.0 * t + 0, 10);
    }
    PUT(0, 10);
#undef PUT
    /* the last tooth's base coincides with the left wall; drop duplicates */
    check_valid_simple(p, m);
  }
}

/* Square spiral: deep nesting where naive ear search degrades. */
static void test_valid_spiral(void) {
  static double p[3 * 512];
  for (uint32_t turns = 1; turns <= 30; turns += 3) {
    uint32_t m = 0;
    int64_t x = 0, y = 0, len = 4;
    int dx[4] = {1, 0, -1, 0}, dy[4] = {0, 1, 0, -1};
    int64_t xs[256], ys[256];
    uint32_t c = 0;
    for (uint32_t s = 0; s < 4 * turns; s++) {
      xs[c] = x;
      ys[c] = y;
      c++;
      x += dx[s & 3] * len;
      y += dy[s & 3] * len;
      len += 4;
    }
    xs[c] = x;
    ys[c] = y;
    c++;
    /* outer side of the band: the same path offset by 2 */
    for (uint32_t i = 0; i < c; i++) {
      p[3 * m] = (double)xs[i];
      p[3 * m + 1] = (double)ys[i];
      p[3 * m + 2] = 0;
      m++;
    }
    for (uint32_t i = c; i-- > 0;) {
      uint32_t s = i == 0 ? 0 : i - 1; /* incoming direction */
      uint32_t s2 = i == c - 1 ? i - 1 : i; /* outgoing direction */
      /* offset each corner to the right of the travel direction */
      int64_t ox = dy[s & 3] + dy[s2 & 3], oy = -dx[s & 3] - dx[s2 & 3];
      if (ox == 0 && oy == 0) { ox = dy[s & 3] * 2; oy = -dx[s & 3] * 2; }
      p[3 * m] = (double)(xs[i] + ox);
      p[3 * m + 1] = (double)(ys[i] + oy);
      p[3 * m + 2] = 0;
      m++;
    }
    check_valid_simple(p, m);
  }
}

/* Convex outline with collinear midpoints: a fan from corner 0 would emit
 * zero-area triangles. */
static void test_valid_collinear_sides(void) {
  double p[] = {0, 0, 0, 1, 0, 0, 2, 0, 0, 2, 1, 0, 2, 2, 0,
                1, 2, 0, 0, 2, 0, 0, 1, 0};
  check_valid_simple(p, 8);
  double q[] = {0, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 2, 1, 0,
                2, 2, 0, 1, 2, 0, 0, 2, 0};
  check_valid_simple(q, 8);
}

/* Pentagram: every turn agrees but the ring self-intersects. */
static void test_pentagram_degenerate(void) {
  double p[] = {0, 10, 0, 6, -8, 0, -10, 3, 0, 10, 3, 0, -6, -8, 0};
  tobj_tess_result r = run_d(p, 5);
  TEST_CHECK(r.num_triangles == 3);
  TEST_CHECK(r.status == TOBJ_TESS_DEGENERATE_BESTEFFORT);
}

/* A reflex vertex one ulp off the diagonal: only exact predicates decide
 * whether the candidate ear is blocked. */
static void test_exact_near_diagonal(void) {
  double big = 9007199254740992.0; /* 2^53 */
  double p[] = {0, 0, 0, big, 0, 0, big, big, 0, big / 2 + 1, big / 2, 0,
                0, big, 0};
  tobj_tess_result r = run_d(p, 5);
  TEST_CHECK(r.status == TOBJ_TESS_OK);
  TEST_CHECK(r.num_triangles == 3);
  for (uint32_t t = 0; t < 3; t++) {
    uint32_t a = g_out[3 * t], b = g_out[3 * t + 1], c = g_out[3 * t + 2];
    long double o = ((long double)p[3 * b] - p[3 * a]) *
                        ((long double)p[3 * c + 1] - p[3 * a + 1]) -
                    ((long double)p[3 * b + 1] - p[3 * a + 1]) *
                        ((long double)p[3 * c] - p[3 * a]);
    TEST_CHECK_(o > 0, "tri %u ccw", t);
  }
}

/* ---------------------------------------------------------------------- */
/* DP (optimal small-face triangulation)                                   */
/* ---------------------------------------------------------------------- */

static double quality3(const double *p, uint32_t a, uint32_t b, uint32_t c) {
  double ux = p[3 * b] - p[3 * a], uy = p[3 * b + 1] - p[3 * a + 1],
         uz = p[3 * b + 2] - p[3 * a + 2];
  double vx = p[3 * c] - p[3 * a], vy = p[3 * c + 1] - p[3 * a + 1],
         vz = p[3 * c + 2] - p[3 * a + 2];
  double wx = vx - ux, wy = vy - uy, wz = vz - uz;
  double cx = uy * vz - uz * vy, cy = uz * vx - ux * vz, cz = ux * vy - uy * vx;
  double s = ux * ux + uy * uy + uz * uz + vx * vx + vy * vy + vz * vz +
             wx * wx + wy * wy + wz * wz;
  return (s * s) / (cx * cx + cy * cy + cz * cz);
}

static double total_penalty(const double *p, const uint32_t *t, uint32_t T) {
  double m = 0;
  for (uint32_t i = 0; i < T; i++) m += quality3(p, t[3 * i], t[3 * i + 1], t[3 * i + 2]);
  return m;
}

/* Brute force over every triangulation of the index polygon i..j; a
 * triangle (i,m,j) is admissible when it has the polygon's orientation, no
 * other vertex lies in it (closed), and its edges cross no polygon edge.
 * Returns the least achievable total penalty, or -1. */
static const double *g_bp;
static uint32_t g_bn;
static int g_bs;
static int tri_admissible(uint32_t i, uint32_t m, uint32_t j) {
  const double *p = g_bp;
  if (sgn64(orient_i(p, i, m, j)) != g_bs) return 0;
  for (uint32_t r = 0; r < g_bn; r++) {
    if (r == i || r == m || r == j) continue;
    if (g_bs * sgn64(orient_i(p, i, m, r)) >= 0 &&
        g_bs * sgn64(orient_i(p, m, j, r)) >= 0 &&
        g_bs * sgn64(orient_i(p, j, i, r)) >= 0)
      return 0;
  }
  uint32_t e[3][2] = {{i, m}, {m, j}, {j, i}};
  for (int k = 0; k < 3; k++)
    for (uint32_t r = 0; r < g_bn; r++)
      if (proper_cross(p, e[k][0], e[k][1], r, (r + 1) % g_bn)) return 0;
  return 1;
}
static double brute(uint32_t i, uint32_t j) {
  if (j < i + 2) return 0;
  double best = -1;
  for (uint32_t m = i + 1; m < j; m++) {
    if (!tri_admissible(i, m, j)) continue;
    double l = brute(i, m), r = brute(m, j);
    if (l < 0 || r < 0) continue;
    double q = l + r + quality3(g_bp, i, m, j);
    if (best < 0 || q < best) best = q;
  }
  return best;
}

static void test_dp_optimal_vs_brute(void) {
  static double p[3 * 16];
  int compared = 0;
  for (int iter = 0; iter < 300; iter++) {
    uint32_t n = 5 + rnd(5), m = 0;
    for (uint32_t i = 0; i < n; i++) {
      double a = 2.0 * 3.14159265358979323846 * (i + 0.5) / n;
      double rr = 20.0 + (double)rnd(200);
      p[3 * m] = floor(rr * cos(a) + 0.5);
      p[3 * m + 1] = floor(rr * sin(a) + 0.5);
      p[3 * m + 2] = 0;
      m++;
    }
    int ok = 1;
    for (uint32_t i = 0; i < m && ok; i++) {
      uint32_t j = (i + 1) % m;
      if ((int64_t)p[3 * i] * (int64_t)p[3 * j + 1] -
              (int64_t)p[3 * j] * (int64_t)p[3 * i + 1] <=
          0)
        ok = 0;
    }
    if (!ok) continue;
    check_valid_simple(p, m);
    tobj_tess_result r = run_d(p, m);
    g_bp = p;
    g_bn = m;
    g_bs = 1;
    double want = brute(0, m - 1);
    double got = total_penalty(p, g_out, r.num_triangles);
    TEST_CHECK_(want > 0 && fabs(got - want) <= 1e-12 * want,
                "n=%u dp penalty %.17g vs brute %.17g", m, got, want);
    compared++;
  }
  TEST_CHECK(compared > 100);
}

static tobj_tess_result run_d_opts(const double *pts, uint32_t n, uint32_t flags,
                                   size_t scratch) {
  tobj_tess_desc_d d;
  memset(&d, 0, sizeof d);
  d.points = pts;
  d.n = n;
  d.flags = flags;
  d.out_indices = g_out;
  d.out_cap = 3 * MAXN;
  d.scratch = g_scratch;
  d.scratch_size = scratch;
  tobj_tess_result r;
  tobj_tess_polygon_d(&d, &r);
  return r;
}

/* 8 points on a 100x15 ellipse: the fan from the tip is all slivers; a
 * regular polygon would not do, since there every triangulation is equally
 * good (all corners are cocircular). A 12-point ellipse is above
 * TOBJ_TESS_DP_CONVEX_MAX and must take the fan instead. */
static void test_dp_beats_fan(void) {
  static double p[3 * 12];
  for (int i = 0; i < 8; i++) {
    double a = 2.0 * 3.14159265358979323846 * i / 8.0;
    p[3 * i] = 100 * cos(a);
    p[3 * i + 1] = 15 * sin(a);
    p[3 * i + 2] = 0;
  }
  tobj_tess_result r = run_d(p, 8);
  TEST_CHECK(r.status == TOBJ_TESS_OK && r.num_triangles == 6);
  double dp = total_penalty(p, g_out, 6);
  r = run_d_opts(p, 8, TOBJ_TESS_FLAG_FORCE_FAN, sizeof g_scratch);
  double fan = total_penalty(p, g_out, 6);
  TEST_CHECK_(dp < 0.75 * fan, "dp %.4g vs fan %.4g", dp, fan);
  for (int i = 0; i < 12; i++) {
    double a = 2.0 * 3.14159265358979323846 * i / 12.0;
    p[3 * i] = 100 * cos(a);
    p[3 * i + 1] = 15 * sin(a);
    p[3 * i + 2] = 0;
  }
  r = run_d(p, 12);
  TEST_CHECK(r.status == TOBJ_TESS_OK && r.num_triangles == 10);
  for (uint32_t t = 0; t < 10; t++)
    TEST_CHECK_(g_out[3 * t] == 0 && g_out[3 * t + 1] == t + 1 &&
                    g_out[3 * t + 2] == t + 2,
                "convex 12-gon fans, tri %u", t);
}

/* NO_DP and DP-less scratch both fall back to exact ear clipping. */
static void test_dp_fallbacks(void) {
  double p[] = {0, 0, 0, 40, 0, 0, 40, 30, 0, 20, 10, 0, 0, 30, 0, 5, 15, 0};
  for (int mode = 0; mode < 3; mode++) {
    uint32_t flags = mode == 1 ? TOBJ_TESS_FLAG_NO_DP : 0;
    size_t sz = mode == 2 ? tobj_tess_scratch_size(6) : sizeof g_scratch;
    tobj_tess_result r = run_d_opts(p, 6, flags, sz);
    TEST_CHECK_(r.status == TOBJ_TESS_OK && r.num_triangles == 4, "mode %d", mode);
  }
  TEST_CHECK(tobj_tess_scratch_size_dp(6) > tobj_tess_scratch_size(6));
  TEST_CHECK(tobj_tess_scratch_size_dp(40) - tobj_tess_scratch_size(40) ==
             tobj_tess_scratch_size_dp(16) - tobj_tess_scratch_size(16));
  for (uint32_t n = 3; n < 300; n++)
    TEST_CHECK_(tobj_tess_scratch_size_dp(n + 1) >= tobj_tess_scratch_size_dp(n),
                "monotone at %u", n);
}

/* Warped (non-planar) hexagon: DP judges shape in 3D and stays valid. */
static void test_dp_nonplanar(void) {
  double p[] = {0, 0, 0,  4, 0, 1,  6, 3, 0,  4, 6, 1,  0, 6, 0,  -2, 3, 1};
  tobj_tess_result r = run_d(p, 6);
  TEST_CHECK(r.num_triangles == 4);
  double dp = total_penalty(p, g_out, 4);
  r = run_d_opts(p, 6, TOBJ_TESS_FLAG_NO_DP, sizeof g_scratch);
  TEST_CHECK_(dp <= total_penalty(p, g_out, 4), "dp no worse than ear clip");
}

/* Property: deterministic across two independent scratch buffers. */
static void test_determinism(void) {
  double p[] = {0, 0, 0, 2, 0, 0, 2, 1, 0, 1, 1, 0, 1, 2, 0, 0, 2, 0};
  uint32_t n = 6;
  uint32_t out1[3 * 6], out2[3 * 6];
  unsigned char s1[4096], s2[4096];
  tobj_tess_desc_d d;
  memset(&d, 0, sizeof d);
  d.points = p;
  d.n = n;
  tobj_tess_result r1, r2;
  d.out_indices = out1;
  d.out_cap = 18;
  d.scratch = s1;
  d.scratch_size = sizeof s1;
  tobj_tess_polygon_d(&d, &r1);
  d.out_indices = out2;
  d.scratch = s2;
  d.scratch_size = sizeof s2;
  tobj_tess_polygon_d(&d, &r2);
  TEST_CHECK(r1.num_triangles == r2.num_triangles);
  for (uint32_t i = 0; i < r1.num_triangles * 3; i++)
    TEST_CHECK(out1[i] == out2[i]);
}

/* float variant smoke: must match counts. */
static void test_float_variant(void) {
  float p[] = {0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0.5f, 1.5f, 0};
  tobj_tess_desc_f d;
  memset(&d, 0, sizeof d);
  d.points = p;
  d.n = 5;
  d.out_indices = g_out;
  d.out_cap = 3 * MAXN;
  d.scratch = g_scratch;
  d.scratch_size = sizeof g_scratch;
  tobj_tess_result r;
  tobj_tess_polygon_f(&d, &r);
  TEST_CHECK(r.num_triangles == 3);
}

/* The z-order ear search only prunes candidates, so with and without its
 * index (full vs plain scratch) the output must be bit-identical, on simple
 * and on self-intersecting rings alike. */
static uint32_t g_out2[3 * MAXN];
static void z_same(const double *p, uint32_t n) {
  tobj_tess_result a = run_d_opts(p, n, TOBJ_TESS_FLAG_NO_DP,
                                  tobj_tess_scratch_size(n));
  memcpy(g_out2, g_out, sizeof(uint32_t) * 3u * a.num_triangles);
  tobj_tess_result b = run_d_opts(p, n, TOBJ_TESS_FLAG_NO_DP, sizeof g_scratch);
  TEST_CHECK_(a.status == b.status && a.num_triangles == b.num_triangles,
              "n=%u status %d/%d", n, a.status, b.status);
  TEST_CHECK_(memcmp(g_out2, g_out, sizeof(uint32_t) * 3u * a.num_triangles) == 0,
              "n=%u identical triangles", n);
}

static void test_zorder_identical(void) {
  static double p[3 * 2048];
  for (int iter = 0; iter < 60; iter++) {
    uint32_t n = 64 + rnd(1500);
    for (uint32_t i = 0; i < n; i++) {
      double a = 2.0 * 3.14159265358979323846 * (i + 0.5) / n;
      double rr = 100.0 + (double)rnd(5000);
      p[3 * i] = floor(rr * cos(a) + 0.5);
      p[3 * i + 1] = floor(rr * sin(a) + 0.5);
      p[3 * i + 2] = 0;
    }
    z_same(p, n);
    for (uint32_t i = 0; i < n; i++) { /* arbitrary, mostly non-simple */
      p[3 * i] = (double)rnd(200);
      p[3 * i + 1] = (double)rnd(200);
    }
    z_same(p, n);
  }
}

/* A 2000-corner comb must stay valid through the z-order path. */
static void test_zorder_large_comb(void) {
  static double p[3 * 2100];
  uint32_t k = 500, m = 0;
#define PUT(X, Y) (p[3 * m] = (X), p[3 * m + 1] = (Y), p[3 * m + 2] = 0, m++)
  PUT(0, 0);
  PUT(4.0 * k, 0);
  for (uint32_t t = k; t-- > 0;) {
    PUT(4.0 * t + 3, 100);
    PUT(4.0 * t + 2, 100);
    PUT(4.0 * t + 2, 10);
    if (t > 0) PUT(4.0 * t + 0, 10);
  }
  PUT(0, 10);
#undef PUT
  TEST_CHECK(tobj_tess_scratch_size_dp(m) <= sizeof g_scratch);
  check_valid_simple(p, m);
  z_same(p, m);
}

/* Corner 3 sits 1e-8 (in doubled area) off edge 1-2, so the only internal
 * diagonal 1-3 has a thin triangle. The old epsilon test rejected both
 * diagonals and took the shorter one, 0-2, which runs outside (triangle
 * (0,2,3) turns against (0,1,2)); exact signs keep 1-3 and report OK. */
static void test_quad_exact_thin(void) {
  double p[] = {-6, 1, 0, -7, -9, 0, -6, 5, 0,
                -6.221027413591717, 1.9056161996119416, 0};
  tobj_tess_result r = run_d(p, 4);
  TEST_CHECK(r.status == TOBJ_TESS_OK && r.num_triangles == 2);
  int has13 = 0;
  for (uint32_t t = 0; t < 2; t++) {
    int c1 = 0, c3 = 0;
    for (int j = 0; j < 3; j++) {
      c1 |= g_out[3 * t + j] == 1;
      c3 |= g_out[3 * t + j] == 3;
    }
    has13 += c1 && c3;
  }
  TEST_CHECK_(has13 == 2, "both triangles use diagonal 1-3");
}

static void test_quality_dispatch(void) {
  const double p[] = {0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 3, 0, 1, 4, 0, -1, 2, 0};
  const uint32_t fan[] = {0, 1, 2, 0, 2, 3, 0, 3, 4, 0, 4, 5};
  uint32_t baseline[12];
  tobj_tess_desc_d d = {0};
  tobj_tess_result r;
  d.points = p;
  d.n = 6;
  d.out_indices = g_out;
  d.out_cap = 12;
  d.scratch = g_scratch;
  d.scratch_size = tobj_tess_scratch_size_dp(d.n);
  TEST_CHECK(tobj_tess_polygon_d(&d, &r) == TOBJ_TESS_OK);
  memcpy(baseline, g_out, sizeof baseline);
  for (uint32_t q = TOBJ_TESS_QUALITY_SHAPE; q <= TOBJ_TESS_QUALITY_QUAD; ++q) {
    d.quality = q;
    d.flags = 0;
    d.scratch_size = tobj_tess_scratch_size_dp(d.n);
    TEST_CHECK(tobj_tess_polygon_d(&d, &r) == TOBJ_TESS_OK);
    TEST_CHECK(memcmp(baseline, g_out, sizeof baseline) == 0);
    d.flags = TOBJ_TESS_FLAG_ASSUME_CONVEX;
    d.scratch_size = sizeof g_scratch;
    TEST_CHECK(tobj_tess_polygon_d(&d, &r) == TOBJ_TESS_OK);
    TEST_CHECK(memcmp(fan, g_out, sizeof fan) == 0);
  }
}

TEST_LIST = {
    {"quality_dispatch", test_quality_dispatch},
    {"n_too_small", test_n_too_small},
    {"triangle", test_triangle},
    {"square", test_square},
    {"concave_L", test_concave_L},
    {"collinear_spike", test_collinear_spike},
    {"bowtie", test_bowtie},
    {"big_coord_sliver", test_big_coord_sliver},
    {"coincident", test_coincident},
    {"nonplanar", test_nonplanar},
    {"newell_zero", test_newell_zero},
    {"big_convex_fan", test_big_convex_fan},
    {"star_concave", test_star_concave},
    {"area_preservation", test_area_preservation},
    {"determinism", test_determinism},
    {"float_variant", test_float_variant},
    {"valid_random_star", test_valid_random_star},
    {"valid_comb", test_valid_comb},
    {"valid_spiral", test_valid_spiral},
    {"valid_collinear_sides", test_valid_collinear_sides},
    {"pentagram_degenerate", test_pentagram_degenerate},
    {"exact_near_diagonal", test_exact_near_diagonal},
    {"dp_optimal_vs_brute", test_dp_optimal_vs_brute},
    {"dp_beats_fan", test_dp_beats_fan},
    {"dp_fallbacks", test_dp_fallbacks},
    {"dp_nonplanar", test_dp_nonplanar},
    {"zorder_identical", test_zorder_identical},
    {"zorder_large_comb", test_zorder_large_comb},
    {"quad_exact_thin", test_quad_exact_thin},
    {NULL, NULL}};
