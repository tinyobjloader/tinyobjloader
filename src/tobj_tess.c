/*
 * tobj_tess.c -- robust polygon tessellation (see tobj_tess.h).
 *
 * Strategy: project the 3D ring to 2D (Newell normal, bbox fallback), then
 * triangulate the 2D polygon with a convex fan fast-path or robust ear
 * clipping. All 2D work is done in double precision regardless of the input
 * real type. The ear-clip loop is monotone in the number of remaining
 * vertices (an unconditional force-clip backstop), so it always terminates
 * and always emits exactly n-2 triangles for n >= 3.
 *
 * SPDX-License-Identifier: MIT
 */
#include "tobj_tess.h"

/* Byte copy (tiny_obj_c.c provides the same helper when both are compiled
 * as one translation unit). */
#ifndef TOBJ_MEMCPY_DEFINED
#define TOBJ_MEMCPY_DEFINED 1
static void *tobj_memcpy(void *dst, const void *src, size_t n) {
  unsigned char *d = (unsigned char *)dst;
  const unsigned char *s = (const unsigned char *)src;
  for (size_t i = 0; i < n; i++) d[i] = s[i];
  return dst;
}
#endif

/* Largest n handled with on-stack scratch when no buffer/allocator is given. */
#define TOBJ_TESS_STACK_N 64u
#define TOBJ_TESS_STACK_BYTES 2048u

/*
 * Optional fused multiply-add in the 2D predicates.
 *
 * `tobj_tess_signed_area` sums `x_i*y_j - x_j*y_i`.  Computing the product
 * and the subtraction separately rounds twice; a fused multiply-add rounds
 * the whole `a*b + c` expression once.  The orientation predicates are
 * exact (expansion arithmetic) and do not use it.  Both x86-64
 * (FMA3 `vfmadd*sd`) and AArch64 (`fmadd`) implement IEEE-754
 * `fusedMultiplyAdd`, so a single `fma()` call is portable and bit-identical
 * on both.  Off by default: it changes the exact rounding of the predicates,
 * so it is opt-in.  Define `TOBJ_TESS_USE_FMA` (or build with
 * `-ffp-contract=fast`, which is *not* relied upon here) to enable it.
 */
#ifdef TOBJ_TESS_USE_FMA
#if defined(__clang__) || defined(__GNUC__)
#define TOBJ_TESS_FMA(a, b, c) __builtin_fma((a), (b), (c))
#else
#include <math.h>
#define TOBJ_TESS_FMA(a, b, c) fma((a), (b), (c))
#endif
#else
/* Unfused fallback: two roundings, but no dependency on FMA hardware. */
#define TOBJ_TESS_FMA(a, b, c) (((a) * (b)) + (c))
#endif

/* ----------------------------------------------------------------------- */
/* scratch layout                                                          */
/* ----------------------------------------------------------------------- */

typedef struct {
  double *p2d;     /* 2*n */
  uint32_t *nxt;   /* n */
  uint32_t *prv;   /* n */
  uint8_t *reflex; /* (n+7)/8 */
  double *dpq;     /* n*n DP quality, or NULL when DP scratch is absent */
  uint8_t *dpk;    /* n*n DP split corner */
  uint8_t *dpv;    /* n*n chord validity */
  uint32_t *zk;    /* n Morton keys, or NULL when the z index is absent */
  uint32_t *zn;    /* n next in key order */
  uint32_t *zp;    /* n previous in key order */
  uint32_t *eb;    /* n last ear blocker of each corner, or Z_NONE */
  uint32_t *ebp;   /* n its prev at that test */
  uint32_t *ebn;   /* n its next at that test */
  double zx0;
  double zy0;
  double zinv;
} tobj_tess_work;

static size_t tobj_tess_align(size_t x, size_t a) {
  return (x + (a - 1)) & ~(a - 1);
}

size_t tobj_tess_scratch_size(uint32_t n) {
  size_t sn = (size_t)n;
  size_t base = tobj_tess_align(sizeof(tobj_tess_work), 16);
  size_t a = tobj_tess_align(sn * 2u * sizeof(double), 16);
  size_t b = tobj_tess_align(sn * sizeof(uint32_t), 16);
  size_t c = tobj_tess_align(sn * sizeof(uint32_t), 16);
  size_t d = tobj_tess_align((sn + 7u) / 8u, 16);
  return base + a + b + c + d;
}

static size_t tobj_tess_dp_bytes(uint32_t n) {
  if (n < 5u || n > TOBJ_TESS_DP_MAX) return 0;
  size_t nn = (size_t)n * (size_t)n;
  return tobj_tess_align(nn * sizeof(double), 16) + 2u * tobj_tess_align(nn, 16);
}

static size_t tobj_tess_z_bytes(uint32_t n) {
  if (n < TOBJ_TESS_Z_MIN) return 0;
  return 6u * tobj_tess_align((size_t)n * sizeof(uint32_t), 16);
}

/* Monotone in n, so a buffer sized for the largest face of a mesh enables
 * the DP path for every smaller face too. */
size_t tobj_tess_scratch_size_dp(uint32_t n) {
  uint32_t m = n < TOBJ_TESS_DP_MAX ? n : TOBJ_TESS_DP_MAX;
  return tobj_tess_scratch_size(n) + tobj_tess_dp_bytes(m) +
         tobj_tess_z_bytes(n);
}

static size_t tobj_tess_flip_bytes(uint32_t n) {
  size_t h = 3u * (size_t)(n - 2u);
  return 3u * tobj_tess_align(h * sizeof(uint32_t), 16) + tobj_tess_align(h, 16) +
         tobj_tess_align(h * sizeof(uint64_t), 16);
}

size_t tobj_tess_scratch_size_quality(uint32_t n) {
  if (n < 3u) return tobj_tess_scratch_size_dp(n);
  return tobj_tess_scratch_size_dp(n) + tobj_tess_flip_bytes(n);
}

static int tobj_tess_work_bind(tobj_tess_work *w, void *scratch, size_t size,
                               uint32_t n) {
  if (size < tobj_tess_scratch_size(n)) return 0;
  unsigned char *base = (unsigned char *)scratch;
  size_t sn = (size_t)n;
  size_t off = 0;
  w->p2d = (double *)(base + off);
  off += tobj_tess_align(sn * 2u * sizeof(double), 16);
  w->nxt = (uint32_t *)(base + off);
  off += tobj_tess_align(sn * sizeof(uint32_t), 16);
  w->prv = (uint32_t *)(base + off);
  off += tobj_tess_align(sn * sizeof(uint32_t), 16);
  w->reflex = (uint8_t *)(base + off);
  off += tobj_tess_align((sn + 7u) / 8u, 16);
  w->dpq = NULL;
  w->dpk = NULL;
  w->dpv = NULL;
  size_t dpb = tobj_tess_dp_bytes(n);
  if (dpb != 0 && size >= tobj_tess_scratch_size(n) + dpb) {
    size_t nn = sn * sn;
    w->dpq = (double *)(base + off);
    off += tobj_tess_align(nn * sizeof(double), 16);
    w->dpk = base + off;
    off += tobj_tess_align(nn, 16);
    w->dpv = base + off;
    off += tobj_tess_align(nn, 16);
  }
  w->zk = NULL;
  w->zn = NULL;
  w->zp = NULL;
  w->eb = NULL;
  w->ebp = NULL;
  w->ebn = NULL;
  size_t zb = tobj_tess_z_bytes(n);
  if (zb != 0 && size >= tobj_tess_scratch_size(n) + dpb + zb) {
    size_t q = tobj_tess_align(sn * sizeof(uint32_t), 16);
    w->zk = (uint32_t *)(base + off);
    off += q;
    w->zn = (uint32_t *)(base + off);
    off += q;
    w->zp = (uint32_t *)(base + off);
    off += q;
    w->eb = (uint32_t *)(base + off);
    off += q;
    w->ebp = (uint32_t *)(base + off);
    off += q;
    w->ebn = (uint32_t *)(base + off);
  }
  return 1;
}

static void tobj_tess_set_reflex(tobj_tess_work *w, uint32_t i, int v) {
  if (v)
    w->reflex[i >> 3] |= (uint8_t)(1u << (i & 7u));
  else
    w->reflex[i >> 3] &= (uint8_t)~(1u << (i & 7u));
}
static int tobj_tess_is_reflex(tobj_tess_work *w, uint32_t i) {
  return (w->reflex[i >> 3] >> (i & 7u)) & 1u;
}

/* ----------------------------------------------------------------------- */
/* 2D predicates                                                           */
/* ----------------------------------------------------------------------- */

static double tobj_dabs(double x) { return x < 0.0 ? -x : x; }
static int tobj_is_finite(double x) { return x == x && tobj_dabs(x) < 1e308; }

/* ----------------------------------------------------------------------- */
/* 2D triangulation core (operates entirely on w->p2d)                     */
/* ----------------------------------------------------------------------- */

static void tobj_tess_emit(uint32_t *out, uint32_t *k, uint32_t a, uint32_t b,
                           uint32_t c) {
  out[*k * 3u + 0u] = a;
  out[*k * 3u + 1u] = b;
  out[*k * 3u + 2u] = c;
  (*k)++;
}

/* Fan from corner 0; always valid count, used for convex/forced cases. */
static void tobj_tess_fan(uint32_t n, uint32_t *out, uint32_t *kp) {
  for (uint32_t k = 1; k + 1 < n; k++) tobj_tess_emit(out, kp, 0, k, k + 1);
}

static double tobj_tess_signed_area(const double *p2d, uint32_t n) {
  double a = 0.0;
  for (uint32_t i = 0; i < n; i++) {
    uint32_t j = (i + 1u) % n;
    /* x_i*y_j - x_j*y_i; the fused form rounds the product and the
       subtraction together. */
    a += TOBJ_TESS_FMA(p2d[2 * i], p2d[2 * j + 1],
                       -((p2d[2 * j]) * (p2d[2 * i + 1])));
  }
  return 0.5 * a;
}

static const double *tobj_tess_pt(tobj_tess_work *w, uint32_t i) {
  return &w->p2d[2 * i];
}

/* ----------------------------------------------------------------------- */
/* Exact orientation sign (Shewchuk-style filter + expansion fallback)     */
/* ----------------------------------------------------------------------- */

/* Error-free transforms below must not be contracted into FMAs. */
#if defined(__clang__)
#pragma STDC FP_CONTRACT OFF
#endif

static void tobj_two_sum(double a, double b, double *x, double *y) {
  double s = a + b;
  double bv = s - a;
  double av = s - bv;
  double br = b - bv;
  double ar = a - av;
  *x = s;
  *y = ar + br;
}

static void tobj_split(double a, double *hi, double *lo) {
  double c = 134217729.0 * a; /* 2^27 + 1 */
  double big = c - a;
  double h = c - big;
  *hi = h;
  *lo = a - h;
}

static void tobj_two_prod(double a, double b, double *x, double *y) {
  double p = a * b;
  double ah, al, bh, bl;
  tobj_split(a, &ah, &al);
  tobj_split(b, &bh, &bl);
  double e1 = p - ah * bh;
  double e2 = e1 - al * bh;
  double e3 = e2 - ah * bl;
  *x = p;
  *y = al * bl - e3;
}

/* Add b to the nonoverlapping expansion e[0..*m) (increasing magnitude),
 * dropping zero components. */
static void tobj_grow(double *e, uint32_t *m, double b) {
  double q = b;
  uint32_t k = 0;
  for (uint32_t i = 0; i < *m; i++) {
    double hq, h;
    tobj_two_sum(q, e[i], &hq, &h);
    q = hq;
    if (h != 0.0) {
      e[k] = h;
      k++;
    }
  }
  if (q != 0.0) {
    e[k] = q;
    k++;
  }
  *m = k;
}

static void tobj_grow_prod(double *e, uint32_t *m, double a, double b) {
  double x, y;
  tobj_two_prod(a, b, &x, &y);
  tobj_grow(e, m, y);
  tobj_grow(e, m, x);
}

/* Dekker splitting and the products stay exact in this range. */
static int tobj_exact_ok(double v) {
  double x = tobj_dabs(v);
  return x == 0.0 || (x >= 3.872591914849318e-121 && x <= 2.5822498780869086e+120);
}

/* Sign of orient(a,b,c) = (bx-ax)(cy-ay) - (by-ay)(cx-ax), exact whenever
 * every coordinate magnitude lies in [2^-400, 2^400] or is zero. */
static int tobj_orient_sign(const double *a, const double *b,
                            const double *c) {
  double l = (a[0] - c[0]) * (b[1] - c[1]);
  double r = (a[1] - c[1]) * (b[0] - c[0]);
  double det = l - r;
  double sum = tobj_dabs(l) + tobj_dabs(r);
  if (tobj_dabs(det) >= 3.3306690738754716e-16 * sum)
    return (det > 0.0) - (det < 0.0);
  if (!tobj_exact_ok(a[0]) || !tobj_exact_ok(a[1]) || !tobj_exact_ok(b[0]) ||
      !tobj_exact_ok(b[1]) || !tobj_exact_ok(c[0]) || !tobj_exact_ok(c[1]))
    return (det > 0.0) - (det < 0.0);
  /* det = ax*by - ax*cy - ay*bx + ay*cx + bx*cy - by*cx */
  double e[12];
  uint32_t m = 0;
  tobj_grow_prod(e, &m, a[0], b[1]);
  tobj_grow_prod(e, &m, -a[0], c[1]);
  tobj_grow_prod(e, &m, -a[1], b[0]);
  tobj_grow_prod(e, &m, a[1], c[0]);
  tobj_grow_prod(e, &m, b[0], c[1]);
  tobj_grow_prod(e, &m, -b[1], c[0]);
  if (m == 0) return 0;
  return (e[m - 1] > 0.0) - (e[m - 1] < 0.0);
}

/* a*b*c*d into the expansion, exactly (no underflow or overflow inside
 * tobj_incircle_ok's range). */
static void tobj_grow_prod4(double *e, uint32_t *m, double a, double b,
                            double c, double d) {
  double p[2], q[4];
  tobj_two_prod(a, b, &p[1], &p[0]);
  for (int i = 0; i < 2; i++) tobj_two_prod(p[i], c, &q[2 * i + 1], &q[2 * i]);
  for (int i = 0; i < 4; i++) tobj_grow_prod(e, m, q[i], d);
}

static int tobj_incircle_ok(double v) {
  double x = tobj_dabs(v);
  return x == 0.0 || (x >= 6.525304467998525e-55 && x <= 1.532495540865889e+54);
}

/* Sign of the incircle determinant | x y x^2+y^2 1 | over rows a, b, c, d:
 * positive iff d lies strictly inside the circle through a, b, c when they
 * are counterclockwise. Exact whenever every coordinate magnitude lies in
 * [2^-180, 2^180] or is zero; outside that range the float value's sign. */
static int tobj_incircle_sign(const double *a, const double *b,
                              const double *c, const double *d) {
  double adx = a[0] - d[0], ady = a[1] - d[1];
  double bdx = b[0] - d[0], bdy = b[1] - d[1];
  double cdx = c[0] - d[0], cdy = c[1] - d[1];
  double bc = bdx * cdy - cdx * bdy, ca = cdx * ady - adx * cdy;
  double ab = adx * bdy - bdx * ady;
  double al = adx * adx + ady * ady, bl = bdx * bdx + bdy * bdy;
  double cl = cdx * cdx + cdy * cdy;
  double det = al * bc + bl * ca + cl * ab;
  double perm = al * (tobj_dabs(bdx * cdy) + tobj_dabs(cdx * bdy)) +
                bl * (tobj_dabs(cdx * ady) + tobj_dabs(adx * cdy)) +
                cl * (tobj_dabs(adx * bdy) + tobj_dabs(bdx * ady));
  if (tobj_is_finite(det) && tobj_is_finite(perm) &&
      tobj_dabs(det) > 2.3e-15 * perm)
    return (det > 0.0) - (det < 0.0);
  const double *r[4] = {a, b, c, d};
  for (int i = 0; i < 4; i++)
    if (!tobj_incircle_ok(r[i][0]) || !tobj_incircle_ok(r[i][1]))
      return (det > 0.0) - (det < 0.0);
  /* Stage B (Shewchuk): the determinant of the rounded differences,
   * exactly (12 products). It is the true value when every difference was
   * exact; otherwise its sign holds once it exceeds (4 + 48 eps) eps times
   * the permanent. Differences must stay in the exact range too. */
  double dx[6] = {adx, ady, bdx, bdy, cdx, cdy};
  int dok = 1, dexact = 1;
  for (int i = 0; i < 6; i++) {
    if (!tobj_incircle_ok(dx[i])) dok = 0;
  }
  if (dok) {
    double hq, tl[6];
    for (int i = 0; i < 3; i++) {
      tobj_two_sum(r[i][0], -d[0], &hq, &tl[2 * i]);
      tobj_two_sum(r[i][1], -d[1], &hq, &tl[2 * i + 1]);
    }
    for (int i = 0; i < 6; i++)
      if (tl[i] != 0.0) dexact = 0;
    double f[12 * 8];
    uint32_t fm = 0;
    for (int i = 0; i < 3; i++) {
      double px = dx[2 * i], py = dx[2 * i + 1];
      double ux = dx[2 * ((i + 1) % 3)], uy = dx[2 * ((i + 1) % 3) + 1];
      double vx = dx[2 * ((i + 2) % 3)], vy = dx[2 * ((i + 2) % 3) + 1];
      /* lift(p) * (u x v) */
      tobj_grow_prod4(f, &fm, px, px, ux, vy);
      tobj_grow_prod4(f, &fm, -px, px, vx, uy);
      tobj_grow_prod4(f, &fm, py, py, ux, vy);
      tobj_grow_prod4(f, &fm, -py, py, vx, uy);
    }
    double est = 0.0;
    for (uint32_t i = 0; i < fm; i++) est += f[i];
    if (dexact) {
      if (fm == 0) return 0;
      return (f[fm - 1] > 0.0) - (f[fm - 1] < 0.0);
    }
    const double eps = 1.1102230246251565e-16;
    if (tobj_dabs(est) >= (4.0 + 48.0 * eps) * eps * perm)
      return (est > 0.0) - (est < 0.0);
    /* Stage C (Shewchuk): first-order corrections from the difference
     * tails, in floating point, against (10 + 96 eps) eps^2 perm +
     * (3 + 8 eps) eps |B|. */
    double bound = (10.0 + 96.0 * eps) * eps * eps * perm +
                   (3.0 + 8.0 * eps) * eps * tobj_dabs(est);
    double corr = 0.0;
    for (int i = 0; i < 3; i++) {
      int u = (i + 1) % 3, v = (i + 2) % 3;
      double px = dx[2 * i], py = dx[2 * i + 1], pxt = tl[2 * i], pyt = tl[2 * i + 1];
      double ux = dx[2 * u], uy = dx[2 * u + 1], uxt = tl[2 * u], uyt = tl[2 * u + 1];
      double vx = dx[2 * v], vy = dx[2 * v + 1], vxt = tl[2 * v], vyt = tl[2 * v + 1];
      corr += (px * px + py * py) * ((ux * vyt + vy * uxt) - (uy * vxt + vx * uyt)) +
              2.0 * (px * pxt + py * pyt) * (ux * vy - uy * vx);
    }
    double detc = est + corr;
    if (tobj_dabs(detc) >= bound) return (detc > 0.0) - (detc < 0.0);
  }
  /* Leibniz expansion of the 4x4 determinant with columns x, y, x^2+y^2, 1:
   * row i takes x, row j takes y, row k takes the lift, the fourth the 1. */
  double e[24 * 2 * 8];
  uint32_t m = 0;
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 4; j++)
      for (int k = 0; k < 4; k++) {
        if (i == j || j == k || i == k) continue;
        int l = 6 - i - j - k;
        int inv = (i > j) + (i > k) + (i > l) + (j > k) + (j > l) + (k > l);
        double sg = (inv & 1) ? -1.0 : 1.0;
        tobj_grow_prod4(e, &m, sg * r[i][0], r[j][1], r[k][0], r[k][0]);
        tobj_grow_prod4(e, &m, sg * r[i][0], r[j][1], r[k][1], r[k][1]);
      }
  if (m == 0) return 0;
  return (e[m - 1] > 0.0) - (e[m - 1] < 0.0);
}

int tobj_tess_orient2d(const double *a, const double *b, const double *c) {
  return tobj_orient_sign(a, b, c);
}

int tobj_tess_incircle2d(const double *a, const double *b, const double *c,
                         const double *d) {
  return tobj_incircle_sign(a, b, c, d);
}

static void tobj_tess_key_sift(uint32_t *idx, const uint64_t *key, uint32_t r,
                               uint32_t len) {
  for (;;) {
    uint32_t c = 2u * r + 1u;
    if (c >= len) return;
    if (c + 1u < len && key[idx[c + 1u]] > key[idx[c]]) c++;
    if (key[idx[r]] >= key[idx[c]]) return;
    uint32_t t = idx[r];
    idx[r] = idx[c];
    idx[c] = t;
    r = c;
  }
}

/* Heap sort idx[0..h) by key[idx[]] ascending (no recursion, no allocation). */
static void tobj_tess_key_sort(uint32_t *idx, const uint64_t *key, uint32_t h) {
  for (uint32_t i = h / 2u; i > 0u; i--) tobj_tess_key_sift(idx, key, i - 1u, h);
  for (uint32_t m = h; m > 1u; m--) {
    uint32_t t = idx[0];
    idx[0] = idx[m - 1u];
    idx[m - 1u] = t;
    tobj_tess_key_sift(idx, key, 0, m - 1u);
  }
}

/* p strictly between a and b on a line through all three. */
static int tobj_between(const double *a, const double *p, const double *b) {
  int ax = a[0] != b[0] ? 0 : 1;
  return (a[ax] < p[ax] && p[ax] < b[ax]) || (b[ax] < p[ax] && p[ax] < a[ax]);
}

/* Closed containment of p in triangle (a,b,c) of orientation `ws` (+1/-1). */
static int tobj_in_tri_closed(const double *p, const double *a,
                              const double *b, const double *c, int ws) {
  return ws * tobj_orient_sign(a, b, p) >= 0 &&
         ws * tobj_orient_sign(b, c, p) >= 0 &&
         ws * tobj_orient_sign(c, a, p) >= 0;
}

/* All projected corners lie on one line (exact). */
static int tobj_tess_flat(tobj_tess_work *w, uint32_t n) {
  const double *p0 = tobj_tess_pt(w, 0);
  uint32_t j = 1;
  while (j < n && w->p2d[2 * j] == p0[0] && w->p2d[2 * j + 1] == p0[1]) j++;
  if (j == n) return 1;
  for (uint32_t k = j + 1u; k < n; k++)
    if (tobj_orient_sign(p0, tobj_tess_pt(w, j), tobj_tess_pt(w, k)) != 0)
      return 0;
  return 1;
}

/* Corner `i` is strictly convex with respect to winding `ws`. */
static int tobj_tess_convex_at(tobj_tess_work *w, uint32_t i, int ws) {
  return ws * tobj_orient_sign(tobj_tess_pt(w, w->prv[i]), tobj_tess_pt(w, i),
                               tobj_tess_pt(w, w->nxt[i])) > 0;
}

/* Exact winding: the lowest-then-leftmost vertex of a simple polygon is a
 * strictly convex corner unless its neighbours are collinear with it. */
static int tobj_tess_winding(tobj_tess_work *w, uint32_t n) {
  uint32_t m = 0;
  for (uint32_t i = 1; i < n; i++) {
    const double *p = tobj_tess_pt(w, i), *q = tobj_tess_pt(w, m);
    if (p[1] < q[1] || (p[1] == q[1] && p[0] < q[0])) m = i;
  }
  int s = tobj_orient_sign(tobj_tess_pt(w, (m + n - 1u) % n),
                           tobj_tess_pt(w, m), tobj_tess_pt(w, (m + 1u) % n));
  if (s != 0) return s;
  return tobj_tess_signed_area(w->p2d, n) < 0.0 ? -1 : 1;
}

static void tobj_tess_clip(tobj_tess_work *w, uint32_t *out, uint32_t *k,
                           uint32_t cur, int ws) {
  uint32_t prev = w->prv[cur], next = w->nxt[cur];
  tobj_tess_emit(out, k, prev, cur, next);
  w->nxt[prev] = next;
  w->prv[next] = prev;
  tobj_tess_set_reflex(w, prev, !tobj_tess_convex_at(w, prev, ws));
  tobj_tess_set_reflex(w, next, !tobj_tess_convex_at(w, next, ws));
}

/* ----------------------------------------------------------------------- */
/* z-order index for the ear search (pruning only; tests stay exact)       */
/* ----------------------------------------------------------------------- */

#define TOBJ_TESS_Z_NONE 0xffffffffu

/* Monotone non-decreasing in v, so a point inside a closed box quantises
 * inside the quantised box, and its Morton key lies between the keys of
 * the box's low and high corners. */
static uint32_t tobj_tess_zq(double v, double lo, double inv) {
  double t = (v - lo) * inv;
  double acc = 0.0, step = 16384.0;
  uint32_t q = 0u;
  for (uint32_t bit = 16384u; bit != 0u; bit >>= 1) {
    if (t >= acc + step) {
      acc = acc + step;
      q |= bit;
    }
    step = step * 0.5;
  }
  return q; /* floor(t) clamped to [0, 32767], computed without a cast */
}

static uint32_t tobj_tess_spread(uint32_t x) {
  x = (x | (x << 8)) & 0x00FF00FFu;
  x = (x | (x << 4)) & 0x0F0F0F0Fu;
  x = (x | (x << 2)) & 0x33333333u;
  x = (x | (x << 1)) & 0x55555555u;
  return x;
}

static uint32_t tobj_tess_zkey(tobj_tess_work *w, double x, double y) {
  return tobj_tess_spread(tobj_tess_zq(x, w->zx0, w->zinv)) |
         (tobj_tess_spread(tobj_tess_zq(y, w->zy0, w->zinv)) << 1);
}

static void tobj_tess_z_sift(const uint32_t *key, uint32_t *a, uint32_t i,
                             uint32_t m) {
  for (;;) {
    uint32_t c = 2u * i + 1u;
    if (c >= m) return;
    if (c + 1u < m && key[a[c + 1u]] > key[a[c]]) c = c + 1u;
    if (key[a[c]] <= key[a[i]]) return;
    uint32_t t = a[i];
    a[i] = a[c];
    a[c] = t;
    i = c;
  }
}

static void tobj_tess_z_build(tobj_tess_work *w, uint32_t n) {
  double x0 = w->p2d[0], x1 = x0, y0 = w->p2d[1], y1 = y0;
  for (uint32_t i = 1; i < n; i++) {
    double x = w->p2d[2 * i], y = w->p2d[2 * i + 1];
    if (x < x0) x0 = x;
    if (x > x1) x1 = x;
    if (y < y0) y0 = y;
    if (y > y1) y1 = y;
  }
  double ext = x1 - x0 > y1 - y0 ? x1 - x0 : y1 - y0;
  w->zx0 = x0;
  w->zy0 = y0;
  w->zinv = ext > 0.0 ? 32767.0 / ext : 0.0;
  uint32_t *ord = w->zp;
  for (uint32_t i = 0; i < n; i++) {
    w->zk[i] = tobj_tess_zkey(w, w->p2d[2 * i], w->p2d[2 * i + 1]);
    ord[i] = i;
    w->eb[i] = TOBJ_TESS_Z_NONE;
  }
  for (uint32_t i = n / 2u; i > 0; i--) tobj_tess_z_sift(w->zk, ord, i - 1u, n);
  for (uint32_t m = n; m > 1; m--) {
    uint32_t t = ord[0];
    ord[0] = ord[m - 1u];
    ord[m - 1u] = t;
    tobj_tess_z_sift(w->zk, ord, 0, m - 1u);
  }
  for (uint32_t i = 0; i + 1u < n; i++) w->zn[ord[i]] = ord[i + 1u];
  w->zn[ord[n - 1u]] = TOBJ_TESS_Z_NONE;
  uint32_t prev = TOBJ_TESS_Z_NONE;
  for (uint32_t v = ord[0]; v != TOBJ_TESS_Z_NONE; v = w->zn[v]) {
    w->zp[v] = prev;
    prev = v;
  }
}

static void tobj_tess_z_unlink(tobj_tess_work *w, uint32_t i) {
  uint32_t a = w->zp[i], b = w->zn[i];
  if (a != TOBJ_TESS_Z_NONE) w->zn[a] = b;
  if (b != TOBJ_TESS_Z_NONE) w->zp[b] = a;
}

/* Corner r blocks the candidate ear (prev, cur, next) with bounding box
 * bb = {x0, y0, x1, y1}. */
static int tobj_tess_ear_blocks(tobj_tess_work *w, uint32_t r, uint32_t prev,
                                uint32_t cur, uint32_t next, int ws,
                                const double *bb) {
  if (r == prev || r == cur || r == next) return 0;
  if (!tobj_tess_is_reflex(w, r)) return 0;
  const double *pr = tobj_tess_pt(w, r);
  if (pr[0] < bb[0] || pr[1] < bb[1] || pr[0] > bb[2] || pr[1] > bb[3])
    return 0;
  const double *pp = tobj_tess_pt(w, prev);
  const double *pn = tobj_tess_pt(w, next);
  if ((pr[0] == pp[0] && pr[1] == pp[1]) || (pr[0] == pn[0] && pr[1] == pn[1]))
    return 0;
  return tobj_in_tri_closed(pr, pp, tobj_tess_pt(w, cur), pn, ws);
}

static void tobj_tess_eb_set(tobj_tess_work *w, uint32_t cur, uint32_t r) {
  w->eb[cur] = r;
  w->ebp[cur] = w->prv[cur];
  w->ebn[cur] = w->nxt[cur];
}

/* The blocker found by cur's last failed test still blocks: cur has the
 * same neighbours (so the same triangle), and the blocker is still in the
 * ring (a removed corner is never again its old prev's next) and still
 * reflex. The full test would then fail too, so it can be skipped. */
static int tobj_tess_eb_holds(tobj_tess_work *w, uint32_t cur) {
  uint32_t r = w->eb[cur];
  if (r == TOBJ_TESS_Z_NONE) return 0;
  if (w->ebp[cur] != w->prv[cur] || w->ebn[cur] != w->nxt[cur]) return 0;
  if (w->nxt[w->prv[r]] != r) return 0;
  return tobj_tess_is_reflex(w, r);
}

/* The exact ear test of tobj_tess_ear_kind for a strictly convex corner,
 * visiting only the live corners whose keys fall in the triangle's box. */
static int tobj_tess_ear_z(tobj_tess_work *w, uint32_t cur, int ws) {
  uint32_t prev = w->prv[cur], next = w->nxt[cur];
  if (tobj_tess_eb_holds(w, cur)) return 0;
  const double *pp = tobj_tess_pt(w, prev);
  const double *pc = tobj_tess_pt(w, cur);
  const double *pn = tobj_tess_pt(w, next);
  double x0 = pp[0], x1 = pp[0], y0 = pp[1], y1 = pp[1];
  if (pc[0] < x0) x0 = pc[0];
  if (pc[0] > x1) x1 = pc[0];
  if (pn[0] < x0) x0 = pn[0];
  if (pn[0] > x1) x1 = pn[0];
  if (pc[1] < y0) y0 = pc[1];
  if (pc[1] > y1) y1 = pc[1];
  if (pn[1] < y0) y0 = pn[1];
  if (pn[1] > y1) y1 = pn[1];
  double bb[4];
  bb[0] = x0;
  bb[1] = y0;
  bb[2] = x1;
  bb[3] = y1;
  uint32_t lo = tobj_tess_zkey(w, x0, y0), hi = tobj_tess_zkey(w, x1, y1);
  for (uint32_t r = w->zn[cur]; r != TOBJ_TESS_Z_NONE && w->zk[r] <= hi;
       r = w->zn[r])
    if (tobj_tess_ear_blocks(w, r, prev, cur, next, ws, bb)) {
      tobj_tess_eb_set(w, cur, r);
      return 0;
    }
  for (uint32_t r = w->zp[cur]; r != TOBJ_TESS_Z_NONE && w->zk[r] >= lo;
       r = w->zp[r])
    if (tobj_tess_ear_blocks(w, r, prev, cur, next, ws, bb)) {
      tobj_tess_eb_set(w, cur, r);
      return 0;
    }
  return 1;
}

/* Ear test with exact predicates. Returns 1 for a valid ear, 2 for a
 * removable degenerate spike (collinear fold-back), 0 otherwise. */
static int tobj_tess_ear_kind(tobj_tess_work *w, uint32_t cur, int ws) {
  uint32_t prev = w->prv[cur], next = w->nxt[cur];
  const double *pp = tobj_tess_pt(w, prev);
  const double *pc = tobj_tess_pt(w, cur);
  const double *pn = tobj_tess_pt(w, next);
  int o = ws * tobj_orient_sign(pp, pc, pn);
  if (o < 0) return 0;
  if (o == 0) return tobj_between(pp, pc, pn) ? 0 : 2;
  if (w->zk != NULL) return tobj_tess_ear_z(w, cur, ws);
  for (uint32_t r = w->nxt[next]; r != prev; r = w->nxt[r]) {
    if (!tobj_tess_is_reflex(w, r)) continue;
    const double *pr = tobj_tess_pt(w, r);
    if ((pr[0] == pp[0] && pr[1] == pp[1]) ||
        (pr[0] == pn[0] && pr[1] == pn[1]))
      continue; /* coincident with a triangle corner: touches, not inside */
    if (tobj_in_tri_closed(pr, pp, pc, pn, ws)) return 0;
  }
  return 1;
}

/* Closed segment intersection of (a,b) and (c,d), exact. */
static int tobj_seg_touch(const double *a, const double *b, const double *c,
                          const double *d) {
  int o1 = tobj_orient_sign(a, b, c), o2 = tobj_orient_sign(a, b, d);
  int o3 = tobj_orient_sign(c, d, a), o4 = tobj_orient_sign(c, d, b);
  if (o1 * o2 < 0 && o3 * o4 < 0) return 1;
  if (o1 == 0 && (tobj_between(a, c, b) || (c[0] == a[0] && c[1] == a[1]) ||
                  (c[0] == b[0] && c[1] == b[1])))
    return 1;
  if (o2 == 0 && (tobj_between(a, d, b) || (d[0] == a[0] && d[1] == a[1]) ||
                  (d[0] == b[0] && d[1] == b[1])))
    return 1;
  if (o3 == 0 && tobj_between(c, a, d)) return 1;
  if (o4 == 0 && tobj_between(c, b, d)) return 1;
  return 0;
}

/* Segment i->j leaves corner i into the polygon interior (ring order,
 * winding ws). */
static int tobj_tess_in_cone(tobj_tess_work *w, uint32_t n, uint32_t i,
                             uint32_t j, int ws) {
  const double *a = tobj_tess_pt(w, i), *b = tobj_tess_pt(w, j);
  const double *a0 = tobj_tess_pt(w, (i + n - 1u) % n);
  const double *a1 = tobj_tess_pt(w, (i + 1u) % n);
  if (ws * tobj_orient_sign(a0, a, a1) >= 0)
    return ws * tobj_orient_sign(a, b, a0) > 0 &&
           ws * tobj_orient_sign(b, a, a1) > 0;
  return !(ws * tobj_orient_sign(a, b, a1) >= 0 &&
           ws * tobj_orient_sign(b, a, a0) >= 0);
}

/* (i,j), i<j non-adjacent, is a proper internal diagonal: inside both
 * cones, and touching no polygon vertex or edge other than at i and j. */
static int tobj_tess_diagonal(tobj_tess_work *w, uint32_t n, uint32_t i,
                              uint32_t j, int ws) {
  if (!tobj_tess_in_cone(w, n, i, j, ws) || !tobj_tess_in_cone(w, n, j, i, ws))
    return 0;
  const double *a = tobj_tess_pt(w, i), *b = tobj_tess_pt(w, j);
  if (a[0] == b[0] && a[1] == b[1]) return 0;
  for (uint32_t k = 0; k < n; k++) {
    uint32_t k1 = (k + 1u) % n;
    if (k == i || k == j || k1 == i || k1 == j) continue;
    if (tobj_seg_touch(a, b, tobj_tess_pt(w, k), tobj_tess_pt(w, k1)))
      return 0;
  }
  for (uint32_t k = 0; k < n; k++) {
    if (k == i || k == j) continue;
    const double *p = tobj_tess_pt(w, k);
    if (tobj_orient_sign(a, b, p) == 0 &&
        (tobj_between(a, p, b) || (p[0] == a[0] && p[1] == a[1]) ||
         (p[0] == b[0] && p[1] == b[1])))
      return 0;
  }
  return 1;
}

/* Fill w->dpv: dpv[i*n+j] = 1 iff (i,j), i<j, is a ring edge or a proper
 * internal diagonal. */
static void tobj_tess_dp_chords(tobj_tess_work *w, uint32_t n, int ws) {
  for (uint32_t i = 0; i < n; i++)
    for (uint32_t j = 0; j < n; j++) {
      uint8_t v = 0;
      if (i < j) {
        if (j == i + 1u || (i == 0 && j == n - 1u))
          v = 1;
        else
          v = (uint8_t)tobj_tess_diagonal(w, n, i, j, ws);
      }
      w->dpv[i * n + j] = v;
    }
}

/* Emit the DP triangulation recorded in w->dpk, using nxt/prv as a stack. */
static void tobj_tess_dp_emit(tobj_tess_work *w, uint32_t n, uint32_t *out) {
  uint32_t k = 0, sp = 0;
  w->nxt[0] = 0;
  w->prv[0] = n - 1u;
  sp = 1;
  while (sp > 0) {
    sp--;
    uint32_t i = w->nxt[sp], j = w->prv[sp];
    if (j < i + 2u) continue;
    uint32_t m = w->dpk[i * n + j];
    tobj_tess_emit(out, &k, i, m, j);
    w->nxt[sp] = i;
    w->prv[sp] = m;
    sp++;
    w->nxt[sp] = m;
    w->prv[sp] = j;
    sp++;
  }
}

/* Triangulate the ring (n>=5) already projected into w->p2d.
 * Returns OK or DEGENERATE_BESTEFFORT. Always writes n-2 triangles.
 *
 * For a simple polygon every predicate is exact, an ear always exists (two
 * ears theorem) and clipping it keeps the ring simple, so the result is a
 * valid triangulation with no zero-area triangles. Non-simple input falls
 * through to a best-effort escalation that still makes progress each pass. */
static tobj_tess_status tobj_tess_run2d(tobj_tess_work *w, uint32_t n,
                                        uint32_t *out, uint32_t flags) {
  uint32_t k = 0;

  if (flags & (TOBJ_TESS_FLAG_FORCE_FAN | TOBJ_TESS_FLAG_ASSUME_CONVEX)) {
    tobj_tess_fan(n, out, &k);
    return (flags & TOBJ_TESS_FLAG_FORCE_FAN) ? TOBJ_TESS_DEGENERATE_BESTEFFORT
                                              : TOBJ_TESS_OK;
  }

  int ws = tobj_tess_winding(w, n);
  uint32_t nonconvex = 0;
  for (uint32_t i = 0; i < n; i++) {
    w->nxt[i] = (i + 1u) % n;
    w->prv[i] = (i + n - 1u) % n;
  }
  for (uint32_t i = 0; i < n; i++) {
    int rfx = !tobj_tess_convex_at(w, i, ws);
    tobj_tess_set_reflex(w, i, rfx);
    nonconvex += (uint32_t)rfx;
  }

  /* Strictly convex fast path: all turns agree and the edge direction
   * changes x-sign exactly twice (rules out star polygons). */
  if (nonconvex == 0) {
    uint32_t flips = 0;
    int last = 0;
    for (uint32_t i = 0; i <= n; i++) {
      uint32_t a = i % n, b = (i + 1u) % n;
      double d = w->p2d[2 * b] - w->p2d[2 * a];
      int sd = (d > 0.0) - (d < 0.0);
      if (sd == 0) continue;
      if (last != 0 && sd != last) flips++;
      last = sd;
    }
    if (flips <= 2) {
      tobj_tess_fan(n, out, &k);
      return TOBJ_TESS_OK;
    }
  }

  /* All turns agree yet the ring winds more than once: self-intersecting. */
  tobj_tess_status status =
      nonconvex == 0 ? TOBJ_TESS_DEGENERATE_BESTEFFORT : TOBJ_TESS_OK;
  if (w->zk != NULL) tobj_tess_z_build(w, n);
  uint32_t remaining = n;
  uint32_t cur = 0;
  uint32_t guard = 0;
  int relax = 0; /* 0 exact ears, 1 any convex corner, 2 force */

  while (remaining > 3) {
    int kind;
    if (relax == 0)
      kind = tobj_tess_ear_kind(w, cur, ws);
    else if (relax == 1)
      kind = tobj_tess_convex_at(w, cur, ws) ? 2 : 0;
    else
      kind = 2;
    if (kind != 0) {
      uint32_t next = w->nxt[cur];
      if (kind == 2) status = TOBJ_TESS_DEGENERATE_BESTEFFORT;
      tobj_tess_clip(w, out, &k, cur, ws);
      if (w->zk != NULL) tobj_tess_z_unlink(w, cur);
      remaining--;
      cur = w->nxt[next];
      guard = 0;
      relax = 0;
      continue;
    }
    cur = w->nxt[cur];
    guard++;
    if (guard > remaining) {
      relax++;
      guard = 0;
    }
  }

  uint32_t a = cur;
  uint32_t b = w->nxt[a];
  uint32_t c = w->nxt[b];
  /* Every clipped ear turned with the winding; on a self-intersecting ring
   * the last triangle can still turn against it. */
  if (ws * tobj_orient_sign(tobj_tess_pt(w, a), tobj_tess_pt(w, b),
                            tobj_tess_pt(w, c)) <= 0)
    status = TOBJ_TESS_DEGENERATE_BESTEFFORT;
  tobj_tess_emit(out, &k, a, b, c);
  return status;
}

/* ----------------------------------------------------------------------- */
/* per-precision wrappers (projection + dispatch)                          */
/* ----------------------------------------------------------------------- */

#define TOBJ_TESS_REAL float
#define TOBJ_TESS_SUF _f
#include "tobj_tess_impl.inc"
#undef TOBJ_TESS_REAL
#undef TOBJ_TESS_SUF

#define TOBJ_TESS_REAL double
#define TOBJ_TESS_SUF _d
#include "tobj_tess_impl.inc"
#undef TOBJ_TESS_REAL
#undef TOBJ_TESS_SUF
