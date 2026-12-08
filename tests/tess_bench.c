/*
 * tess_bench.c -- timing of the tobj_tess strategies per face shape.
 * Not part of `make check`. Build from tests/ as a one-off:
 *   cc -std=c11 -O2 -I.. -o tess_bench tess_bench.c ../tobj_tess.c -lm
 *
 * Shapes (the first three follow the sets of PR #423): regular n-gons,
 * random convex polygons, two-radius stars (n = 2 * points), a wavy
 * outline, a comb and a square spiral. Columns, in microseconds per face:
 *   auto    default flags, full scratch (DP for n <= 16, z-order search)
 *   ear     TOBJ_TESS_FLAG_NO_DP, full scratch (ear clipping, z-order)
 *   ear-lin TOBJ_TESS_FLAG_NO_DP, plain scratch (linear ear search)
 *   fan     TOBJ_TESS_FLAG_FORCE_FAN (lower bound; invalid on concave)
 */
#define _POSIX_C_SOURCE 199309L
#include "tobj_tess.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define PI 3.14159265358979323846

static uint64_t g_rng = 0x9E3779B97F4A7C15ull;
static double urand(void) {
  g_rng = g_rng * 6364136223846793005ull + 1442695040888963407ull;
  return (double)(g_rng >> 11) * (1.0 / 9007199254740992.0);
}

static int cmp_d(const void *a, const void *b) {
  double x = *(const double *)a, y = *(const double *)b;
  return (x > y) - (x < y);
}

static void put(double *p, uint32_t i, double x, double y) {
  p[3 * i] = x;
  p[3 * i + 1] = y;
  p[3 * i + 2] = 0.0;
}

static uint32_t shape_regular(double *p, uint32_t n) {
  for (uint32_t i = 0; i < n; i++)
    put(p, i, cos(2 * PI * i / n), sin(2 * PI * i / n));
  return n;
}

static uint32_t shape_convex(double *p, uint32_t n) {
  double *a = malloc(sizeof(double) * n);
  for (uint32_t i = 0; i < n; i++) a[i] = 2 * PI * urand();
  qsort(a, n, sizeof(double), cmp_d);
  for (uint32_t i = 0; i < n; i++) put(p, i, cos(a[i]), sin(a[i]));
  free(a);
  return n;
}

static uint32_t shape_star(double *p, uint32_t n) {
  for (uint32_t i = 0; i < n; i++) {
    double r = (i & 1u) ? 0.4 : 1.0;
    put(p, i, r * cos(2 * PI * i / n), r * sin(2 * PI * i / n));
  }
  return n;
}

static uint32_t shape_wavy(double *p, uint32_t n) {
  for (uint32_t i = 0; i < n; i++) {
    double a = 2 * PI * (i + 0.5) / n;
    double r = 1.0 + 0.03 * sin(37 * a) + 0.002 * urand();
    put(p, i, r * cos(a), r * sin(a));
  }
  return n;
}

static uint32_t shape_comb(double *p, uint32_t n) {
  uint32_t k = n / 4u, m = 0;
  if (k < 2) k = 2;
  put(p, m++, 0, 0);
  put(p, m++, 4.0 * k, 0);
  for (uint32_t t = k; t-- > 0;) {
    put(p, m++, 4.0 * t + 3, 100);
    put(p, m++, 4.0 * t + 2, 100);
    put(p, m++, 4.0 * t + 2, 10);
    if (t > 0) put(p, m++, 4.0 * t, 10);
  }
  put(p, m++, 0, 10);
  return m;
}

/* Square spiral band of width 2 with `turns` turns (deep nesting). The
 * corner count follows from turns: 2 * (4 * turns + 1). */
static uint32_t shape_spiral(double *p, uint32_t n) {
  uint32_t turns = n / 8u;
  if (turns < 1) turns = 1;
  static const int dx[4] = {1, 0, -1, 0}, dy[4] = {0, 1, 0, -1};
  uint32_t c = 4u * turns + 1u, m = 0;
  double x = 0, y = 0, len = 4;
  for (uint32_t s = 0; s < c; s++) {
    put(p, m++, x, y);
    x += dx[s & 3] * len;
    y += dy[s & 3] * len;
    len += 4;
  }
  for (uint32_t i = c; i-- > 0;) {
    uint32_t s = i == 0 ? 0 : i - 1, s2 = i == c - 1 ? i - 1 : i;
    double ox = dy[s & 3] + dy[s2 & 3], oy = -dx[s & 3] - dx[s2 & 3];
    if (ox == 0 && oy == 0) {
      ox = dy[s & 3] * 2;
      oy = -dx[s & 3] * 2;
    }
    put(p, m++, p[3 * i] + ox, p[3 * i + 1] + oy);
  }
  return m;
}

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec + 1e-9 * (double)t.tv_nsec;
}

static double run(const double *p, uint32_t n, uint32_t flags, size_t sz,
                  void *scratch, uint32_t *out, int *status) {
  tobj_tess_desc_d d;
  memset(&d, 0, sizeof d);
  d.points = p;
  d.n = n;
  d.flags = flags;
  d.out_indices = out;
  d.out_cap = 3u * n;
  d.scratch = scratch;
  d.scratch_size = sz;
  tobj_tess_result r;
  uint32_t reps = 1;
  double t;
  for (;;) {
    double t0 = now();
    for (uint32_t i = 0; i < reps; i++) tobj_tess_polygon_d(&d, &r);
    t = now() - t0;
    if (t > 0.05 || reps >= (1u << 20)) break;
    reps *= 4;
  }
  *status = (int)r.status;
  return 1e6 * t / reps;
}

typedef uint32_t (*shape_fn)(double *, uint32_t);

static void table(const char *name, shape_fn f, const uint32_t *ns, int cnt) {
  printf("\n%s (us/face; * = status not OK)\n", name);
  printf("%7s %10s %10s %10s %10s\n", "n", "auto", "ear", "ear-lin", "fan");
  for (int i = 0; i < cnt; i++) {
    uint32_t cap = ns[i] + 8;
    double *p = malloc(sizeof(double) * 3 * cap);
    uint32_t *out = malloc(sizeof(uint32_t) * 3 * cap);
    uint32_t n = f(p, ns[i]);
    size_t full = tobj_tess_scratch_size_dp(n);
    void *scratch = malloc(full);
    const uint32_t flags[4] = {0, TOBJ_TESS_FLAG_NO_DP, TOBJ_TESS_FLAG_NO_DP,
                               TOBJ_TESS_FLAG_FORCE_FAN};
    printf("%7u", n);
    for (int c = 0; c < 4; c++) {
      int st;
      size_t sz = c == 2 ? tobj_tess_scratch_size(n) : full;
      double us = run(p, n, flags[c], sz, scratch, out, &st);
      printf(" %9.2f%c", us, (st != 0 && c != 3) ? '*' : ' ');
    }
    printf("\n");
    free(scratch);
    free(out);
    free(p);
  }
}

int main(void) {
  static const uint32_t small[] = {4, 8, 16, 32, 64, 128, 256, 512, 1024};
  static const uint32_t big[] = {64, 256, 1024, 4096, 16384};
  table("regular n-gon", shape_regular, small, 9);
  table("random convex", shape_convex, small, 9);
  table("star (two radii)", shape_star, small, 9);
  table("wavy outline", shape_wavy, big, 5);
  table("comb", shape_comb, big, 5);
  table("square spiral", shape_spiral, big, 4);
  return 0;
}
