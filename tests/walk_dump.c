/*
 * walk_dump.c -- C side of formal/tools/walkdiff.sh.
 *
 *   walk_dump gen [count]  print random integer faces, `n x0 y0 ...`:
 *                          star-shaped rings of 5..300 corners (z-order
 *                          index from 64), lattice rings that are mostly
 *                          self-intersecting, and small-radius rings with
 *                          collinear and repeated corners
 *   walk_dump              read such lines and print tobj_tess's ear-clipping
 *                          triangles (NO_DP), each rotated to start at its
 *                          least index, sorted, one line per face
 */
#include "tobj_tess.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 300u

static uint64_t g_rng = 0x9E3779B97F4A7C15ull;
static uint32_t rnd(uint32_t m) {
  g_rng ^= g_rng << 13;
  g_rng ^= g_rng >> 7;
  g_rng ^= g_rng << 17;
  return (uint32_t)(g_rng % m);
}

static void put(uint32_t n, const long *x, const long *y) {
  printf("%u", n);
  for (uint32_t i = 0; i < n; i++) printf(" %ld %ld", x[i], y[i]);
  printf("\n");
}

static int gen(long count) {
  long x[MAXN], y[MAXN];
  for (long k = 0; k < count; k++) {
    uint32_t kind = rnd(3), n;
    if (kind == 0) {
      n = 5 + rnd(rnd(4) == 0 ? MAXN - 5 : 60);
      for (uint32_t i = 0; i < n; i++) {
        double a = 6.283185307179586 * (i + 0.45 * (rnd(100) / 100.0)) / n;
        double r = 50.0 + rnd(950);
        x[i] = lround(r * cos(a));
        y[i] = lround(r * sin(a));
      }
    } else if (kind == 1) {
      n = 5 + rnd(36);
      for (uint32_t i = 0; i < n; i++) {
        x[i] = (long)rnd(9);
        y[i] = (long)rnd(9);
      }
    } else {
      n = 5 + rnd(40);
      for (uint32_t i = 0; i < n; i++) {
        double a = 6.283185307179586 * i / n;
        double r = 2.0 + rnd(3);
        x[i] = lround(r * cos(a));
        y[i] = lround(r * sin(a));
      }
    }
    put(n, x, y);
  }
  return 0;
}

static int cmp3(const void *a, const void *b) {
  const uint32_t *p = a, *q = b;
  for (int i = 0; i < 3; i++)
    if (p[i] != q[i]) return p[i] < q[i] ? -1 : 1;
  return 0;
}

int main(int argc, char **argv) {
  if (argc > 1 && !strcmp(argv[1], "gen")) return gen(argc > 2 ? atol(argv[2]) : 20000);
  static unsigned char scratch[1 << 20];
  static char line[1 << 16];
  static double p[3 * MAXN];
  static uint32_t out[3 * MAXN];
  while (fgets(line, sizeof line, stdin)) {
    char *s = line;
    uint32_t n = (uint32_t)strtoul(s, &s, 10);
    if (n > MAXN) n = MAXN;
    for (uint32_t i = 0; i < n; i++) {
      p[3 * i] = strtod(s, &s);
      p[3 * i + 1] = strtod(s, &s);
      p[3 * i + 2] = 0.0;
    }
    tobj_tess_desc_d d;
    memset(&d, 0, sizeof d);
    d.points = p;
    d.n = n;
    d.out_indices = out;
    d.out_cap = 3 * MAXN;
    d.scratch = scratch;
    d.scratch_size = tobj_tess_scratch_size_dp(n);
    d.flags = TOBJ_TESS_FLAG_NO_DP;
    tobj_tess_result r;
    tobj_tess_polygon_d(&d, &r);
    for (uint32_t t = 0; t < r.num_triangles; t++) {
      uint32_t *q = out + 3 * t, a = q[0], b = q[1], c = q[2];
      if (b < a && b < c) { q[0] = b; q[1] = c; q[2] = a; }
      else if (c < a && c < b) { q[0] = c; q[1] = a; q[2] = b; }
    }
    qsort(out, r.num_triangles, 3 * sizeof(uint32_t), cmp3);
    for (uint32_t t = 0; t < r.num_triangles; t++)
      printf("%s%u %u %u", t ? ";" : "", out[3 * t], out[3 * t + 1], out[3 * t + 2]);
    printf("\n");
  }
  return 0;
}
