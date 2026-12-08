/*
 * dp_dump.c -- C side of formal/tools/dpdiff.sh.
 *
 *   dp_dump gen [count]  print random simple integer faces, `n x0 y0 ...`
 *   dp_dump              read such lines, print tobj_tess's triangles sorted
 *                        (`i m j;...`), one line per face
 *
 * Faces are random star-shaped rings (5..16 corners, some convex, with
 * collinear and near-sliver corners on a small lattice), z = 0.
 */
#include "tobj_tess.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t g_rng = 0x2545F4914F6CDD1Dull;
static uint32_t rnd(uint32_t m) {
  g_rng ^= g_rng << 13;
  g_rng ^= g_rng >> 7;
  g_rng ^= g_rng << 17;
  return (uint32_t)(g_rng % m);
}

static int gen(long count) {
  for (long k = 0; k < count; k++) {
    uint32_t n = 5 + rnd(12);
    int conv = rnd(4) == 0;
    int64_t xs[16], ys[16];
    uint32_t m = 0;
    for (uint32_t i = 0; i < n; i++) {
      double a = 2.0 * 3.14159265358979323846 * (i + 0.5 * (rnd(100) / 100.0)) / n;
      double r = conv ? 40.0 : 10.0 + rnd(40);
      int64_t x = (int64_t)floor(r * cos(a) + 0.5), y = (int64_t)floor(r * sin(a) + 0.5);
      if (m > 0 && x == xs[m - 1] && y == ys[m - 1]) continue;
      xs[m] = x;
      ys[m] = y;
      m++;
    }
    int ok = m >= 5;
    for (uint32_t i = 0; i < m && ok; i++) {
      uint32_t j = (i + 1) % m;
      if (xs[i] * ys[j] - xs[j] * ys[i] <= 0) ok = 0; /* strictly star-shaped */
    }
    if (!ok) {
      k--;
      continue;
    }
    printf("%u", m);
    for (uint32_t i = 0; i < m; i++) printf(" %lld %lld", (long long)xs[i], (long long)ys[i]);
    printf("\n");
  }
  return 0;
}

static int cmp3(const void *a, const void *b) {
  const uint32_t *x = a, *y = b;
  for (int i = 0; i < 3; i++)
    if (x[i] != y[i]) return x[i] < y[i] ? -1 : 1;
  return 0;
}

int main(int argc, char **argv) {
  if (argc > 1 && !strcmp(argv[1], "gen")) return gen(argc > 2 ? atol(argv[2]) : 20000);
  static unsigned char scratch[1 << 16];
  char line[4096];
  while (fgets(line, sizeof line, stdin)) {
    char *s = line;
    uint32_t n = (uint32_t)strtoul(s, &s, 10);
    double p[3 * 16];
    for (uint32_t i = 0; i < n && i < 16; i++) {
      p[3 * i] = strtod(s, &s);
      p[3 * i + 1] = strtod(s, &s);
      p[3 * i + 2] = 0.0;
    }
    uint32_t out[3 * 16];
    tobj_tess_desc_d d;
    memset(&d, 0, sizeof d);
    d.points = p;
    d.n = n;
    d.out_indices = out;
    d.out_cap = 3 * 16;
    d.scratch = scratch;
    d.scratch_size = tobj_tess_scratch_size_dp(n);
    tobj_tess_result r;
    tobj_tess_polygon_d(&d, &r);
    qsort(out, r.num_triangles, 3 * sizeof(uint32_t), cmp3);
    for (uint32_t t = 0; t < r.num_triangles; t++)
      printf("%s%u %u %u", t ? ";" : "", out[3 * t], out[3 * t + 1], out[3 * t + 2]);
    printf("\n");
  }
  return 0;
}
