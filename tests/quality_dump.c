/*
 * quality_dump.c -- C side of formal/tools/qualitydiff.sh.
 *
 *   quality_dump gen [count]  random simple integer faces in z = 0
 *                             (star-shaped rings, lattice strips), one per
 *                             line: `n x0 y0 ...`
 *   quality_dump shape|quad   read them, print `n x0 y0 ... | a b c;... |
 *                             pair flags` with SHAPE or QUAD quality
 */
#include "tobj_tess.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 200u

static uint64_t g_rng = 0xD1B54A32D192ED03ull;
static uint32_t rnd(uint32_t m) {
  g_rng ^= g_rng << 13;
  g_rng ^= g_rng >> 7;
  g_rng ^= g_rng << 17;
  return (uint32_t)(g_rng % m);
}

static int gen(long count) {
  long x[MAXN], y[MAXN];
  for (long k = 0; k < count; k++) {
    uint32_t n = 0;
    if (rnd(4) == 0) { /* lattice strip: collinear runs, cocircular quads */
      uint32_t w = 2 + rnd(30), h = 1 + rnd(3);
      for (uint32_t i = 0; i < w; i++) { x[n] = i; y[n] = 0; n++; }
      for (uint32_t i = 0; i < h; i++) { x[n] = w; y[n] = i; n++; }
      for (uint32_t i = w; i > 0; i--) { x[n] = i; y[n] = h; n++; }
      for (uint32_t i = h; i > 0; i--) { x[n] = 0; y[n] = i; n++; }
    } else {
      uint32_t m = 4 + rnd(rnd(3) == 0 ? 150 : 30);
      for (uint32_t i = 0; i < m; i++) {
        double a = 6.283185307179586 * (i + 0.45 * (rnd(100) / 100.0)) / m;
        double r = 20.0 + rnd(300);
        long xi = lround(r * cos(a)), yi = lround(r * sin(a));
        if (n > 0 && xi == x[n - 1] && yi == y[n - 1]) continue;
        x[n] = xi;
        y[n] = yi;
        n++;
      }
      int ok = n >= 4;
      for (uint32_t i = 0; i < n && ok; i++) {
        uint32_t j = (i + 1) % n;
        if (x[i] * y[j] - x[j] * y[i] <= 0) ok = 0;
      }
      if (!ok) { k--; continue; }
    }
    printf("%u", n);
    for (uint32_t i = 0; i < n; i++) printf(" %ld %ld", x[i], y[i]);
    printf("\n");
  }
  return 0;
}

int main(int argc, char **argv) {
  if (argc > 1 && !strcmp(argv[1], "gen")) return gen(argc > 2 ? atol(argv[2]) : 5000);
  uint32_t q = argc > 1 && !strcmp(argv[1], "quad") ? TOBJ_TESS_QUALITY_QUAD
                                                     : TOBJ_TESS_QUALITY_SHAPE;
  static unsigned char scratch[1 << 20];
  static char line[1 << 16];
  static double p[3 * MAXN];
  static uint32_t out[3 * MAXN];
  static uint8_t pair[MAXN];
  while (fgets(line, sizeof line, stdin)) {
    line[strcspn(line, "\n")] = 0;
    char *s = line;
    uint32_t n = (uint32_t)strtoul(s, &s, 10);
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
    d.scratch_size = tobj_tess_scratch_size_quality(n);
    d.quality = q;
    d.out_pair = pair;
    tobj_tess_result r;
    tobj_tess_polygon_d(&d, &r);
    printf("%s | %d |", line, (int)r.status);
    for (uint32_t t = 0; t < r.num_triangles; t++)
      printf("%s%u %u %u", t ? ";" : " ", out[3 * t], out[3 * t + 1], out[3 * t + 2]);
    printf(" |");
    for (uint32_t t = 0; t < r.num_triangles; t++) printf(" %u", pair[t]);
    printf("\n");
  }
  return 0;
}
