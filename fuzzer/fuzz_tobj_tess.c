/*
 * fuzz_tobj_tess.c -- libFuzzer harness for tobj_tess on raw rings.
 *
 * Input: byte 0 selects flags and scratch mode; the rest is read as int16
 * coordinate triples (a small lattice, so collinear, coincident, touching
 * and self-intersecting rings are common). Checks the contract: n-2
 * triangles, indices < n, distinct corners, never INVALID/OOM for finite
 * input, for float and double, with and without DP scratch. Bits 4-5
 * select a quality objective; then, on planar rings the double result
 * reports OK for, every triangle's exact normal must point the same way
 * along the ring's Newell normal and none may be degenerate (a flip that
 * broke validity would turn one over). On a self-intersecting ring that
 * still reports OK that common side can be against the Newell normal.
 *
 * Build (libFuzzer):
 *   clang -std=c11 -g -O1 -fsanitize=address,undefined,fuzzer \
 *     -I../src -o fuzz_tobj_tess fuzz_tobj_tess.c ../src/tobj_tess.c
 */
#include "tobj_tess.h"

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 256u

static unsigned char g_scratch[1 << 18];
static uint32_t g_out[3 * MAXN];
static uint8_t g_pair[MAXN];

static void check(const tobj_tess_result *r, uint32_t n) {
  if (r->status == TOBJ_TESS_INVALID || r->status == TOBJ_TESS_OOM) abort();
  if (r->num_triangles != n - 2u) abort();
  int side = 0;
  for (uint32_t t = 0; t < r->num_triangles; t++) {
    uint32_t a = g_out[3 * t], b = g_out[3 * t + 1], c = g_out[3 * t + 2];
    if (a >= n || b >= n || c >= n || a == b || b == c || a == c) abort();
  }
}

/* Planar integer ring with OK status: every triangle faces the same way
 * along the Newell normal, none edge-on (exact: int16 input, int64
 * vectors, 128-bit dot products; libFuzzer builds use clang). */
static void check_orient(const double *p, uint32_t n, const tobj_tess_result *r) {
  int64_t nx = 0, ny = 0, nz = 0;
  for (uint32_t i = 0; i < n; i++) {
    const double *a = p + 3 * i, *b = p + 3 * ((i + 1) % n);
    nx += (int64_t)((a[1] - b[1]) * (a[2] + b[2]));
    ny += (int64_t)((a[2] - b[2]) * (a[0] + b[0]));
    nz += (int64_t)((a[0] - b[0]) * (a[1] + b[1]));
  }
  if (nx == 0 && ny == 0 && nz == 0) return;
  for (uint32_t i = 1; i < n; i++) {
    int64_t dx = (int64_t)(p[3 * i] - p[0]), dy = (int64_t)(p[3 * i + 1] - p[1]),
            dz = (int64_t)(p[3 * i + 2] - p[2]);
    if ((__int128)dx * nx + (__int128)dy * ny + (__int128)dz * nz != 0)
      return; /* not planar */
  }
  int side = 0;
  for (uint32_t t = 0; t < r->num_triangles; t++) {
    const double *a = p + 3 * r->indices[3 * t], *b = p + 3 * r->indices[3 * t + 1],
                 *c = p + 3 * r->indices[3 * t + 2];
    int64_t ux = (int64_t)(b[0] - a[0]), uy = (int64_t)(b[1] - a[1]), uz = (int64_t)(b[2] - a[2]);
    int64_t vx = (int64_t)(c[0] - a[0]), vy = (int64_t)(c[1] - a[1]), vz = (int64_t)(c[2] - a[2]);
    int64_t cx = uy * vz - uz * vy, cy = uz * vx - ux * vz, cz = ux * vy - uy * vx;
    __int128 d = (__int128)cx * nx + (__int128)cy * ny + (__int128)cz * nz;
    int sd = (d > 0) - (d < 0);
    if (sd == 0 || (side != 0 && sd != side)) abort();
    side = sd;
  }
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
  if (size < 1 + 6 * 3) return 0;
  uint8_t mode = data[0];
  data++;
  size--;
  uint32_t n = (uint32_t)(size / 6u);
  if (n > MAXN) n = MAXN;
  static double pd[3 * MAXN];
  static float pf[3 * MAXN];
  for (uint32_t i = 0; i < 3u * n; i++) {
    int16_t v;
    memcpy(&v, data + 2u * i, 2);
    double x = (mode & 0x80) ? (double)v : (double)(v % 8);
    pd[i] = x;
    pf[i] = (float)x;
  }
  uint32_t flags = 0;
  if (mode & 1) flags |= TOBJ_TESS_FLAG_NO_DP;
  if ((mode & 6) == 6) flags |= TOBJ_TESS_FLAG_FORCE_FAN;
  uint32_t quality = (mode >> 4) & 3u;
  size_t ss = (mode & 8) ? tobj_tess_scratch_size(n)
              : quality   ? tobj_tess_scratch_size_quality(n)
                          : tobj_tess_scratch_size_dp(n);
  if (ss > sizeof g_scratch) return 0;

  tobj_tess_desc_d dd;
  memset(&dd, 0, sizeof dd);
  dd.points = pd;
  dd.n = n;
  dd.flags = flags;
  dd.out_indices = g_out;
  dd.out_cap = 3 * MAXN;
  dd.scratch = g_scratch;
  dd.scratch_size = ss;
  dd.quality = quality;
  dd.out_pair = g_pair;
  tobj_tess_result r;
  tobj_tess_polygon_d(&dd, &r);
  check(&r, n);
  if (quality && r.status == TOBJ_TESS_OK) {
    check_orient(pd, n, &r);
    /* QUAD: a pair shares its diagonal, and swapping it to the other
     * diagonal keeps every triangle facing the same way (convex quad) */
    int any = 0;
    for (uint32_t t = 0; t < r.num_triangles; t++) {
      if (!g_pair[t]) continue;
      uint32_t *a = r.indices + 3 * t, *b = a + 3;
      if (t + 1 >= r.num_triangles || g_pair[t + 1] || a[1] != b[2] || a[2] != b[1])
        abort();
      uint32_t x = a[0], A = a[1], y = b[0], B = a[2];
      a[0] = x; a[1] = A; a[2] = y;
      b[0] = y; b[1] = B; b[2] = x;
      any = 1;
      t++;
    }
    if (any) check_orient(pd, n, &r);
  }

  tobj_tess_desc_f df;
  memset(&df, 0, sizeof df);
  df.points = pf;
  df.n = n;
  df.flags = flags;
  df.out_indices = g_out;
  df.out_cap = 3 * MAXN;
  df.scratch = g_scratch;
  df.scratch_size = ss;
  df.quality = quality;
  tobj_tess_polygon_f(&df, &r);
  check(&r, n);
  return 0;
}
