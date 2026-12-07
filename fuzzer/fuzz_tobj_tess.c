/*
 * fuzz_tobj_tess.c -- libFuzzer harness for tobj_tess on raw rings.
 *
 * Input: byte 0 selects flags and scratch mode; the rest is read as int16
 * coordinate triples (a small lattice, so collinear, coincident, touching
 * and self-intersecting rings are common). Checks the contract: n-2
 * triangles, indices < n, distinct corners, never INVALID/OOM for finite
 * input, for float and double, with and without DP scratch.
 *
 * Build (libFuzzer):
 *   clang -std=c11 -g -O1 -fsanitize=address,undefined,fuzzer \
 *     -I.. -o fuzz_tobj_tess fuzz_tobj_tess.c ../tobj_tess.c
 */
#include "tobj_tess.h"

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 256u

static unsigned char g_scratch[1 << 18];
static uint32_t g_out[3 * MAXN];

static void check(const tobj_tess_result *r, uint32_t n) {
  if (r->status == TOBJ_TESS_INVALID || r->status == TOBJ_TESS_OOM) abort();
  if (r->num_triangles != n - 2u) abort();
  for (uint32_t t = 0; t < r->num_triangles; t++) {
    uint32_t a = g_out[3 * t], b = g_out[3 * t + 1], c = g_out[3 * t + 2];
    if (a >= n || b >= n || c >= n || a == b || b == c || a == c) abort();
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
  size_t ss = (mode & 8) ? tobj_tess_scratch_size(n) : tobj_tess_scratch_size_dp(n);

  tobj_tess_desc_d dd;
  memset(&dd, 0, sizeof dd);
  dd.points = pd;
  dd.n = n;
  dd.flags = flags;
  dd.out_indices = g_out;
  dd.out_cap = 3 * MAXN;
  dd.scratch = g_scratch;
  dd.scratch_size = ss;
  tobj_tess_result r;
  tobj_tess_polygon_d(&dd, &r);
  check(&r, n);

  tobj_tess_desc_f df;
  memset(&df, 0, sizeof df);
  df.points = pf;
  df.n = n;
  df.flags = flags;
  df.out_indices = g_out;
  df.out_cap = 3 * MAXN;
  df.scratch = g_scratch;
  df.scratch_size = ss;
  tobj_tess_polygon_f(&df, &r);
  check(&r, n);
  return 0;
}
