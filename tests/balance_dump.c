#include "../src/tobj_tess.c"

#include <stdio.h>

static void dump(uint32_t n) {
  double xy[2 * 257];
  uint32_t out[3 * 257];
  tobj_tess_work w = {0};
  w.p2d = xy;
  for (unsigned test = 0; test < 4; ++test) {
    for (uint32_t i = 0; i < n; ++i) {
      double x = i;
      xy[2 * i] = x;
      xy[2 * i + 1] = test & 1 ? -x * x : x * x;
    }
    uint32_t k = 0;
    tobj_tess_fan(n, out, &k);
    if (test < 2)
      tobj_tess_balance_f(&w, n, out, TOBJ_TESS_QUALITY_SHAPE);
    else
      tobj_tess_balance_d(&w, n, out, TOBJ_TESS_QUALITY_QUAD);
    for (uint32_t i = 0; i < k; ++i)
      printf("%u %u %u\n", out[3 * i], out[3 * i + 1], out[3 * i + 2]);
  }
}

int main(void) {
  for (uint32_t n = 6; n < 36; ++n) dump(n);
  const uint32_t sizes[] = {63, 64, 65, 127, 128, 129, 255, 256, 257};
  for (unsigned i = 0; i < sizeof sizes / sizeof sizes[0]; ++i) dump(sizes[i]);
  return 0;
}
