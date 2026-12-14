/*
 * orient_dump.c -- prints tobj_orient_sign on adversarial inputs for
 * formal/tools/orientdiff.sh. With no argument, writes "<6 hex words>" lines
 * (the shared input); with "sign", reads them back and prints the C sign.
 */
#include "../src/tobj_tess.c"

#include <math.h>
#include <stdio.h>
#include <string.h>

static uint64_t rng = 0x2545F4914F6CDD1Dull;
static uint64_t next(void) {
  rng ^= rng << 13;
  rng ^= rng >> 7;
  rng ^= rng << 17;
  return rng;
}
static double unit(void) { return (double)(next() >> 11) / 9007199254740992.0; }
static double scale(void) { return ldexp(1.0, (int)(next() % 600) - 300); }
static uint64_t bits(double d) {
  uint64_t u;
  memcpy(&u, &d, 8);
  return u;
}
static double from(uint64_t u) {
  double d;
  memcpy(&d, &u, 8);
  return d;
}
static double nudge(double v, int k) {
  for (; k > 0; k--) v = nextafter(v, INFINITY);
  for (; k < 0; k++) v = nextafter(v, -INFINITY);
  return v;
}

static void emit(const double *p) {
  for (int i = 0; i < 6; i++)
    printf("%016llx%c", (unsigned long long)bits(p[i]), i == 5 ? '\n' : ' ');
}

int main(int argc, char **argv) {
  if (argc > 1 && strcmp(argv[1], "sign") == 0) {
    unsigned long long w[6];
    while (scanf("%llx %llx %llx %llx %llx %llx", &w[0], &w[1], &w[2], &w[3],
                 &w[4], &w[5]) == 6) {
      double a[2] = {from(w[0]), from(w[1])}, b[2] = {from(w[2]), from(w[3])},
             c[2] = {from(w[4]), from(w[5])};
      printf("%d\n", tobj_orient_sign(a, b, c));
    }
    return 0;
  }
  for (int i = 0; i < 20000; i++) {
    double s = scale(), p[6];
    for (int j = 0; j < 4; j++) p[j] = (unit() - 0.5) * s;
    int mode = i % 4;
    if (mode == 0) { /* random */
      p[4] = (unit() - 0.5) * s;
      p[5] = (unit() - 0.5) * s;
    } else { /* c on (or ulps off) the line ab */
      double t = mode == 1 ? 0.5 : (mode == 2 ? unit() : 1.0 + unit() * 1e3);
      p[4] = nudge(p[0] + t * (p[2] - p[0]), (int)(next() % 5) - 2);
      p[5] = nudge(p[1] + t * (p[3] - p[1]), (int)(next() % 5) - 2);
    }
    emit(p);
  }
  /* exact collinear lattice points at large offset */
  for (int i = 0; i < 2000; i++) {
    double o = ldexp(1.0, 40 + (int)(next() % 12)), k = (double)(next() % 1000);
    double p[6] = {o, o, o + k, o + 2 * k, o + 2 * k, o + 4 * k + (i & 1)};
    emit(p);
  }
  return 0;
}
