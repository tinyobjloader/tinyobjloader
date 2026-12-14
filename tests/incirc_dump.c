/*
 * incirc_dump.c -- prints tobj_incircle_sign on adversarial inputs for
 * formal/tools/incircdiff.sh. With no argument, writes "<8 hex words>" lines
 * (ax ay bx by cx cy dx dy); with "sign", reads them back and prints the C
 * sign. All coordinates lie where the C claims exactness ([2^-180, 2^180]).
 */
#include "../src/tobj_tess.c"

#include <math.h>
#include <stdio.h>
#include <string.h>

static uint64_t rng = 0x9E3779B97F4A7C15ull;
static uint64_t next(void) {
  rng ^= rng << 13;
  rng ^= rng >> 7;
  rng ^= rng << 17;
  return rng;
}
static double unit(void) { return (double)(next() >> 11) / 9007199254740992.0; }
static double scale(void) { return ldexp(1.0, (int)(next() % 240) - 120); }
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
  for (int i = 0; i < 8; i++)
    printf("%016llx%c", (unsigned long long)bits(p[i]), i == 7 ? '\n' : ' ');
}

int main(int argc, char **argv) {
  if (argc > 1 && strcmp(argv[1], "sign") == 0) {
    unsigned long long w[8];
    while (scanf("%llx %llx %llx %llx %llx %llx %llx %llx", &w[0], &w[1],
                 &w[2], &w[3], &w[4], &w[5], &w[6], &w[7]) == 8) {
      double a[2] = {from(w[0]), from(w[1])}, b[2] = {from(w[2]), from(w[3])},
             c[2] = {from(w[4]), from(w[5])}, d[2] = {from(w[6]), from(w[7])};
      printf("%d\n", tobj_incircle_sign(a, b, c, d));
    }
    return 0;
  }
  for (int e = -180; e <= 179; e += 359) {
    double s = ldexp(1.0, e);
    for (int k = -1; k <= 1; k++) {
      double p[8] = {0, 0, s, 0, s, s, 0, e < 0 ? nudge(s, k + 1) : nudge(s, k)};
      emit(p);
    }
  }
  for (int i = 0; i < 20000; i++) {
    double s = scale(), p[8];
    if (i % 2 == 0) { /* random */
      for (int j = 0; j < 8; j++) p[j] = (unit() - 0.5) * s;
    } else { /* four points on (or ulps off) one circle */
      double cx = (unit() - 0.5) * s, cy = (unit() - 0.5) * s, r = (0.1 + unit()) * s;
      for (int j = 0; j < 4; j++) {
        double t = 6.283185307179586 * unit();
        p[2 * j] = nudge(cx + r * cos(t), (int)(next() % 5) - 2);
        p[2 * j + 1] = nudge(cy + r * sin(t), (int)(next() % 5) - 2);
      }
    }
    emit(p);
  }
  /* exactly cocircular: rectangle corners at a large offset, and a lattice
   * point one unit inside or outside */
  for (int i = 0; i < 2000; i++) {
    double o = ldexp(1.0, 20 + (int)(next() % 20));
    double w = (double)(1 + next() % 1000), h = (double)(1 + next() % 1000);
    double p[8] = {o, o, o + w, o, o + w, o + h, o, o + h};
    if (i % 3 == 1) p[7] -= 1.0;
    if (i % 3 == 2) p[7] += 1.0;
    emit(p);
  }
  return 0;
}
