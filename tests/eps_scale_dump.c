/*
 * eps_scale_dump.c -- C side of the GAP 7 differential check for the ear-loop
 * `eps_scaled` computation.
 *
 * Mirrors tobj_tess.c:
 *   double eps_scaled = eps_a * (relax == 0 ? 1.0 : (relax == 1 ? 1e3 : 1e12));
 *
 * Reads lines "<eps_bits> <relax>" from stdin and prints "<eps_bits> <relax>
 * <result_bits>", the same format formal/EpsScaleDump.lean prints by running
 * the hand-written FlatC `epsScaleFunc` through the interpreter.
 *
 *   cc -std=c11 -I. tests/eps_scale_dump.c -lm -o eps_scale_dump
 */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

static double val(uint64_t u) {
  double d;
  memcpy(&d, &u, sizeof d);
  return d;
}
static uint64_t bits(double d) {
  uint64_t u;
  memcpy(&u, &d, sizeof u);
  return u;
}

int main(void) {
  uint64_t eb;
  unsigned long relax;
  while (scanf("%" SCNu64 " %lu", &eb, &relax) == 2) {
    double eps_a = val(eb);
    double eps_scaled =
        eps_a * (relax == 0 ? 1.0 : (relax == 1 ? 1e3 : 1e12));
    printf("%" PRIu64 " %lu %" PRIu64 "\n", eb, relax, bits(eps_scaled));
  }
  return 0;
}
