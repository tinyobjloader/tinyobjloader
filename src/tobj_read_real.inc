/*
 * Correctly rounded decimal -> binary64 conversion (opt-in parser, "M2b").
 *
 * libc-free and allocation-free; reuses the proved fixed-capacity bignum of
 * tobj_write_real.inc (2048 bits).  The result is the binary64 value nearest
 * to the exact decimal (ties to even), i.e. `F64.ofRat` of the decimal in the
 * Lean model, for inputs with at most TOBJ_CR_MAX_DIGITS significant digits;
 * longer inputs are rejected (status -1) instead of being approximated.
 *
 * Accepted syntax (after the optional sign handled by the caller):
 *   digits [ '.' digits ] [ ('e'|'E') ['+'|'-'] digits ]   (>= 1 mantissa digit)
 * The decimal exponent is clamped to +-100000 (any clamped value is far outside
 * the binary64 range, so the result is unaffected).
 *
 * Algorithm: value = N / D with N = M * 10^max(e,0), D = 10^max(-e,0).
 * Choose s with q = floor(N * 2^s / D) in [2^53, 2^54) (or s = 1075 on the
 * subnormal grid), round q's low bit half-to-even using the remainder, and
 * assemble bits = ((53 - s + 1022) << 52) + m, where m includes the hidden
 * bit (a rounding carry or a subnormal promotes the exponent naturally).
 */
#ifndef TOBJ_READ_REAL_INC
#define TOBJ_READ_REAL_INC

#include "tobj_write_real.inc"

#define TOBJ_CR_MAX_DIGITS 200

/* Number of significant bits of a (0 for zero). */
static int tobj_bn_bitlen(const tobj_bn *a) {
  int top = a->n * 32 - 1;
  while (top >= 0 && ((a->d[top / 32] >> (top % 32)) & 1u) == 0u) top--;
  return top + 1;
}

/* a += v (v < 2^32).  Returns 0 on capacity overflow. */
static int tobj_bn_add_small(tobj_bn *a, uint32_t v) {
  uint64_t carry = (uint64_t)v;
  for (int i = 0; i < a->n; i++) {
    uint64_t s = (uint64_t)a->d[i] + carry;
    a->d[i] = (uint32_t)(s & 0xFFFFFFFFu);
    carry = s >> 32;
  }
  if (carry != 0u) {
    if (a->n >= TOBJ_BN_LIMBS) return 0;
    a->d[a->n] = (uint32_t)carry;
    a->n++;
  }
  return 1;
}

/* The low 64 bits of a. */
static uint64_t tobj_bn_low64(const tobj_bn *a) {
  uint64_t lo = (uint64_t)a->d[0];
  uint64_t hi = a->n > 1 ? (uint64_t)a->d[1] : 0u;
  return lo | (hi << 32);
}

/* q = floor(N * 2^s / D) and whether the remainder is nonzero. */
static int tobj_cr_quot(const tobj_bn *N, const tobj_bn *D, int s, uint64_t *q,
                        int *sticky) {
  tobj_bn a, b, qq, rr;
  int ok;
  tobj_bn_copy(&a, N);
  tobj_bn_copy(&b, D);
  if (s >= 0) {
    ok = tobj_bn_shl(&a, s);
  } else {
    ok = tobj_bn_shl(&b, -s);
  }
  if (!ok) return 0;
  tobj_bn_divmod(&qq, &rr, &a, &b);
  *q = tobj_bn_low64(&qq);
  *sticky = tobj_bn_is_zero(&rr) ? 0 : 1;
  return 1;
}

/* One mantissa digit: the new significant-digit count, or -1 when the input
 * has too many significant digits.  Leading zeros leave M unchanged. */
static int tobj_cr_digit(tobj_bn *M, int nd, uint32_t dgt) {
  int ok;
  if (nd > 0 || dgt != 0u) {
    if (nd >= TOBJ_CR_MAX_DIGITS) return -1;
    ok = tobj_bn_mul_small(M, 10u);
    if (!ok) return -1;
    for (uint32_t t = 0; t < dgt; t = t + 1u) tobj_bn_add1(M); /* M += dgt (M < 10^200) */
    return nd + 1;
  }
  return nd;
}

/* Round q (in [2^53, 2^54), or the subnormal grid at s = 1075) half to even
 * and assemble the magnitude bits ((53 - s + 1022) << 52) + m, saturated to
 * infinity. */
static uint64_t tobj_cr_pack(int s, uint64_t qv, int st) {
  uint64_t m = qv >> 1;
  uint64_t mag;
  if ((qv & 1u) != 0u && (st != 0 || (m & 1u) != 0u)) m = m + 1;
  mag = ((uint64_t)(53 - s + 1022) << 52) + m; /* 0 <= 53 - s + 1022 < 4096 */
  if (mag >= 0x7FF0000000000000u) mag = 0x7FF0000000000000u; /* overflow -> inf */
  return mag;
}

/* Magnitude bits of the nonzero decimal M * 10^e10 (M consumed), or
 * UINT64_MAX on an internal capacity failure (impossible in range). */
static uint64_t tobj_cr_convert(tobj_bn *M, long e10) {
  tobj_bn D;
  uint64_t qv = 0u;
  int st = 0;
  int ok;
  int s;
  tobj_bn_set_u64(&D, 1u);
  if (e10 >= 0) {
    ok = tobj_bn_mul_pow10(M, (int)e10);
  } else {
    ok = tobj_bn_mul_pow10(&D, (int)(-e10));
  }
  if (!ok) return 0xFFFFFFFFFFFFFFFFu;
  s = 54 - (tobj_bn_bitlen(M) - tobj_bn_bitlen(&D));
  if (s > 1075) s = 1075;
  ok = tobj_cr_quot(M, &D, s, &qv, &st);
  if (!ok) return 0xFFFFFFFFFFFFFFFFu;
  if (qv >= 0x40000000000000u) { /* >= 2^54: one bit too many */
    s = s - 1;
    ok = tobj_cr_quot(M, &D, s, &qv, &st);
    if (!ok) return 0xFFFFFFFFFFFFFFFFu;
  } else if (qv < 0x20000000000000u && s < 1075) { /* < 2^53 */
    s = s + 1;
    ok = tobj_cr_quot(M, &D, s, &qv, &st);
    if (!ok) return 0xFFFFFFFFFFFFFFFFu;
  }
  return tobj_cr_pack(s, qv, st);
}

/* Parse the unsigned decimal at b[p, end).  Returns 1 and sets *pend and
 * *bits (sign bit from neg) on success, 0 on a syntax error (nothing read),
 * -1 if the input has more than TOBJ_CR_MAX_DIGITS significant digits. */
static int tobj_parse_real_bits(const uint8_t *b, size_t p, size_t end, int neg,
                                size_t *pend, uint64_t *bits) {
  tobj_bn M;
  size_t q = p;
  int nd = 0;      /* significant digits accumulated */
  int nmant = 0;   /* mantissa digits seen */
  long e10 = 0;
  uint64_t sign = neg ? 0x8000000000000000u : 0u;
  uint64_t mag;

  tobj_bn_zero(&M);
  while (q < end && b[q] >= 48 && b[q] <= 57) {
    nmant = nmant + 1;
    nd = tobj_cr_digit(&M, nd, (uint32_t)(b[q] - 48));
    if (nd < 0) return -1;
    q = q + 1;
  }
  if (q < end && b[q] == 46) {
    q = q + 1;
    while (q < end && b[q] >= 48 && b[q] <= 57) {
      nmant = nmant + 1;
      nd = tobj_cr_digit(&M, nd, (uint32_t)(b[q] - 48));
      if (nd < 0) return -1;
      e10 = e10 - 1;
      q = q + 1;
    }
  }
  if (nmant == 0) return 0;
  if (q < end && (b[q] == 101 || b[q] == 69)) {
    size_t r = q + 1;
    int eneg = 0;
    long ev = 0;
    if (r < end && (b[r] == 43 || b[r] == 45)) {
      eneg = b[r] == 45 ? 1 : 0;
      r = r + 1;
    }
    if (r < end && b[r] >= 48 && b[r] <= 57) {
      while (r < end && b[r] >= 48 && b[r] <= 57) {
        if (ev < 100000) ev = ev * 10 + (long)(b[r] - 48);
        r = r + 1;
      }
      if (ev > 100000) ev = 100000;
      e10 = eneg ? e10 - ev : e10 + ev;
      q = r;
    }
  }
  *pend = q;
  if (nd == 0) {
    *bits = sign;
    return 1;
  }
  /* value >= 10^(nd - 1 + e10) > DBL_MAX  -> infinity */
  if (e10 + nd - 1 >= 309) {
    *bits = sign | 0x7FF0000000000000u;
    return 1;
  }
  /* value < 10^(nd + e10) <= 10^-324 < 2^-1075  -> zero */
  if (e10 + nd <= -324) {
    *bits = sign;
    return 1;
  }
  mag = tobj_cr_convert(&M, e10);
  if (mag == 0xFFFFFFFFFFFFFFFFu) return -1;
  *bits = sign | mag;
  return 1;
}

#endif
