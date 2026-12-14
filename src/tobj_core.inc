/*
 * tobj_core.inc -- verified OBJ geometry core (offset-based, allocation-free).
 *
 * Included once from tiny_obj_c.c, after the line-index helpers. Every
 * function here is written in the MiniC subset translated by
 * formal/tools/c2lean.py:
 *   - the input is one byte block `buf`; cursors are size_t offsets into it
 *     (never interior pointers);
 *   - no allocation, no callbacks, no libc; output goes to caller arrays;
 *   - memory-writing calls appear in statement position only;
 *   - `x = x + 1` instead of `x++` on size_t.
 *
 * SPDX-License-Identifier: MIT
 */

/* Hard per-line limit (independent of tobj_core_limits): keeps every int
 * counter of the number scanners far from overflow. */
#define TOBJ_CORE_LINE_HARD_MAX (((size_t)1) << 30)

/* ----------------------------------------------------------------------- */
/* byte classes and cursor scanners                                        */
/* ----------------------------------------------------------------------- */

static bool tobj_core_sp(uint8_t c) { return c == 32 || c == 9; }
static bool tobj_core_dg(uint8_t c) { return c >= 48 && c <= 57; }

/* First offset >= p in [p, end) that is not a blank, or end. */
static size_t tobj_core_skip(const uint8_t *b, size_t p, size_t end) {
  while (p < end && tobj_core_sp(b[p])) p = p + 1;
  return p;
}

/* First offset >= p in [p, end) that is a blank, or end. */
static size_t tobj_core_tokend(const uint8_t *b, size_t p, size_t end) {
  while (p < end && !tobj_core_sp(b[p])) p = p + 1;
  return p;
}

/* Last offset e' <= e such that [p, e') has no trailing blank. */
static size_t tobj_core_rtrim(const uint8_t *b, size_t p, size_t e) {
  while (e > p && tobj_core_sp(b[e - 1])) e = e - 1;
  return e;
}

/* Exact keyword test: [p, e) equals w[0..wn). */
static bool tobj_core_kw(const uint8_t *b, size_t p, size_t e, const char *w,
                         size_t wn) {
  if (e - p != wn) return false;
  size_t i = 0;
  while (i < wn && b[p + i] == (uint8_t)w[i]) i = i + 1;
  return i == wn;
}

/* ASCII lower-case. */
static uint8_t tobj_core_lower(uint8_t c) {
  return (c >= 65 && c <= 90) ? (uint8_t)(c + 32) : c;
}

/* Case-insensitive prefix match of w[0..wn) (lower-case) at p. Returns
 * p + wn on a match, 0 otherwise (wn > 0, so a match is never 0). */
static size_t tobj_core_match_ci(const uint8_t *b, size_t p, size_t end,
                                 const char *w, size_t wn) {
  size_t i = 0;
  while (i < wn && p + i < end && tobj_core_lower(b[p + i]) == (uint8_t)w[i])
    i = i + 1;
  return i == wn ? p + wn : 0;
}

/* First offset >= p in [p, end) that is not a decimal digit, or end. */
static size_t tobj_core_digend(const uint8_t *b, size_t p, size_t end) {
  while (p < end && tobj_core_dg(b[p])) p = p + 1;
  return p;
}

/* Value of the digits [p, q), saturating at INT_MAX (legacy scan_int rule:
 * stop accumulating once the value reaches INT_MAX). */
static int64_t tobj_core_digval_sat(const uint8_t *b, size_t p, size_t q) {
  int64_t v = 0;
  while (p < q) {
    if (v < 2147483647) {
      v = v * 10 + (int64_t)(b[p] - 48);
      if (v > 2147483647) v = 2147483647;
    }
    p = p + 1;
  }
  return v;
}

/* Value of the exponent digits [p, q) (legacy rule: stop growing once the
 * value reaches 100000; the result is at most 999999). */
static int tobj_core_digval_exp(const uint8_t *b, size_t p, size_t q) {
  int e = 0;
  while (p < q) {
    if (e < 100000) e = e * 10 + (int)(b[p] - 48);
    p = p + 1;
  }
  return e;
}

/* m * 10^(q-p) + value of the digits [p, q), modulo 2^64. */
static uint64_t tobj_core_digval_u64(const uint8_t *b, size_t p, size_t q,
                                     uint64_t m) {
  while (p < q) {
    m = m * 10u + (uint64_t)(b[p] - 48);
    p = p + 1;
  }
  return m;
}

/* Signed decimal integer, saturating at INT_MAX magnitude. On success *pp
 * is advanced past the digits; on failure *pp is unchanged. */
static bool tobj_core_scan_int(const uint8_t *b, size_t *pp, size_t end,
                               int *out) {
  size_t p = tobj_core_skip(b, *pp, end);
  if (p >= end) return false;
  int neg = 0;
  if (b[p] == 43 || b[p] == 45) {
    if (b[p] == 45) neg = 1;
    p = p + 1;
  }
  size_t q = tobj_core_digend(b, p, end);
  if (q == p) return false;
  int64_t v = tobj_core_digval_sat(b, p, q);
  *out = neg ? (int)(-v) : (int)v;
  *pp = q;
  return true;
}

/* (double)m, correctly rounded (nearest, ties to even), built from the IEEE
 * bit pattern so that no integer->floating conversion is needed. */
/* 1 + index of the highest set bit of m (0 for m == 0). */
static size_t tobj_core_bitlen(uint64_t m) {
  size_t h = 64;
  while (h > 0 && ((m >> (h - 1)) & 1u) == 0) h = h - 1;
  return h;
}

/* m >> drop rounded to nearest, ties to even (drop >= 1). May return 2^53. */
static uint64_t tobj_core_round_shift(uint64_t m, size_t drop) {
  uint64_t q = m >> drop;
  uint64_t rem = m & ((((uint64_t)1) << drop) - 1u);
  uint64_t half = ((uint64_t)1) << (drop - 1);
  if (rem > half || (rem == half && (q & 1u) != 0)) q = q + 1u;
  return q;
}

/* IEEE-754 binary64 bit pattern of (double)m, round to nearest even. */
static uint64_t tobj_core_f64_bits(uint64_t m) {
  if (m == 0) return 0;
  size_t hl = tobj_core_bitlen(m);
  uint64_t h = hl - 1;
  uint64_t q;
  if (h <= 52) {
    q = m << (52 - h);
  } else {
    q = tobj_core_round_shift(m, h - 52);
  }
  if (q == (((uint64_t)1) << 53)) {
    q = q >> 1;
    h = h + 1;
  }
  return ((h + 1023) << 52) | (q & ((((uint64_t)1) << 52) - 1u));
}

/* (double)m without an integer->floating conversion. */
static double tobj_core_u64_to_double(uint64_t m) {
  double d = 0.0;
  uint64_t bits = tobj_core_f64_bits(m);
  tobj_memcpy(&d, &bits, 8);
  return d;
}

/* (int)x for 0 <= x < 2^31 from the bit pattern (truncation). */
static int tobj_core_trunc_bits(uint64_t bits) {
  uint64_t ex = (bits >> 52) & 2047u;
  if (ex < 1023) return 0;
  uint64_t m = (bits & ((((uint64_t)1) << 52) - 1u)) | (((uint64_t)1) << 52);
  return (int)(m >> (52 - (ex - 1023)));
}

static int tobj_core_trunc_int(double x) {
  uint64_t bits = 0;
  double xv = x; /* address-taken copy (parameters stay in registers) */
  tobj_memcpy(&bits, &xv, 8);
  int r = tobj_core_trunc_bits(bits);
  return r;
}

/* 10^k for 0 <= k <= 22. Every intermediate product is an exact double, so
 * this equals the legacy table tobj_pow10_tab[k] bit for bit. */
static double tobj_core_pow10(size_t k) {
  double p = 1.0;
  size_t i = 0;
  while (i < k) {
    p = p * 10.0;
    i = i + 1;
  }
  return p;
}

/* Legacy slow path: 10^e by binary powering, stopping early once the scale
 * is 0 or exceeds 1e308. */
static double tobj_core_pow10_big(size_t e) {
  double scale = 1.0;
  double base = 10.0;
  while (e != 0) {
    if ((e & 1u) != 0) scale = scale * base;
    base = base * base;
    e = e >> 1;
    if (scale == 0.0 || scale > 1e308) break;
  }
  return scale;
}

/* mant * 10^(neg ? -mag : mag); same algorithm (and result) as legacy
 * tobj_scale_pow10 with exp10 = +-mag (no signed arithmetic). */
static double tobj_core_scale_pow10(double mant, size_t mag, bool neg) {
  if (mag == 0) return mant;
  if (mag <= 22) {
    double t;
    t = tobj_core_pow10(mag);
    return neg ? mant / t : mant * t;
  }
  double scale;
  scale = tobj_core_pow10_big(mag);
  return neg ? mant / scale : mant * scale;
}

/* End of a case-insensitive "nan" at p, or 0. */
static size_t tobj_core_nan_end(const uint8_t *b, size_t p, size_t end) {
  if (p >= end) return 0;
  if (b[p] != 110 && b[p] != 78) return 0; /* n N */
  size_t q = tobj_core_match_ci(b, p, end, "nan", 3);
  return q;
}

/* End of a case-insensitive "infinity" or "inf" at p, or 0. */
static size_t tobj_core_inf_end(const uint8_t *b, size_t p, size_t end) {
  if (p >= end) return 0;
  if (b[p] != 105 && b[p] != 73) return 0; /* i I */
  size_t q = tobj_core_match_ci(b, p, end, "infinity", 8);
  if (q != 0) return q;
  size_t r = tobj_core_match_ci(b, p, end, "inf", 3);
  return r;
}

/* Start of the fraction digits: d + 1 after a '.', else d. */
static size_t tobj_core_frac_start(const uint8_t *b, size_t d, size_t end) {
  if (d >= end) return d;
  if (b[d] != 46) return d; /* . */
  return d + 1;
}

/* Exponent marker at d: position of the first exponent digit candidate
 * (after an optional sign), or 0 if b[d] is not 'e'/'E'. */
static size_t tobj_core_exp_start(const uint8_t *b, size_t d, size_t end) {
  if (d >= end) return 0;
  if (b[d] != 101 && b[d] != 69) return 0; /* e E */
  size_t q = d + 1;
  if (q < end && (b[q] == 43 || b[q] == 45)) return q + 1;
  return q;
}

/* Exponent marker at d followed by '-'. */
static bool tobj_core_exp_neg(const uint8_t *b, size_t d, size_t end) {
  if (d >= end) return false;
  if (b[d] != 101 && b[d] != 69) return false;
  if (d + 1 >= end) return false;
  return b[d + 1] == 45;
}

/* First 19 digits of [p, d1) . [f0, d2) as an integer (legacy rule). */
static uint64_t tobj_core_mantissa(const uint8_t *b, size_t p, size_t d1,
                                   size_t f0, size_t d2) {
  size_t nint = d1 - p;
  size_t nfrac = d2 - f0;
  size_t tint = nint < 19 ? nint : 19;
  size_t tfrac = nfrac < 19 - tint ? nfrac : 19 - tint;
  uint64_t m;
  m = tobj_core_digval_u64(b, p, p + tint, 0);
  m = tobj_core_digval_u64(b, f0, f0 + tfrac, m);
  return m;
}

/* Value of the exponent digits after the marker at d2 (0 if none). */
static size_t tobj_core_exp_val(const uint8_t *b, size_t d2, size_t end) {
  size_t q = tobj_core_exp_start(b, d2, end);
  if (q == 0) return 0;
  size_t qe = tobj_core_digend(b, q, end);
  if (qe == q) return 0;
  int e = tobj_core_digval_exp(b, q, qe);
  return (size_t)e;
}

/* End of the number: after the exponent digits if any, else d2. */
static size_t tobj_core_exp_end(const uint8_t *b, size_t d2, size_t end) {
  size_t q = tobj_core_exp_start(b, d2, end);
  if (q == 0) return d2;
  size_t qe = tobj_core_digend(b, q, end);
  if (qe == q) return d2;
  return qe;
}

/* Positive part of exp10: explicit positive exponent + dropped int digits. */
static size_t tobj_core_exp_pos(const uint8_t *b, size_t p, size_t d1,
                                size_t d2, size_t end) {
  size_t nint = d1 - p;
  size_t tint = nint < 19 ? nint : 19;
  size_t ev = tobj_core_exp_val(b, d2, end);
  bool en = tobj_core_exp_neg(b, d2, end);
  size_t epos = en ? 0 : ev;
  return epos + (nint - tint);
}

/* Negative part of exp10: explicit negative exponent + kept fraction digits. */
static size_t tobj_core_exp_negp(const uint8_t *b, size_t p, size_t d1,
                                 size_t f0, size_t d2, size_t end) {
  size_t nint = d1 - p;
  size_t nfrac = d2 - f0;
  size_t tint = nint < 19 ? nint : 19;
  size_t tfrac = nfrac < 19 - tint ? nfrac : 19 - tint;
  size_t ev = tobj_core_exp_val(b, d2, end);
  bool en = tobj_core_exp_neg(b, d2, end);
  size_t eneg = en ? ev : 0;
  return eneg + tfrac;
}

/* dm * 10^(pos - negp). */
static double tobj_core_scale_parts(double dm, size_t pos, size_t negp) {
  if (pos >= negp) {
    double r;
    r = tobj_core_scale_pow10(dm, pos - negp, false);
    return r;
  }
  double r;
  r = tobj_core_scale_pow10(dm, negp - pos, true);
  return r;
}

/* Numeric part at p (after the sign): digits, '.', exponent. */
static bool tobj_core_scan_num(const uint8_t *b, size_t p, size_t end, bool neg,
                               size_t *pp, double *out) {
  size_t d1 = tobj_core_digend(b, p, end);
  size_t f0 = tobj_core_frac_start(b, d1, end);
  size_t d2 = tobj_core_digend(b, f0, end);
  if (d1 == p && d2 == f0) return false; /* no digit */
  uint64_t mant = tobj_core_mantissa(b, p, d1, f0, d2);
  size_t pos = tobj_core_exp_pos(b, p, d1, d2, end);
  size_t negp = tobj_core_exp_negp(b, p, d1, f0, d2, end);
  size_t pend = tobj_core_exp_end(b, d2, end);
  double dm;
  dm = tobj_core_u64_to_double(mant);
  double value;
  value = tobj_core_scale_parts(dm, pos, negp);
  if (neg) {
    *out = -value;
  } else {
    *out = value;
  }
  *pp = pend;
  return true;
}

/* Decimal floating-point number. Same accepted syntax and value as the
 * legacy tobj_scan_double: nan -> 0, inf/infinity -> +-DBL_MAX, at most 19
 * significant digits, decimal exponent clamped at 100000. On failure *pp is
 * unchanged. */
#ifdef TOBJ_CORRECTLY_ROUNDED
/* Opt-in correctly rounded conversion (TOBJ_CORRECTLY_ROUNDED): the proved
 * bignum parser `tobj_parse_real_bits` (formal/Obj/Core/CrParseMain.lean:
 * `tobj_parse_real_bits_correct`, result = F64.ofRat of the decimal).  Inputs
 * it does not accept (more than 200 significant digits, or syntax it does not
 * cover) fall back to the default scanner, so the accepted syntax and the
 * cursor are unchanged. */
#include "tobj_read_real.inc"
static bool tobj_core_scan_num_cr(const uint8_t *b, size_t p, size_t end, bool neg,
                                  size_t *pp, double *out) {
  size_t pe = p;
  uint64_t bits = 0u;
  if (tobj_parse_real_bits(b, p, end, neg ? 1 : 0, &pe, &bits) == 1) {
    double d;
    tobj_memcpy(&d, &bits, 8);
    *out = d;
    *pp = pe;
    return true;
  }
  return tobj_core_scan_num(b, p, end, neg, pp, out);
}
#endif

static bool tobj_core_scan_double(const uint8_t *b, size_t *pp, size_t end,
                                  double *out) {
#ifdef TOBJ_SCAN_DOUBLE_OVERRIDE
  /* A hosted tool (e.g. lib/tess) supplies a precise scanner via
   * TOBJ_SCAN_DOUBLE_OVERRIDE (pointer-based, strtod precision). The verified
   * core's own scanner is offset-based and loses IEEE subnormals on the
   * 10^-k scale path, so honoring the override keeps such tools' round-trip
   * exact. The adapter converts offset <-> pointer. */
  {
    const char *sp = (const char *)b + *pp;
    const char *se = (const char *)b + end;
    double v;
    if (TOBJ_SCAN_DOUBLE_OVERRIDE(&sp, se, &v)) {
      *out = v;
      *pp = (size_t)(sp - (const char *)b);
      return true;
    }
    return false;
  }
#endif
  size_t p0 = tobj_core_skip(b, *pp, end);
  if (p0 >= end) return false;
  bool neg = b[p0] == 45;
  size_t p = (b[p0] == 43 || b[p0] == 45) ? p0 + 1 : p0;
  size_t qn = tobj_core_nan_end(b, p, end);
  if (qn != 0) {
    *out = 0.0;
    *pp = qn;
    return true;
  }
  size_t qi = tobj_core_inf_end(b, p, end);
  if (qi != 0) {
    if (neg) {
      *out = -DBL_MAX;
    } else {
      *out = DBL_MAX;
    }
    *pp = qi;
    return true;
  }
  bool ok;
#ifdef TOBJ_CORRECTLY_ROUNDED
  ok = tobj_core_scan_num_cr(b, p, end, neg, pp, out);
#else
  ok = tobj_core_scan_num(b, p, end, neg, pp, out);
#endif
  return ok;
}

/* Signed index token at *pp as (sign, magnitude saturated at INT_MAX); same
 * accepted syntax as tobj_core_scan_int. On failure nothing is written. */
static bool tobj_core_scan_idx(const uint8_t *b, size_t *pp, size_t end,
                               uint8_t *neg, uint64_t *mag) {
  size_t p0 = tobj_core_skip(b, *pp, end);
  if (p0 >= end) return false;
  uint8_t ng = b[p0] == 45 ? 1 : 0;
  size_t p = (b[p0] == 43 || b[p0] == 45) ? p0 + 1 : p0;
  size_t q = tobj_core_digend(b, p, end);
  if (q == p) return false;
  int64_t v = tobj_core_digval_sat(b, p, q);
  *neg = ng;
  *mag = (uint64_t)v;
  *pp = q;
  return true;
}

/* 1-based / negative-relative index -> 0-based (legacy fix_index on the value
 * (neg ? -mag : mag)); 0 and out-of-range negatives give -1 / false. */
static bool tobj_core_fix_index(uint8_t neg, uint64_t mag, size_t n, int *out) {
  if (mag == 0) {
    *out = -1;
    return false;
  }
  if (neg == 0) {
    *out = (int)(mag - 1);
    return true;
  }
  if (mag > n) {
    *out = -1;
    return false;
  }
  *out = (int)(n - mag);
  return true;
}

/* Optional index after a '/': returns the cursor after it (q if absent). */
static size_t tobj_core_corner_part(const uint8_t *b, size_t q, size_t e,
                                    size_t num, int *dst) {
  if (q >= e) return q;
  if (b[q] == 47) return q; /* '/' : empty field */
  size_t r = q;
  uint8_t ng = 0;
  uint64_t mag = 0;
  bool got;
  got = tobj_core_scan_idx(b, &r, e, &ng, &mag);
  if (!got) return q;
  bool ok;
  ok = tobj_core_fix_index(ng, mag, num, dst);
  (void)ok;
  return r;
}

/* "[/[vt][/vn]]" after the vertex index, starting at q. */
static void tobj_core_corner_tail(const uint8_t *b, size_t q, size_t e,
                                  size_t numvt, size_t numvn, tobj_index *out) {
  if (q >= e) return;
  if (b[q] != 47) return;
  size_t q1;
  q1 = tobj_core_corner_part(b, q + 1, e, numvt, &out->texcoord_index);
  if (q1 >= e) return;
  if (b[q1] != 47) return;
  size_t q2;
  q2 = tobj_core_corner_part(b, q1 + 1, e, numvn, &out->normal_index);
  (void)q2;
}

/* One corner token [p, e): "v[/[vt][/vn]]". Returns true iff the vertex
 * index was parsed and resolved. Writes all three fields of *out. */
static bool tobj_core_corner(const uint8_t *b, size_t p, size_t e, size_t numv,
                             size_t numvt, size_t numvn, tobj_index *out) {
  out->vertex_index = -1;
  out->normal_index = -1;
  out->texcoord_index = -1;
  size_t q = p;
  uint8_t ng = 0;
  uint64_t mag = 0;
  bool got;
  got = tobj_core_scan_idx(b, &q, e, &ng, &mag);
  if (!got) return false;
  bool ok;
  ok = tobj_core_fix_index(ng, mag, numv, &out->vertex_index);
  tobj_core_corner_tail(b, q, e, numvt, numvn, out);
  return ok;
}

/* ----------------------------------------------------------------------- */
/* parser state and record emission                                       */
/* ----------------------------------------------------------------------- */

typedef struct tobj_core_st {
  const uint8_t *buf;
  const tobj_core_limits *lim;
  tobj_core_rec *out; /* NULL: count only */
  size_t cap;         /* capacity of out (records) */
  size_t nrec;        /* records emitted so far */
  size_t nv, nvt, nvn; /* attribute counts (index resolution) */
  size_t nev;         /* material events so far */
  size_t line;        /* 1-based current line */
  size_t cur_ev1;     /* active usemtl event + 1, 0 = none */
  uint32_t cur_sg;    /* smoothing group */
  tobj_result err;
} tobj_core_st;

/* Append one record (written only when there is an output array with room). */
static void tobj_core_emit(tobj_core_st *st, const tobj_core_rec *r) {
  size_t k = st->nrec;
  if (st->out != NULL && k < st->cap)
    tobj_memcpy(&st->out[k], r, sizeof(tobj_core_rec));
  st->nrec = k + 1;
}

/* A fresh all-zero record of the given kind. */
static void tobj_core_rec_init(tobj_core_rec *r, uint32_t kind) {
  r->kind = kind;
  r->code = 0;
  r->i[0] = 0;
  r->i[1] = 0;
  r->i[2] = 0;
  r->pad = 0;
  r->u[0] = 0;
  r->u[1] = 0;
  r->u[2] = 0;
  r->d[0] = 0.0;
  r->d[1] = 0.0;
  r->d[2] = 0.0;
  r->d[3] = 0.0;
  r->d[4] = 0.0;
  r->d[5] = 0.0;
  r->d[6] = 0.0;
  r->d[7] = 0.0;
}

static void tobj_core_warn(tobj_core_st *st, uint32_t code) {
  tobj_core_rec r;
  tobj_core_rec_init(&r, TOBJ_CORE_R_W);
  r.code = code;
  r.u[0] = st->line;
  tobj_core_emit(st, &r);
}

/* ----------------------------------------------------------------------- */
/* directive handlers: (st, p, end) where p is just past the keyword       */
/* ----------------------------------------------------------------------- */

/* Up to n reals into r->d[at..at+n); returns how many were read. */
static int tobj_core_reals(const uint8_t *b, size_t *pp, size_t end,
                           tobj_core_rec *r, int at, int n) {
  int k = 0;
  while (k < n) {
    double d = 0.0;
    bool got;
    got = tobj_core_scan_double(b, pp, end, &d);
    if (!got) break;
    r->d[at + k] = d;
    k = k + 1;
  }
  return k;
}

static bool tobj_core_v(tobj_core_st *st, size_t p, size_t end) {
  tobj_core_rec r;
  tobj_core_rec_init(&r, TOBJ_CORE_R_V);
  size_t q = p;
  int n;
  n = tobj_core_reals(st->buf, &q, end, &r, 0, 8);
  if (n < 3) tobj_core_warn(st, TOBJ_CORE_W_FEW_V);
  if (st->nv >= st->lim->vertices) {
    st->err = TOBJ_ERR_LIMIT_EXCEEDED;
    return false;
  }
  /* nums[3..7] = d[3..7]; weight = nums[3] iff n == 4; color iff n >= 6 */
  r.code = (n == 4 ? TOBJ_CORE_VF_W : 0u) | (n >= 6 ? TOBJ_CORE_VF_C : 0u);
  tobj_core_emit(st, &r);
  st->nv = st->nv + 1;
  return true;
}

static void tobj_core_vt(tobj_core_st *st, size_t p, size_t end) {
  tobj_core_rec r;
  tobj_core_rec_init(&r, TOBJ_CORE_R_VT);
  size_t q = p;
  int n;
  n = tobj_core_reals(st->buf, &q, end, &r, 0, 2);
  (void)n;
  int w;
  w = tobj_core_reals(st->buf, &q, end, &r, 2, 1);
  r.code = w == 1 ? TOBJ_CORE_VF_W : 0u;
  tobj_core_emit(st, &r);
  st->nvt = st->nvt + 1;
}

/* vn: three independent attempts (a failed one does not stop the next). */
static void tobj_core_vn(tobj_core_st *st, size_t p, size_t end) {
  tobj_core_rec r;
  tobj_core_rec_init(&r, TOBJ_CORE_R_VN);
  size_t q = p;
  int a;
  a = tobj_core_reals(st->buf, &q, end, &r, 0, 1);
  a = tobj_core_reals(st->buf, &q, end, &r, 1, 1);
  a = tobj_core_reals(st->buf, &q, end, &r, 2, 1);
  (void)a;
  tobj_core_emit(st, &r);
  st->nvn = st->nvn + 1;
}

/* Number of blank-separated tokens in [p, end). */
static size_t tobj_core_ntok(const uint8_t *b, size_t p, size_t end) {
  size_t n = 0;
  size_t q = tobj_core_skip(b, p, end);
  while (q < end) {
    q = tobj_core_tokend(b, q, end);
    q = tobj_core_skip(b, q, end);
    n = n + 1;
  }
  return n;
}

/* One corner token [q, te): parse, warn on a bad vertex index, emit a corner
 * record of `kind` if `keep`; returns 1 iff the vertex index lies in [0, nv). */
static uint32_t tobj_core_corner_rec(tobj_core_st *st, size_t q, size_t te,
                                     uint32_t kind, bool keep) {
  tobj_core_rec r;
  tobj_core_rec_init(&r, kind);
  tobj_index ix;
  bool ok;
  ok = tobj_core_corner(st->buf, q, te, st->nv, st->nvt, st->nvn, &ix);
  if (!ok && ix.vertex_index < 0) tobj_core_warn(st, TOBJ_CORE_W_BAD_INDEX);
  r.i[0] = ix.vertex_index;
  r.i[1] = ix.normal_index;
  r.i[2] = ix.texcoord_index;
  if (keep) tobj_core_emit(st, &r);
  return (ix.vertex_index >= 0 && (size_t)ix.vertex_index < st->nv) ? 1u : 0u;
}

/* Corners of f/l/p; returns 1 iff every vertex index is in range. */
static uint32_t tobj_core_corners(tobj_core_st *st, size_t p, size_t end,
                                  uint32_t kind, bool keep) {
  uint32_t all = 1;
  size_t q = tobj_core_skip(st->buf, p, end);
  while (q < end) {
    size_t te = tobj_core_tokend(st->buf, q, end);
    uint32_t okv;
    okv = tobj_core_corner_rec(st, q, te, kind, keep);
    all = all & okv;
    q = tobj_core_skip(st->buf, te, end);
  }
  return all;
}

static bool tobj_core_f(tobj_core_st *st, size_t p, size_t end) {
  size_t n = tobj_core_ntok(st->buf, p, end);
  if (n > st->lim->arity) {
    st->err = TOBJ_ERR_LIMIT_EXCEEDED;
    return false;
  }
  bool keep = n >= 3;
  uint32_t all;
  all = tobj_core_corners(st, p, end, TOBJ_CORE_R_FC, keep);
  if (!keep) {
    tobj_core_warn(st, TOBJ_CORE_W_DEGEN_FACE);
    return true;
  }
  tobj_core_rec r;
  tobj_core_rec_init(&r, TOBJ_CORE_R_F);
  r.code = (uint32_t)n;
  r.i[0] = (int32_t)all;
  r.u[0] = st->cur_ev1;
  r.u[1] = st->cur_sg;
  r.u[2] = st->line;
  tobj_core_emit(st, &r);
  return true;
}

static bool tobj_core_l(tobj_core_st *st, size_t p, size_t end) {
  size_t n = tobj_core_ntok(st->buf, p, end);
  if (n > st->lim->arity) {
    st->err = TOBJ_ERR_LIMIT_EXCEEDED;
    return false;
  }
  bool keep = n >= 2;
  uint32_t all;
  all = tobj_core_corners(st, p, end, TOBJ_CORE_R_LC, keep);
  (void)all;
  if (!keep) {
    tobj_core_warn(st, TOBJ_CORE_W_DEGEN_LINE);
    return true;
  }
  tobj_core_rec r;
  tobj_core_rec_init(&r, TOBJ_CORE_R_L);
  r.code = (uint32_t)n;
  tobj_core_emit(st, &r);
  return true;
}

static void tobj_core_p(tobj_core_st *st, size_t p, size_t end) {
  uint32_t all;
  all = tobj_core_corners(st, p, end, TOBJ_CORE_R_PC, true);
  (void)all;
}

static void tobj_core_event(tobj_core_st *st, uint32_t kind, size_t p,
                            size_t e) {
  tobj_core_rec r;
  tobj_core_rec_init(&r, TOBJ_CORE_R_EV);
  r.code = kind;
  r.u[0] = p;
  r.u[1] = e - p;
  r.u[2] = st->line;
  tobj_core_emit(st, &r);
  st->nev = st->nev + 1;
  if (kind == TOBJ_CORE_EV_USEMTL) st->cur_ev1 = st->nev;
}

static void tobj_core_seg(tobj_core_st *st, size_t p, size_t e) {
  tobj_core_rec r;
  tobj_core_rec_init(&r, TOBJ_CORE_R_SEG);
  r.code = 1;
  r.u[0] = p;
  r.u[1] = e - p;
  r.u[2] = st->line;
  tobj_core_emit(st, &r);
}

/* `t` / `skel_*`: keep the whole line verbatim (offset + length). */
static void tobj_core_tagline(tobj_core_st *st, uint32_t kind, size_t p,
                              size_t e) {
  tobj_core_rec r;
  tobj_core_rec_init(&r, kind);
  r.code = 1;
  r.u[0] = p;
  r.u[1] = e - p;
  r.u[2] = st->line;
  tobj_core_emit(st, &r);
}

static void tobj_core_s(tobj_core_st *st, size_t p, size_t end) {
  size_t q = tobj_core_skip(st->buf, p, end);
  if (q >= end) return;
  size_t te = tobj_core_tokend(st->buf, q, end);
  if (tobj_core_kw(st->buf, q, te, "off", 3)) {
    st->cur_sg = 0;
    return;
  }
  size_t r = q;
  uint8_t ng = 0;
  uint64_t mag = 0;
  bool got;
  got = tobj_core_scan_idx(st->buf, &r, te, &ng, &mag);
  st->cur_sg = (got && ng == 0) ? (uint32_t)mag : 0u;
}

/* One joint/weight pair at *pp; false on a parse error (negative/huge joint). */
static bool tobj_core_jw(tobj_core_st *st, size_t *pp, size_t end) {
  tobj_core_rec r;
  tobj_core_rec_init(&r, TOBJ_CORE_R_JW);
  r.d[0] = -1.0;
  r.d[1] = -1.0;
  int n;
  n = tobj_core_reals(st->buf, pp, end, &r, 0, 1);
  n = tobj_core_reals(st->buf, pp, end, &r, 1, 1);
  (void)n;
  if (!(r.d[0] >= 0.0)) return false;
  if (r.d[0] > 2147483647.0) return false;
  int ji;
  ji = tobj_core_trunc_int(r.d[0]);
  r.i[0] = ji;
  tobj_core_emit(st, &r);
  return true;
}

/* vw <vertex_id> (<joint> <weight>)*  (tinyobj skin-weight extension) */
static bool tobj_core_vw(tobj_core_st *st, size_t p, size_t end) {
  size_t q = p;
  uint8_t ng = 0;
  uint64_t mag = 0;
  bool got;
  got = tobj_core_scan_idx(st->buf, &q, end, &ng, &mag);
  if (!got) {
    st->err = TOBJ_ERR_PARSE;
    return false;
  }
  uint32_t ngv = ng;   /* read before the loop: the jw calls reuse scratch */
  uint64_t magv = mag;
  size_t np = 0;
  q = tobj_core_skip(st->buf, q, end);
  while (q < end && st->buf[q] != 35) { /* stop at '#' */
    bool ok;
    ok = tobj_core_jw(st, &q, end);
    if (!ok) {
      st->err = TOBJ_ERR_PARSE;
      return false;
    }
    np = np + 1;
    q = tobj_core_skip(st->buf, q, end);
  }
  tobj_core_rec r;
  tobj_core_rec_init(&r, TOBJ_CORE_R_VW);
  r.code = ngv;
  r.u[0] = magv;
  r.u[1] = np;
  tobj_core_emit(st, &r);
  return true;
}

/* One logical line [p, end). */
/* Directive code of the keyword token [q, te) (0: unrecognized). */
static int tobj_core_kwcode(const uint8_t *b, size_t q, size_t te) {
  int k = 0;
  if (tobj_core_kw(b, q, te, "v", 1)) k = 1;
  else if (tobj_core_kw(b, q, te, "vn", 2)) k = 2;
  else if (tobj_core_kw(b, q, te, "vt", 2)) k = 3;
  else if (tobj_core_kw(b, q, te, "f", 1)) k = 4;
  else if (tobj_core_kw(b, q, te, "l", 1)) k = 5;
  else if (tobj_core_kw(b, q, te, "p", 1)) k = 6;
  else if (tobj_core_kw(b, q, te, "vw", 2)) k = 7;
  else if (tobj_core_kw(b, q, te, "g", 1) || tobj_core_kw(b, q, te, "o", 1)) k = 8;
  else if (tobj_core_kw(b, q, te, "s", 1)) k = 9;
  else if (tobj_core_kw(b, q, te, "usemtl", 6)) k = 10;
  else if (tobj_core_kw(b, q, te, "mtllib", 6)) k = 11;
  else if (tobj_core_kw(b, q, te, "t", 1)) k = 12;
  else if (tobj_core_kw(b, q, te, "skel_joint", 10)) k = 13;
  else if (tobj_core_kw(b, q, te, "skel_rest", 9)) k = 13;
  else if (tobj_core_kw(b, q, te, "skel_lib", 8)) k = 13;
  else if (tobj_core_kw(b, q, te, "skel_anim", 9)) k = 13;
  return k;
}

static bool tobj_core_line(tobj_core_st *st, size_t p, size_t end) {
  if (end - p > st->lim->line_bytes || end - p > TOBJ_CORE_LINE_HARD_MAX) {
    st->err = TOBJ_ERR_LIMIT_EXCEEDED;
    return false;
  }
  const uint8_t *b = st->buf;
  size_t q = tobj_core_skip(b, p, end);
  if (q >= end) return true;
  if (b[q] == 35) return true; /* # comment */
  size_t te = tobj_core_tokend(b, q, end);
  bool ok = true;
  int k = tobj_core_kwcode(b, q, te);
  if (k == 1) {
    ok = tobj_core_v(st, te, end);
  } else if (k == 2) {
    tobj_core_vn(st, te, end);
  } else if (k == 3) {
    tobj_core_vt(st, te, end);
  } else if (k == 4) {
    ok = tobj_core_f(st, te, end);
  } else if (k == 5) {
    ok = tobj_core_l(st, te, end);
  } else if (k == 6) {
    tobj_core_p(st, te, end);
  } else if (k == 7) {
    if (te < end) ok = tobj_core_vw(st, te, end); /* historic loader: needs a blank */
  } else if (k == 8) {
    size_t ns = tobj_core_skip(b, te, end);
    size_t ne = tobj_core_rtrim(b, ns, end);
    tobj_core_seg(st, ns, ne);
  } else if (k == 9) {
    tobj_core_s(st, te, end);
  } else if (k == 10) {
    size_t ns = tobj_core_skip(b, te, end);
    size_t ne = tobj_core_rtrim(b, ns, end);
    tobj_core_event(st, TOBJ_CORE_EV_USEMTL, ns, ne);
  } else if (k == 11) {
    tobj_core_event(st, TOBJ_CORE_EV_MTLLIB, te, end);
  } else if (k == 12) {
    /* `t`: keep the line verbatim, trimmed, from the first non-blank char */
    size_t ns = tobj_core_skip(b, q, end);
    size_t ne = tobj_core_rtrim(b, ns, end);
    tobj_core_tagline(st, TOBJ_CORE_R_T, ns, ne);
  } else if (k == 13) {
    /* skel_*: keep the line verbatim, trimmed */
    size_t ns = tobj_core_skip(b, q, end);
    size_t ne = tobj_core_rtrim(b, ns, end);
    tobj_core_tagline(st, TOBJ_CORE_R_SKEL, ns, ne);
  }
  return ok; /* unrecognized directives are skipped */
}

tobj_result tobj_core_parse_ex(const uint8_t *buf, size_t len,
                               const tobj_core_limits *lim, tobj_core_rec *out,
                               size_t cap, size_t *nrec, size_t *err_line,
                               const tobj_core_state *in, tobj_core_state *next) {
  if (!lim || !nrec || !err_line) return TOBJ_ERR_INVALID_ARG;
  if (!buf && len) return TOBJ_ERR_INVALID_ARG;
  tobj_core_st st;
  st.buf = buf;
  st.lim = lim;
  st.out = out;
  st.cap = out != NULL ? cap : 0;
  st.nrec = 0;
  st.nv = in ? in->nv : 0;
  st.nvt = in ? in->nvt : 0;
  st.nvn = in ? in->nvn : 0;
  st.nev = in ? in->nev : 0;
  st.line = in ? in->line : 0;
  st.cur_ev1 = in ? in->cur_ev1 : 0;
  st.cur_sg = in ? in->cur_sg : 0;
  st.err = TOBJ_OK;
  size_t i = st.line == 0 ? tobj_skip_bom(buf, len) : 0;
  bool ok = true;
  while (i < len && ok) {
    size_t e = tobj_next_eol(buf, i, len);
    st.line = st.line + 1;
    ok = tobj_core_line(&st, i, e);
    i = e >= len ? len : tobj_crlf_next(buf, e, len) + 1;
  }
  *nrec = st.nrec;
  *err_line = ok ? 0 : st.line; /* written once, after the loop */
  if (next) {
    next->nv = st.nv;
    next->nvt = st.nvt;
    next->nvn = st.nvn;
    next->nev = st.nev;
    next->line = st.line;
    next->cur_ev1 = st.cur_ev1;
    next->cur_sg = st.cur_sg;
  }
  if (!ok) return st.err;
  return TOBJ_OK;
}

tobj_result tobj_core_parse(const uint8_t *buf, size_t len,
                            const tobj_core_limits *lim, tobj_core_rec *out,
                            size_t cap, size_t *nrec, size_t *err_line) {
  return tobj_core_parse_ex(buf, len, lim, out, cap, nrec, err_line, NULL, NULL);
}

/* Records -> tessellator face inputs (verified glue, used by the loader):
 * per face-corner record the (vertex, normal, texcoord) index triple, per face
 * record its arity and whether all vertex indices were given, in record order. */
static void tobj_core_face_input(const tobj_core_rec *rec, size_t nrec, int *corners,
                                 uint32_t *arity, uint8_t *posok) {
  size_t ic = 0;
  size_t jf = 0;
  for (size_t k = 0; k < nrec; k = k + 1) {
    uint32_t kd = rec[k].kind;
    if (kd == TOBJ_CORE_R_FC) {
      corners[3 * ic + 0] = rec[k].i[0];
      corners[3 * ic + 1] = rec[k].i[1];
      corners[3 * ic + 2] = rec[k].i[2];
      ic = ic + 1;
    } else if (kd == TOBJ_CORE_R_F) {
      arity[jf] = rec[k].code;
      posok[jf] = (uint8_t)(rec[k].i[0] != 0 ? 1 : 0);
      jf = jf + 1;
    }
  }
}

/* Flat-buffered face-input entry point: forwards to the verified core. */
static void tobj_core_faces_flat(const tobj_core_rec *rec, size_t nrec,
                                 int *corners, uint32_t *arity, uint8_t *posok) {
  tobj_core_face_input(rec, nrec, corners, arity, posok);
}

/* Flat-buffered parse+faces entry point: composes two verified cores. */
