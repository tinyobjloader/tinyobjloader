/*
 * tobj_refine.c -- see tobj_refine.h. Hosted (malloc, libm).
 */
#include "tobj_refine.h"

#include <math.h>
#include <stdlib.h>
#include <string.h>

#include "tobj_tess.h"

#define REFINE_SMOOTH_PASSES 6
#define REFINE_EDGE_UNSPLIT (SIZE_MAX - 1u)

typedef struct {
  void *p;
  size_t n, cap, elem;
} rvec;

static int rv_reserve(rvec *v, size_t want) {
  if (want <= v->cap) return 1;
  size_t cap = v->cap ? v->cap : 64;
  while (cap < want) {
    if (cap > SIZE_MAX / 2 / v->elem) return 0;
    cap *= 2;
  }
  void *q = realloc(v->p, cap * v->elem);
  if (!q) return 0;
  v->p = q;
  v->cap = cap;
  return 1;
}

static int rv_push(rvec *v, const void *x, size_t k) {
  if (!rv_reserve(v, v->n + k)) return 0;
  memcpy((char *)v->p + v->n * v->elem, x, k * v->elem);
  v->n += k;
  return 1;
}

tobj_refine_options tobj_refine_default_options(void) {
  tobj_refine_options o;
  memset(&o, 0, sizeof o);
  o.objective = TOBJ_REFINE_EQUAL_AREA;
  o.fallback_quality = TOBJ_TESS_QUALITY_SHAPE;
  o.split_boundary = 1;
  return o;
}

void tobj_refine_mesh_free(tobj_refine_mesh *m) {
  if (!m) return;
  free(m->positions);
  free(m->normals);
  free(m->texcoords);
  free(m->indices);
  free(m->material_ids);
  free(m->shape_ids);
  free(m->source_faces);
  memset(m, 0, sizeof *m);
}

/* Per-face triangle mesh in the face's plane frame. Triangles are
 * counterclockwise; tn[3t+i] is the slot 3u+j of the twin of edge
 * v[i] -> v[i+1], or -1 on the face boundary (never flipped). */
typedef struct {
  double *xy;
  int nv;
  int *tv, *tn;
  int nt;
  int *stk;
} fmesh;

typedef struct {
  rvec pos, nrm, uv, idx, mat, shp, src;
  /* per-face scratch */
  rvec ring, p3, xy, tv, tn, stk, ini, scratch, cand, keys, vtri, acc, cmap;
  rvec ring2, cs2;
  /* boundary split cache: open addressing on (lo << 32 | hi) + 1 */
  uint64_t *ekey;
  size_t *estart; /* first new position (in lo -> hi order) */
  size_t ecap, ecount;
} refine_state;

/* First position index of the k - 1 points splitting edge (a, b) into k
 * equal parts, in min -> max index order; created once per edge, from the
 * endpoints alone, so faces sharing the edge share its points. SIZE_MAX on
 * allocation failure. A zero count records a shared boundary split veto. */
static size_t edge_points(refine_state *st, uint32_t a, uint32_t b, uint32_t k) {
  uint32_t lo = a < b ? a : b, hi = a < b ? b : a;
  uint64_t key = (((uint64_t)lo << 32) | hi) + 1u;
  if (2u * (st->ecount + 1u) > st->ecap) {
    size_t nc = st->ecap ? 2u * st->ecap : 1024u;
    uint64_t *nk = (uint64_t *)calloc(nc, sizeof *nk);
    size_t *ns = (size_t *)malloc(nc * sizeof *ns);
    if (!nk || !ns) {
      free(nk);
      free(ns);
      return SIZE_MAX;
    }
    for (size_t i = 0; i < st->ecap; i++) {
      if (!st->ekey[i]) continue;
      size_t j = (size_t)(st->ekey[i] * 0x9E3779B97F4A7C15ull) & (nc - 1u);
      while (nk[j]) j = (j + 1u) & (nc - 1u);
      nk[j] = st->ekey[i];
      ns[j] = st->estart[i];
    }
    free(st->ekey);
    free(st->estart);
    st->ekey = nk;
    st->estart = ns;
    st->ecap = nc;
  }
  size_t j = (size_t)(key * 0x9E3779B97F4A7C15ull) & (st->ecap - 1u);
  while (st->ekey[j]) {
    if (st->ekey[j] == key) return st->estart[j];
    j = (j + 1u) & (st->ecap - 1u);
  }
  size_t start = k ? st->pos.n / 3u : REFINE_EDGE_UNSPLIT;
  const double *pl = (const double *)st->pos.p + 3u * (size_t)lo,
               *ph = (const double *)st->pos.p + 3u * (size_t)hi;
  double a0[3] = {pl[0], pl[1], pl[2]}, d[3] = {ph[0] - pl[0], ph[1] - pl[1], ph[2] - pl[2]};
  for (uint32_t i = 1; i < k; i++) {
    double s = (double)i / (double)k;
    double q[3] = {a0[0] + s * d[0], a0[1] + s * d[1], a0[2] + s * d[2]};
    if (!rv_push(&st->pos, q, 3)) return SIZE_MAX;
  }
  st->ekey[j] = key;
  st->estart[j] = start;
  st->ecount++;
  return start;
}

static uint32_t split_count(const double *a, const double *b, double h) {
  double dx = b[0] - a[0], dy = b[1] - a[1], dz = b[2] - a[2];
  double r = sqrt(dx * dx + dy * dy + dz * dz) / h + 0.5;
  return !(r >= 1.0) ? 1u : r > 4096.0 ? 4096u : (uint32_t)r;
}

static int emit_tri(refine_state *st, tobj_index a, tobj_index b, tobj_index c,
                    int mat, uint32_t shape, size_t face) {
  tobj_index t[3] = {a, b, c};
  return rv_push(&st->idx, t, 3) && rv_push(&st->mat, &mat, 1) &&
         rv_push(&st->shp, &shape, 1) && rv_push(&st->src, &face, 1);
}

/* Corners-only triangulation into st->ini; its count, or 0 when tobj_tess
 * fails (or, if need_ok, reports anything but OK). */
static uint32_t corners_only(refine_state *st, const double *p, uint32_t n,
                             uint32_t quality, int need_ok) {
  uint32_t nt = n - 2u;
  size_t ss = tobj_tess_scratch_size_quality(n);
  if (!rv_reserve(&st->ini, 3u * (size_t)nt) || !rv_reserve(&st->scratch, ss))
    return 0;
  tobj_tess_desc_d d;
  memset(&d, 0, sizeof d);
  d.points = p;
  d.n = n;
  d.out_indices = (uint32_t *)st->ini.p;
  d.out_cap = 3u * nt;
  d.scratch = st->scratch.p;
  d.scratch_size = ss;
  d.quality = quality;
  tobj_tess_result r;
  tobj_tess_polygon_d(&d, &r);
  if (r.status == TOBJ_TESS_INVALID || r.status == TOBJ_TESS_OOM) return 0;
  if (need_ok && r.status != TOBJ_TESS_OK) return 0;
  return nt;
}

static const double *XY(const fmesh *m, int v) { return m->xy + 2 * v; }

static void link_slot(fmesh *m, int slot, int other) {
  m->tn[slot] = other;
  if (other >= 0) m->tn[other] = slot;
}

/* Flip edge i of t: (A,B,X) + (B,A,Y) -> (A,Y,X) + (Y,B,X). */
static int flip(fmesh *m, int t, int i) {
  int h = m->tn[3 * t + i], u = h / 3, j = h % 3;
  int A = m->tv[3 * t + i], B = m->tv[3 * t + (i + 1) % 3],
      X = m->tv[3 * t + (i + 2) % 3], Y = m->tv[3 * u + (j + 2) % 3];
  int nAY = m->tn[3 * u + (j + 1) % 3], nYB = m->tn[3 * u + (j + 2) % 3];
  int nBX = m->tn[3 * t + (i + 1) % 3], nXA = m->tn[3 * t + (i + 2) % 3];
  m->tv[3 * t] = A;
  m->tv[3 * t + 1] = Y;
  m->tv[3 * t + 2] = X;
  m->tv[3 * u] = Y;
  m->tv[3 * u + 1] = B;
  m->tv[3 * u + 2] = X;
  link_slot(m, 3 * t, nAY);
  link_slot(m, 3 * t + 2, nXA);
  link_slot(m, 3 * u, nYB);
  link_slot(m, 3 * u + 1, nBX);
  link_slot(m, 3 * t + 1, 3 * u + 2);
  return u;
}

static int should_flip(const fmesh *m, int t, int i) {
  int h = m->tn[3 * t + i];
  if (h < 0) return 0;
  int u = h / 3, j = h % 3;
  const double *A = XY(m, m->tv[3 * t + i]), *B = XY(m, m->tv[3 * t + (i + 1) % 3]),
               *X = XY(m, m->tv[3 * t + (i + 2) % 3]),
               *Y = XY(m, m->tv[3 * u + (j + 2) % 3]);
  return tobj_tess_incircle2d(A, B, X, Y) > 0 && tobj_tess_orient2d(A, Y, X) > 0 &&
         tobj_tess_orient2d(Y, B, X) > 0;
}

/* Lawson flipping from the ns slots on the stack (capacity 12 * nt). */
static void lawson(fmesh *m, int ns) {
  long budget = 64L * m->nt + 1024L;
  while (ns > 0 && budget-- > 0) {
    int s = m->stk[--ns], t = s / 3, i = s % 3;
    if (!should_flip(m, t, i)) continue;
    int u = flip(m, t, i);
    if (ns + 4 > 12 * m->nt) continue;
    m->stk[ns++] = 3 * t;
    m->stk[ns++] = 3 * t + 2;
    m->stk[ns++] = 3 * u;
    m->stk[ns++] = 3 * u + 1;
  }
}

/* Triangle strictly containing p (from a walk from t, else a scan), or -1
 * when p is outside or on an edge. */
static int locate(const fmesh *m, int t, const double *p) {
  for (int step = 0; t >= 0 && step < 3 * m->nt + 16; step++) {
    int moved = 0, zero = 0;
    for (int i = 0; i < 3 && !moved; i++) {
      int o = tobj_tess_orient2d(XY(m, m->tv[3 * t + i]),
                                 XY(m, m->tv[3 * t + (i + 1) % 3]), p);
      if (o < 0) {
        int h = m->tn[3 * t + i];
        if (h < 0) return -1;
        t = h / 3;
        moved = 1;
      } else if (o == 0) {
        zero = 1;
      }
    }
    if (!moved) return zero ? -1 : t;
  }
  for (t = 0; t < m->nt; t++) {
    int pos = 1;
    for (int i = 0; i < 3 && pos; i++)
      pos = tobj_tess_orient2d(XY(m, m->tv[3 * t + i]),
                               XY(m, m->tv[3 * t + (i + 1) % 3]), p) > 0;
    if (pos) return t;
  }
  return -1;
}

static void insert(fmesh *m, int t, int v) {
  int a = m->tv[3 * t], b = m->tv[3 * t + 1], c = m->tv[3 * t + 2];
  int nab = m->tn[3 * t], nbc = m->tn[3 * t + 1], nca = m->tn[3 * t + 2];
  int t1 = m->nt, t2 = m->nt + 1;
  m->nt += 2;
  m->tv[3 * t + 2] = v;
  m->tv[3 * t1] = b;
  m->tv[3 * t1 + 1] = c;
  m->tv[3 * t1 + 2] = v;
  m->tv[3 * t2] = c;
  m->tv[3 * t2 + 1] = a;
  m->tv[3 * t2 + 2] = v;
  link_slot(m, 3 * t, nab);
  link_slot(m, 3 * t1, nbc);
  link_slot(m, 3 * t2, nca);
  link_slot(m, 3 * t + 1, 3 * t1 + 2);
  link_slot(m, 3 * t1 + 1, 3 * t2 + 2);
  link_slot(m, 3 * t2 + 1, 3 * t + 2);
  m->stk[0] = 3 * t;
  m->stk[1] = 3 * t1;
  m->stk[2] = 3 * t2;
  lawson(m, 3);
}

static int key_cmp(const void *x, const void *y) {
  uint64_t a = *(const uint64_t *)x, b = *(const uint64_t *)y;
  return a < b ? -1 : a > b;
}

/* Twin links of the corners-only triangulation; 0 if an edge is shared by
 * more than two triangles, -1 out of memory. */
static int build_links(refine_state *st, fmesh *m) {
  if (!rv_reserve(&st->keys, 2u * 3u * (size_t)m->nt)) return -1;
  uint64_t *k = (uint64_t *)st->keys.p;
  int nk = 3 * m->nt;
  for (int s = 0; s < nk; s++) {
    uint32_t a = (uint32_t)m->tv[s], b = (uint32_t)m->tv[s / 3 * 3 + (s % 3 + 1) % 3];
    uint32_t lo = a < b ? a : b, hi = a < b ? b : a;
    k[2 * s] = ((uint64_t)lo << 32) | hi;
    k[2 * s + 1] = (uint64_t)s;
    m->tn[s] = -1;
  }
  qsort(k, (size_t)nk, 2 * sizeof(uint64_t), key_cmp);
  for (int s = 0; s + 1 < nk; s++) {
    if (k[2 * s] != k[2 * s + 2]) continue;
    if (s + 2 < nk && k[2 * s] == k[2 * s + 4]) return 0;
    link_slot(m, (int)k[2 * s + 1], (int)k[2 * s + 3]);
    s++;
  }
  return 1;
}

/* One smoothing pass over the new vertices (index >= first): each moves to
 * its star's area centroid (EQUAL_AREA) or neighbour mean (SHAPE), halving
 * the step up to twice when a triangle would turn over; then Lawson flips. */
static int smooth(refine_state *st, fmesh *m, int first, int objective) {
  if (!rv_reserve(&st->vtri, (size_t)m->nv) || !rv_reserve(&st->acc, 3u * (size_t)m->nv))
    return -1;
  int *vtri = (int *)st->vtri.p;
  double *acc = (double *)st->acc.p;
  memset(acc, 0, 3u * (size_t)m->nv * sizeof(double));
  for (int t = 0; t < m->nt; t++) {
    const double *a = XY(m, m->tv[3 * t]), *b = XY(m, m->tv[3 * t + 1]),
                 *c = XY(m, m->tv[3 * t + 2]);
    double ar = 0.5 * ((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]));
    for (int i = 0; i < 3; i++) {
      int v = m->tv[3 * t + i];
      vtri[v] = 3 * t + i;
      if (v < first) continue;
      if (objective == TOBJ_REFINE_SHAPE) {
        const double *x = XY(m, m->tv[3 * t + (i + 1) % 3]);
        acc[3 * v] += x[0];
        acc[3 * v + 1] += x[1];
        acc[3 * v + 2] += 1.0;
      } else {
        acc[3 * v] += ar * (a[0] + b[0] + c[0]) / 3.0;
        acc[3 * v + 1] += ar * (a[1] + b[1] + c[1]) / 3.0;
        acc[3 * v + 2] += ar;
      }
    }
  }
  for (int v = first; v < m->nv; v++) {
    if (!(acc[3 * v + 2] > 0.0)) continue;
    double *p = m->xy + 2 * v, old[2] = {p[0], p[1]};
    double to[2] = {acc[3 * v] / acc[3 * v + 2], acc[3 * v + 1] / acc[3 * v + 2]};
    for (int tries = 0; tries < 3; tries++) {
      p[0] = to[0];
      p[1] = to[1];
      int ok = 1, s = vtri[v], guard = 0;
      do {
        int t = s / 3;
        if (tobj_tess_orient2d(XY(m, m->tv[3 * t]), XY(m, m->tv[3 * t + 1]),
                               XY(m, m->tv[3 * t + 2])) <= 0)
          ok = 0;
        int h = m->tn[3 * t + (s % 3 + 2) % 3];
        if (h < 0) {
          ok = 0;
          break;
        }
        s = h; /* the twin runs v -> prev: v sits at its slot */
      } while (ok && s != vtri[v] && ++guard < m->nt);
      if (ok) break;
      p[0] = old[0];
      p[1] = old[1];
      to[0] = 0.5 * (to[0] + old[0]);
      to[1] = 0.5 * (to[1] + old[1]);
    }
  }
  int ns = 0;
  for (int s = 0; s < 3 * m->nt; s++)
    if (m->tn[s] > s) m->stk[ns++] = s;
  lawson(m, ns);
  return 0;
}

static double seg_dist2(const double *p, const double *a, const double *b) {
  double dx = b[0] - a[0], dy = b[1] - a[1], l = dx * dx + dy * dy;
  double s = l > 0.0 ? ((p[0] - a[0]) * dx + (p[1] - a[1]) * dy) / l : 0.0;
  s = s < 0.0 ? 0.0 : s > 1.0 ? 1.0 : s;
  double ex = a[0] + s * dx - p[0], ey = a[1] + s * dy - p[1];
  return ex * ex + ey * ey;
}

/* Barycentric weights of q in the corners-only triangulation (frame xy,
 * stride 2): the triangle where q is most inside. */
static void bary(const double *xy, const uint32_t *tri, uint32_t nt, const double *q,
                 uint32_t abc[3], double w[3]) {
  double best = -INFINITY;
  abc[0] = tri[0];
  abc[1] = tri[1];
  abc[2] = tri[2];
  w[0] = w[1] = w[2] = 1.0 / 3.0;
  for (uint32_t t = 0; t < nt; t++) {
    const double *a = xy + 2 * tri[3 * t], *b = xy + 2 * tri[3 * t + 1],
                 *c = xy + 2 * tri[3 * t + 2];
    double d = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
    if (d == 0.0) continue;
    double l1 = ((b[0] - q[0]) * (c[1] - q[1]) - (b[1] - q[1]) * (c[0] - q[0])) / d;
    double l2 = ((c[0] - q[0]) * (a[1] - q[1]) - (c[1] - q[1]) * (a[0] - q[0])) / d;
    double l3 = 1.0 - l1 - l2;
    double mn = l1 < l2 ? (l1 < l3 ? l1 : l3) : (l2 < l3 ? l2 : l3);
    if (mn > best) {
      best = mn;
      abc[0] = tri[3 * t];
      abc[1] = tri[3 * t + 1];
      abc[2] = tri[3 * t + 2];
      w[0] = l1;
      w[1] = l2;
      w[2] = l3;
    }
  }
}

/* Refine one face; 1 done, 0 not refined (caller emits corners only; *small
 * set when the face is valid but no lattice point fits), -1 out of memory. */
static int refine_face(refine_state *st, const tobj_scene_d *sc,
                       const tobj_refine_options *o, double target,
                       const tobj_index *cs, uint32_t n, const double *p,
                       const double nrm[3], int mat, uint32_t shape, size_t face,
                       size_t *added_out, int *small) {
  *small = 0;
  double nl = sqrt(nrm[0] * nrm[0] + nrm[1] * nrm[1] + nrm[2] * nrm[2]);
  if (!(nl > 0.0)) return 0;
  double nz[3] = {nrm[0] / nl, nrm[1] / nl, nrm[2] / nl};
  double ux[3];
  if (fabs(nz[0]) < 0.9) {
    ux[0] = 0.0, ux[1] = nz[2], ux[2] = -nz[1];
  } else {
    ux[0] = -nz[2], ux[1] = 0.0, ux[2] = nz[0];
  }
  double ul = sqrt(ux[0] * ux[0] + ux[1] * ux[1] + ux[2] * ux[2]);
  for (int j = 0; j < 3; j++) ux[j] /= ul;
  double vy[3] = {nz[1] * ux[2] - nz[2] * ux[1], nz[2] * ux[0] - nz[0] * ux[2],
                  nz[0] * ux[1] - nz[1] * ux[0]};

  /* frame coordinates, as z = 0 points for tobj_tess */
  if (!rv_reserve(&st->p3, 3u * (size_t)n)) return -1;
  double *pf = (double *)st->p3.p;
  double minx = INFINITY, maxx = -INFINITY, miny = INFINITY, maxy = -INFINITY;
  for (uint32_t k = 0; k < n; k++) {
    const double *q = p + 3 * k;
    double d[3] = {q[0] - p[0], q[1] - p[1], q[2] - p[2]};
    pf[3 * k] = d[0] * ux[0] + d[1] * ux[1] + d[2] * ux[2];
    pf[3 * k + 1] = d[0] * vy[0] + d[1] * vy[1] + d[2] * vy[2];
    pf[3 * k + 2] = 0.0;
    if (pf[3 * k] < minx) minx = pf[3 * k];
    if (pf[3 * k] > maxx) maxx = pf[3 * k];
    if (pf[3 * k + 1] < miny) miny = pf[3 * k + 1];
    if (pf[3 * k + 1] > maxy) maxy = pf[3 * k + 1];
  }
  uint32_t ct = corners_only(st, pf, n, TOBJ_TESS_QUALITY_SHAPE, 1);
  if (ct == 0) return 0;

  /* lattice candidates: inside the box, at least h/2 from the boundary */
  double h = sqrt(target) * sqrt(4.0 / 1.7320508075688772), rh = 0.8660254037844386 * h;
  double cx = 0.5 * (minx + maxx), cy = 0.5 * (miny + maxy);
  size_t maxv = o->max_vertices_per_face ? o->max_vertices_per_face : 10000u;
  if (maxv <= n || n >= (uint32_t)(INT32_MAX / 16)) return 0;
  if (maxv > (size_t)(INT32_MAX / 16)) maxv = (size_t)(INT32_MAX / 16);
  double nx = (maxx - minx) / (2.0 * h);
  double ny = (maxy - miny) / (2.0 * rh);
  /* Bound box probes, including points rejected by the boundary test. */
  double budget = 64.0 * (double)(maxv - n);
  if (!(nx >= 0.0 && ny >= 0.0 && nx < INT32_MAX / 4 && ny < INT32_MAX / 4 &&
        (2.0 * nx + 5.0) * (2.0 * ny + 5.0) <= budget))
    return 0;
  long ni = (long)nx + 2, nj = (long)ny + 2;
  st->cand.n = 0;
  for (long j = -nj; j <= nj && st->cand.n / 2 < maxv - n; j++)
    for (long i = -ni; i <= ni && st->cand.n / 2 < maxv - n; i++) {
      double q[2] = {cx + ((double)i + ((j & 1) ? 0.5 : 0.0)) * h, cy + (double)j * rh};
      if (q[0] < minx || q[0] > maxx || q[1] < miny || q[1] > maxy) continue;
      int far = 1;
      for (uint32_t k = 0; k < n && far; k++)
        far = seg_dist2(q, pf + 3 * k, pf + 3 * ((k + 1) % n)) >= 0.25 * h * h;
      if (!far) continue;
      if (!rv_push(&st->cand, q, 2)) return -1;
    }
  size_t nc = st->cand.n / 2;
  if (nc == 0) {
    *small = 1;
    return 0;
  }
  size_t nvmax = n + nc, ntmax = 2u * nvmax;
  if (nvmax > (size_t)(INT32_MAX / 16)) return 0;
  if (!rv_reserve(&st->xy, 2u * nvmax) || !rv_reserve(&st->tv, 3u * ntmax) ||
      !rv_reserve(&st->tn, 3u * ntmax) || !rv_reserve(&st->stk, 12u * ntmax) ||
      !rv_reserve(&st->cmap, nvmax))
    return -1;
  fmesh m;
  m.xy = (double *)st->xy.p;
  m.nv = (int)n;
  m.tv = (int *)st->tv.p;
  m.tn = (int *)st->tn.p;
  m.stk = (int *)st->stk.p;
  m.nt = (int)ct;
  for (uint32_t k = 0; k < n; k++) {
    m.xy[2 * k] = pf[3 * k];
    m.xy[2 * k + 1] = pf[3 * k + 1];
  }
  const uint32_t *ini = (const uint32_t *)st->ini.p;
  for (uint32_t s = 0; s < 3u * ct; s++) m.tv[s] = (int)ini[s];
  int bl = build_links(st, &m);
  if (bl < 0) return -1;
  if (bl == 0) return 0;
  for (int t = 0; t < m.nt; t++)
    if (tobj_tess_orient2d(XY(&m, m.tv[3 * t]), XY(&m, m.tv[3 * t + 1]),
                           XY(&m, m.tv[3 * t + 2])) <= 0)
      return 0;

  const double *cand = (const double *)st->cand.p;
  int last = 0;
  for (size_t c = 0; c < nc; c++) {
    int t = locate(&m, last, cand + 2 * c);
    if (t < 0) continue;
    m.xy[2 * m.nv] = cand[2 * c];
    m.xy[2 * m.nv + 1] = cand[2 * c + 1];
    insert(&m, t, m.nv);
    m.nv++;
    last = t;
  }
  if (m.nv == (int)n) {
    *small = 1;
    return 0;
  }
  for (int pass = 0; pass < REFINE_SMOOTH_PASSES; pass++)
    if (smooth(st, &m, (int)n, o->objective) < 0) return -1;

  /* new vertices and attributes, interpolated in the corners-only mesh */
  int have_n = 1, have_t = 1;
  for (uint32_t k = 0; k < n; k++) {
    if (cs[k].normal_index < 0) have_n = 0;
    if (cs[k].texcoord_index < 0) have_t = 0;
  }
  (void)sc;
  const double *sn = (const double *)st->nrm.p, *suv = (const double *)st->uv.p;
  tobj_index *map = (tobj_index *)st->cmap.p;
  for (uint32_t k = 0; k < n; k++) map[k] = cs[k];
  for (int v = (int)n; v < m.nv; v++) {
    uint32_t abc[3];
    double w[3];
    bary(m.xy, ini, ct, XY(&m, v), abc, w);
    tobj_index ix = {-1, -1, -1};
    double q[3] = {0, 0, 0};
    for (int k = 0; k < 3; k++)
      for (int j = 0; j < 3; j++) q[j] += w[k] * p[3 * abc[k] + j];
    ix.vertex_index = (int)(st->pos.n / 3u);
    if (!rv_push(&st->pos, q, 3)) return -1;
    if (have_n) {
      double vn[3] = {0, 0, 0};
      for (int k = 0; k < 3; k++)
        for (int j = 0; j < 3; j++)
          vn[j] += w[k] * sn[3 * (size_t)cs[abc[k]].normal_index + j];
      double l = sqrt(vn[0] * vn[0] + vn[1] * vn[1] + vn[2] * vn[2]);
      if (l > 0.0)
        for (int j = 0; j < 3; j++) vn[j] /= l;
      ix.normal_index = (int)(st->nrm.n / 3u);
      if (!rv_push(&st->nrm, vn, 3)) return -1;
      sn = (const double *)st->nrm.p;
    }
    if (have_t) {
      double vt[2] = {0, 0};
      for (int k = 0; k < 3; k++)
        for (int j = 0; j < 2; j++)
          vt[j] += w[k] * suv[2 * (size_t)cs[abc[k]].texcoord_index + j];
      ix.texcoord_index = (int)(st->uv.n / 2u);
      if (!rv_push(&st->uv, vt, 2)) return -1;
      suv = (const double *)st->uv.p;
    }
    map[v] = ix;
  }
  for (int t = 0; t < m.nt; t++)
    if (!emit_tri(st, map[m.tv[3 * t]], map[m.tv[3 * t + 1]], map[m.tv[3 * t + 2]], mat,
                  shape, face))
      return -1;
  *added_out = (size_t)(m.nv - (int)n);
  return 1;
}

static void newell(const double *p, uint32_t n, double out[3]) {
  out[0] = out[1] = out[2] = 0.0;
  for (uint32_t i = 0; i < n; i++) {
    const double *a = p + 3 * i, *b = p + 3 * ((i + 1) % n);
    out[0] += (a[1] - b[1]) * (a[2] + b[2]);
    out[1] += (a[2] - b[2]) * (a[0] + b[0]);
    out[2] += (a[0] - b[0]) * (a[1] + b[1]);
  }
}

int tobj_refine_scene_d(const tobj_scene_d *sc, const tobj_refine_options *opt,
                        tobj_refine_mesh *out, tobj_refine_report *report) {
  tobj_refine_report rep_local;
  tobj_refine_report *rep = report ? report : &rep_local;
  memset(rep, 0, sizeof *rep);
  if (!out) return -1;
  memset(out, 0, sizeof *out);
  if (!sc || !opt) return -1;
  double target = opt->target_area;
  if (!(target > 0.0) && opt->target_edge > 0.0)
    target = 0.4330127018922193 * opt->target_edge * opt->target_edge;
  if (!(target > 0.0) || !isfinite(target)) return -1;

  refine_state st;
  memset(&st, 0, sizeof st);
  st.pos.elem = st.nrm.elem = st.uv.elem = st.ring.elem = st.p3.elem = st.xy.elem =
      st.cand.elem = st.acc.elem = sizeof(double);
  st.idx.elem = st.cmap.elem = st.cs2.elem = sizeof(tobj_index);
  st.ring2.elem = sizeof(double);
  st.mat.elem = st.tv.elem = st.tn.elem = st.stk.elem = st.vtri.elem = sizeof(int);
  st.shp.elem = st.ini.elem = sizeof(uint32_t);
  st.src.elem = sizeof(size_t);
  st.keys.elem = sizeof(uint64_t);
  st.scratch.elem = 1;
  int rc = -1;
  size_t npos = sc->attrib.vertices.count, nnrm = sc->attrib.normals.count,
         nuv = sc->attrib.texcoords.count;
  if ((npos && !rv_push(&st.pos, sc->attrib.vertices.ptr, npos)) ||
      (nnrm && !rv_push(&st.nrm, sc->attrib.normals.ptr, nnrm)) ||
      (nuv && !rv_push(&st.uv, sc->attrib.texcoords.ptr, nuv)))
    goto done;
  size_t nverts = npos / 3u;

  double h = sqrt(target) * sqrt(4.0 / 1.7320508075688772);
  size_t maxv = opt->max_vertices_per_face ? opt->max_vertices_per_face : 10000u;
  if (opt->split_boundary) {
    const double *positions = sc->attrib.vertices.ptr;
    for (size_t s = 0; s < sc->num_shapes; s++) {
      const tobj_mesh_d *m = &sc->shapes[s].mesh;
      size_t off = 0;
      for (size_t f = 0; f < m->num_faces; f++) {
        uint32_t n = m->num_face_vertices[f];
        const tobj_index *cs = m->indices + off;
        off += n;
        if (n < 3) continue;
        size_t room = maxv > n ? maxv - n : 0;
        int fits = 1;
        for (uint32_t k = 0; k < n && fits; k++) {
          int a = cs[k].vertex_index, b = cs[(k + 1) % n].vertex_index;
          if (a < 0 || b < 0 || (size_t)a >= nverts || (size_t)b >= nverts) continue;
          size_t extra = split_count(positions + 3u * (size_t)a,
                                     positions + 3u * (size_t)b, h) - 1u;
          if (extra > room) fits = 0;
          else room -= extra;
        }
        if (fits) continue;
        /* An over-budget face vetoes splits on its boundary for every incident face. */
        for (uint32_t k = 0; k < n; k++) {
          int a = cs[k].vertex_index, b = cs[(k + 1) % n].vertex_index;
          if (a < 0 || b < 0 || (size_t)a >= nverts || (size_t)b >= nverts || a == b) continue;
          if (edge_points(&st, (uint32_t)a, (uint32_t)b, 0) == SIZE_MAX) goto done;
        }
      }
    }
  }

  for (size_t s = 0; s < sc->num_shapes; s++) {
    const tobj_mesh_d *m = &sc->shapes[s].mesh;
    size_t off = 0;
    for (size_t f = 0; f < m->num_faces; f++) {
      uint32_t n = m->num_face_vertices[f];
      const tobj_index *cs = m->indices + off;
      off += n;
      int mat = m->material_ids ? m->material_ids[f] : -1;
      rep->faces++;
      if (n < 3) continue;
      if (!rv_reserve(&st.ring, 3u * (size_t)n)) goto done;
      double *p = (double *)st.ring.p;
      int ok = 1;
      for (uint32_t k = 0; k < n && ok; k++) {
        int vi = cs[k].vertex_index;
        if (vi < 0 || (size_t)vi >= nverts) {
          ok = 0;
          break;
        }
        for (int j = 0; j < 3; j++) {
          p[3 * k + j] = sc->attrib.vertices.ptr[3 * (size_t)vi + j];
          if (!isfinite(p[3 * k + j])) ok = 0;
        }
      }
      if (ok && opt->split_boundary) {
        st.ring2.n = 0;
        st.cs2.n = 0;
        for (uint32_t k = 0; k < n; k++) {
          const tobj_index *a = &cs[k], *b = &cs[(k + 1) % n];
          if (!rv_push(&st.ring2, p + 3 * k, 3) || !rv_push(&st.cs2, a, 1)) goto done;
          uint32_t kk = split_count(p + 3 * k, p + 3 * ((k + 1) % n), h);
          if (kk < 2 || a->vertex_index == b->vertex_index) continue;
          size_t e0 = edge_points(&st, (uint32_t)a->vertex_index, (uint32_t)b->vertex_index, kk);
          if (e0 == SIZE_MAX) goto done;
          if (e0 == REFINE_EDGE_UNSPLIT) continue;
          int fwd = a->vertex_index < b->vertex_index;
          for (uint32_t i = 1; i < kk; i++) {
            size_t pi = e0 + (fwd ? i - 1u : kk - 1u - i);
            double s = (double)i / (double)kk;
            tobj_index ix = {(int)pi, -1, -1};
            if (a->normal_index >= 0 && b->normal_index >= 0) {
              const double *na = (const double *)st.nrm.p + 3u * (size_t)a->normal_index,
                           *nb = (const double *)st.nrm.p + 3u * (size_t)b->normal_index;
              double v[3];
              for (int j = 0; j < 3; j++) v[j] = na[j] + s * (nb[j] - na[j]);
              double l = sqrt(v[0] * v[0] + v[1] * v[1] + v[2] * v[2]);
              if (l > 0.0)
                for (int j = 0; j < 3; j++) v[j] /= l;
              ix.normal_index = (int)(st.nrm.n / 3u);
              if (!rv_push(&st.nrm, v, 3)) goto done;
            }
            if (a->texcoord_index >= 0 && b->texcoord_index >= 0) {
              const double *ta = (const double *)st.uv.p + 2u * (size_t)a->texcoord_index,
                           *tb = (const double *)st.uv.p + 2u * (size_t)b->texcoord_index;
              double v[2] = {ta[0] + s * (tb[0] - ta[0]), ta[1] + s * (tb[1] - ta[1])};
              ix.texcoord_index = (int)(st.uv.n / 2u);
              if (!rv_push(&st.uv, v, 2)) goto done;
            }
            if (!rv_push(&st.ring2, (const double *)st.pos.p + 3u * pi, 3) ||
                !rv_push(&st.cs2, &ix, 1))
              goto done;
          }
        }
        if (st.cs2.n > UINT32_MAX) goto done;
        n = (uint32_t)st.cs2.n;
        cs = (const tobj_index *)st.cs2.p;
        p = (double *)st.ring2.p;
      }
      double nrm[3] = {0, 0, 0};
      if (ok) newell(p, n, nrm);
      double area = 0.5 * sqrt(nrm[0] * nrm[0] + nrm[1] * nrm[1] + nrm[2] * nrm[2]);
      int r = 0, small = 1;
      size_t added = 0;
      if (ok && area > target) {
        r = refine_face(&st, sc, opt, target, cs, n, p, nrm, mat, (uint32_t)s, f, &added,
                        &small);
        if (r < 0) goto done;
      }
      if (r == 1) {
        rep->refined++;
        (void)added;
        continue;
      }
      if (small && ok) rep->small++;
      else rep->fallback++;
      uint32_t nt = ok ? corners_only(&st, p, n, opt->fallback_quality, 0) : 0;
      if (nt == 0) { /* invalid corners or coordinates: fan, as the loader */
        for (uint32_t t = 0; t + 2 < n; t++)
          if (!emit_tri(&st, cs[0], cs[t + 1], cs[t + 2], mat, (uint32_t)s, f)) goto done;
        continue;
      }
      const uint32_t *tri = (const uint32_t *)st.ini.p;
      for (uint32_t t = 0; t < nt; t++)
        if (!emit_tri(&st, cs[tri[3 * t]], cs[tri[3 * t + 1]], cs[tri[3 * t + 2]], mat,
                      (uint32_t)s, f))
          goto done;
    }
  }
  rep->vertices_added = st.pos.n / 3u - nverts;
  out->positions = (double *)st.pos.p;
  out->num_positions = st.pos.n / 3u;
  out->normals = (double *)st.nrm.p;
  out->num_normals = st.nrm.n / 3u;
  out->texcoords = (double *)st.uv.p;
  out->num_texcoords = st.uv.n / 2u;
  out->indices = (tobj_index *)st.idx.p;
  out->num_triangles = st.idx.n / 3u;
  out->material_ids = (int *)st.mat.p;
  out->shape_ids = (uint32_t *)st.shp.p;
  out->source_faces = (size_t *)st.src.p;
  st.pos.p = st.nrm.p = st.uv.p = st.idx.p = st.mat.p = st.shp.p = st.src.p = NULL;
  rc = 0;
done : {
  rvec *all[] = {&st.pos, &st.nrm, &st.uv,  &st.idx,     &st.mat,  &st.shp,  &st.src,
                 &st.ring, &st.p3, &st.xy,  &st.tv,      &st.tn,   &st.stk,  &st.ini,
                 &st.scratch, &st.cand, &st.keys, &st.vtri, &st.acc, &st.cmap,
                 &st.ring2, &st.cs2};
  for (size_t i = 0; i < sizeof all / sizeof all[0]; i++) free(all[i]->p);
  free(st.ekey);
  free(st.estart);
}
  return rc;
}
