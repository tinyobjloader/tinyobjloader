/*
 * tess_fixtures.c -- regression fixtures for tobj_tess.
 *
 * Usage: tess_fixtures FILE.obj...   (run from tests/)
 *
 * Each face is loaded untriangulated with the C11 loader and tessellated
 * directly. Directives in the .obj (comments, so other loaders ignore them):
 *   # tess-default: expect=ok|degenerate|any check=valid|count [fan]
 *   # tess: ...          same keys, for the next `f` line only
 * Checks for every face: n-2 triangles, indices in range, distinct corners,
 * and, for n <= 1024, identical output with and without the z-order index
 * (NO_DP both).
 * `check=valid` (planar faces in a z = const plane) adds, all exact:
 *   - every triangle has the polygon's orientation and nonzero area;
 *   - the triangles' signed areas sum exactly to the polygon's;
 *   - no two triangle edges cross properly (touching is allowed, so
 *     keyhole faces with doubled bridge edges pass).
 * `fan` requires the output to be the fan from corner 0.
 *
 * Includes tobj_tess.c for its exact predicates and expansion arithmetic.
 */
#include "../src/tobj_tess.c"
#include "tiny_obj_c.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { EXPECT_ANY, EXPECT_OK, EXPECT_DEGEN };
enum { CHECK_COUNT, CHECK_VALID };

typedef struct {
  int expect;
  int check;
  int fan;
} face_spec;

static int g_fail;
static const char *g_file;
static size_t g_face;

#define FAIL(...)                                               \
  do {                                                          \
    fprintf(stderr, "%s: face %zu: ", g_file, g_face);          \
    fprintf(stderr, __VA_ARGS__);                               \
    fputc('\n', stderr);                                        \
    g_fail++;                                                   \
  } while (0)

static void parse_spec(const char *s, face_spec *sp) {
  if (strstr(s, "expect=ok")) sp->expect = EXPECT_OK;
  if (strstr(s, "expect=degenerate")) sp->expect = EXPECT_DEGEN;
  if (strstr(s, "expect=any")) sp->expect = EXPECT_ANY;
  if (strstr(s, "check=valid")) sp->check = CHECK_VALID;
  if (strstr(s, "check=count")) sp->check = CHECK_COUNT;
  sp->fan = strstr(s, " fan") != NULL;
}

/* Per-face specs in `f` line order, read from the file text. */
static face_spec *read_specs(const char *path, size_t *count) {
  FILE *fp = fopen(path, "rb");
  if (!fp) return NULL;
  size_t cap = 64, n = 0;
  face_spec *v = malloc(cap * sizeof *v);
  face_spec def = {EXPECT_ANY, CHECK_COUNT, 0}, pend;
  int have_pend = 0;
  char line[4096];
  while (fgets(line, sizeof line, fp)) {
    if (!strncmp(line, "# tess-default:", 15)) {
      parse_spec(line + 15, &def);
    } else if (!strncmp(line, "# tess:", 7)) {
      pend = def;
      pend.fan = 0;
      parse_spec(line + 7, &pend);
      have_pend = 1;
    } else if (line[0] == 'f' && (line[1] == ' ' || line[1] == '\t')) {
      if (n == cap) v = realloc(v, (cap *= 2) * sizeof *v);
      v[n++] = have_pend ? pend : def;
      have_pend = 0;
    }
    /* long `f` lines span several fgets chunks; only the first counts */
    while (!strchr(line, '\n') && fgets(line, sizeof line, fp)) {
    }
  }
  fclose(fp);
  *count = n;
  return v;
}

/* ---- exact checks ------------------------------------------------------ */

static double *g_e;
static uint32_t g_ecap;

static void e_reserve(uint32_t m) {
  if (m + 8u > g_ecap) {
    g_ecap = 2u * (m + 8u);
    g_e = realloc(g_e, g_ecap * sizeof(double));
  }
}

/* e += sign * cross(a, b) */
static void e_cross(uint32_t *m, const double *a, const double *b, double s) {
  e_reserve(*m + 4u);
  tobj_grow_prod(g_e, m, s * a[0], b[1]);
  tobj_grow_prod(g_e, m, -s * a[1], b[0]);
}

static int e_sign(uint32_t m) {
  if (m == 0) return 0;
  return (g_e[m - 1] > 0.0) - (g_e[m - 1] < 0.0);
}

static int proper_cross(const double *a, const double *b, const double *c,
                        const double *d) {
  int o1 = tobj_orient_sign(a, b, c), o2 = tobj_orient_sign(a, b, d);
  int o3 = tobj_orient_sign(c, d, a), o4 = tobj_orient_sign(c, d, b);
  return o1 * o2 < 0 && o3 * o4 < 0;
}

typedef struct {
  uint32_t a, b;
} edge;

/* Cells of a G x G grid crossed by segment a-b: per column, the rows
 * between the segment's y at the column's two x edges, widened by one row
 * on each side (a conservative filter; the crossing test itself is exact).
 * Calls visit(cell) for each; returns the number of cells. */
typedef struct {
  double x0, y0, sx, sy;
  uint32_t G;
} grid;

static uint32_t clampc(double v, uint32_t G) {
  if (!(v > 0.0)) return 0;
  if (v >= (double)G) return G - 1;
  return (uint32_t)v;
}

static uint32_t seg_cells(const grid *g, const double *a, const double *b,
                          uint32_t *cells) {
  double ax = (a[0] - g->x0) * g->sx, ay = (a[1] - g->y0) * g->sy;
  double bx = (b[0] - g->x0) * g->sx, by = (b[1] - g->y0) * g->sy;
  if (ax > bx) {
    double t = ax; ax = bx; bx = t;
    t = ay; ay = by; by = t;
  }
  uint32_t c0 = clampc(ax, g->G), c1 = clampc(bx, g->G), m = 0;
  for (uint32_t c = c0; c <= c1; c++) {
    double xl = c == c0 ? ax : (double)c, xr = c == c1 ? bx : (double)(c + 1);
    double yl = ay, yr = by;
    if (bx > ax) {
      yl = ay + (by - ay) * ((xl - ax) / (bx - ax));
      yr = ay + (by - ay) * ((xr - ax) / (bx - ax));
    }
    double lo = yl < yr ? yl : yr, hi = yl < yr ? yr : yl;
    uint32_t r0 = clampc(lo - 1.0, g->G), r1 = clampc(hi + 1.0, g->G);
    for (uint32_t r = r0; r <= r1; r++) {
      if (cells) cells[m] = r * g->G + c;
      m++;
    }
  }
  return m;
}

/* Proper crossings among the distinct triangle edges, through a uniform grid
 * in which each edge is filed in the cells along its path. */
static void check_crossings(const double *p2, const uint32_t *t, uint32_t T,
                            uint32_t n) {
  uint32_t E = 3u * T;
  edge *es = malloc(E * sizeof *es);
  for (uint32_t i = 0; i < T; i++)
    for (int j = 0; j < 3; j++) {
      uint32_t a = t[3 * i + j], b = t[3 * i + (j + 1) % 3];
      es[3 * i + j].a = a < b ? a : b;
      es[3 * i + j].b = a < b ? b : a;
    }
  grid g;
  double x1 = p2[0], y1 = p2[1];
  g.x0 = p2[0];
  g.y0 = p2[1];
  for (uint32_t i = 1; i < n; i++) {
    if (p2[2 * i] < g.x0) g.x0 = p2[2 * i];
    if (p2[2 * i] > x1) x1 = p2[2 * i];
    if (p2[2 * i + 1] < g.y0) g.y0 = p2[2 * i + 1];
    if (p2[2 * i + 1] > y1) y1 = p2[2 * i + 1];
  }
  g.G = 1;
  while (g.G * g.G < n && g.G < 512) g.G *= 2;
  g.sx = (x1 - g.x0) > 0 ? g.G / (x1 - g.x0) : 0;
  g.sy = (y1 - g.y0) > 0 ? g.G / (y1 - g.y0) : 0;
  uint32_t GG = g.G * g.G;
  uint32_t *cnt = calloc((size_t)GG + 1, sizeof *cnt);
  uint32_t *tmp = malloc((size_t)(3u * g.G + 8u) * g.G * sizeof *tmp);
  size_t total = 0;
  for (uint32_t i = 0; i < E; i++) {
    uint32_t m = seg_cells(&g, p2 + 2 * es[i].a, p2 + 2 * es[i].b, tmp);
    for (uint32_t k = 0; k < m; k++) cnt[tmp[k] + 1]++;
    total += m;
  }
  for (uint32_t i = 0; i < GG; i++) cnt[i + 1] += cnt[i];
  uint32_t *cell = malloc((total + 1) * sizeof *cell);
  uint32_t *fill = calloc((size_t)GG, sizeof *fill);
  for (uint32_t i = 0; i < E; i++) {
    uint32_t m = seg_cells(&g, p2 + 2 * es[i].a, p2 + 2 * es[i].b, tmp);
    for (uint32_t k = 0; k < m; k++) cell[cnt[tmp[k]] + fill[tmp[k]]++] = i;
  }
  uint32_t found = 0;
  for (uint32_t k = 0; k < GG && !found; k++)
    for (uint32_t u = cnt[k]; u < cnt[k + 1] && !found; u++)
      for (uint32_t v = u + 1; v < cnt[k + 1]; v++) {
        edge e1 = es[cell[u]], e2 = es[cell[v]];
        if (e1.a == e2.a || e1.a == e2.b || e1.b == e2.a || e1.b == e2.b)
          continue;
        if (proper_cross(p2 + 2 * e1.a, p2 + 2 * e1.b, p2 + 2 * e2.a,
                         p2 + 2 * e2.b)) {
          FAIL("edges %u-%u and %u-%u cross", e1.a, e1.b, e2.a, e2.b);
          found = 1;
          break;
        }
      }
  free(fill);
  free(cell);
  free(tmp);
  free(cnt);
  free(es);
}

static void check_valid(const double *p3, uint32_t n, const uint32_t *t,
                        uint32_t T) {
  /* Checked in the projection dropping the dominant Newell axis (as the
   * core projects); for a face in an axis plane that is the face itself. */
  double nn[3] = {0, 0, 0};
  for (uint32_t i = 0; i < n; i++) {
    const double *a = p3 + 3 * i, *b = p3 + 3 * ((i + 1) % n);
    nn[0] += (a[1] - b[1]) * (a[2] + b[2]);
    nn[1] += (a[2] - b[2]) * (a[0] + b[0]);
    nn[2] += (a[0] - b[0]) * (a[1] + b[1]);
  }
  int ax = 2;
  if (fabs(nn[0]) > fabs(nn[1]) && fabs(nn[0]) > fabs(nn[2])) ax = 0;
  else if (fabs(nn[1]) > fabs(nn[2])) ax = 1;
  for (int k = 2; k >= 0; k--) { /* a constant axis wins: exact */
    int same = 1;
    for (uint32_t i = 1; i < n && same; i++) same = p3[3 * i + k] == p3[k];
    if (same) {
      ax = k;
      break;
    }
  }
  int u = ax == 0 ? 1 : 0, v = ax == 2 ? 1 : 2;
  double *p2 = malloc(2 * sizeof(double) * n);
  for (uint32_t i = 0; i < n; i++) {
    p2[2 * i] = p3[3 * i + u];
    p2[2 * i + 1] = p3[3 * i + v];
  }
  uint32_t m = 0;
  for (uint32_t i = 0; i < n; i++)
    e_cross(&m, p2 + 2 * i, p2 + 2 * ((i + 1) % n), 1.0);
  int ws = e_sign(m);
  if (ws == 0) FAIL("polygon has zero area");
  for (uint32_t i = 0; i < T; i++) {
    const double *a = p2 + 2 * t[3 * i], *b = p2 + 2 * t[3 * i + 1],
                 *c = p2 + 2 * t[3 * i + 2];
    int o = tobj_orient_sign(a, b, c);
    if (o != ws) {
      FAIL("triangle %u orientation %d, polygon %d", i, o, ws);
      break;
    }
    e_cross(&m, a, b, -1.0);
    e_cross(&m, b, c, -1.0);
    e_cross(&m, c, a, -1.0);
  }
  if (e_sign(m) != 0) FAIL("triangle areas do not sum to the polygon area");
  check_crossings(p2, t, T, n);
  free(p2);
}

/* ---- driver ------------------------------------------------------------ */

static unsigned char *g_scratch;
static size_t g_scratch_cap;
static uint32_t *g_out, *g_out2;
static uint32_t g_out_cap;
static uint32_t g_quality; /* --quality=shape|area|quad */
static uint8_t *g_pair;
static uint32_t *g_alt;
static size_t g_paired, g_tris;
static double g_sum_minang, g_sum_cv, g_sum_minang0, g_sum_cv0;
static size_t g_nmetric;

/* Smallest 3D angle (degrees) and coefficient of variation of the 3D areas
 * over a face's triangles. */
static void metrics(const double *p, const uint32_t *t, uint32_t nt,
                    double *minang, double *cv, double *sumsq) {
  double mn = 180.0, s = 0.0, s2 = 0.0;
  for (uint32_t i = 0; i < nt; i++) {
    double ar = 0.0;
    for (int k = 0; k < 3; k++) {
      const double *a = p + 3 * t[3 * i + k], *b = p + 3 * t[3 * i + (k + 1) % 3],
                   *c = p + 3 * t[3 * i + (k + 2) % 3];
      double u[3], v[3];
      for (int j = 0; j < 3; j++) {
        u[j] = b[j] - a[j];
        v[j] = c[j] - a[j];
      }
      double cr[3] = {u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2],
                      u[0] * v[1] - u[1] * v[0]};
      double cl = sqrt(cr[0] * cr[0] + cr[1] * cr[1] + cr[2] * cr[2]);
      double ang = atan2(cl, u[0] * v[0] + u[1] * v[1] + u[2] * v[2]) * 57.29577951308232;
      if (ang < mn) mn = ang;
      ar = 0.5 * cl;
    }
    s += ar;
    s2 += ar * ar;
  }
  double mean = s / nt, var = s2 / nt - mean * mean;
  *minang = mn;
  *cv = mean > 0.0 && var > 0.0 ? sqrt(var) / mean : 0.0;
  *sumsq = s2;
}

/* The face lies in an axis plane (exact 2D angles in the core). */
static int axis_plane(const double *p, uint32_t n) {
  for (int ax = 0; ax < 3; ax++) {
    int same = 1;
    for (uint32_t i = 1; i < n && same; i++) same = p[3 * i + ax] == p[ax];
    if (same) return 1;
  }
  return 0;
}

static tobj_tess_result tess(const double *p, uint32_t n, uint32_t flags,
                             size_t scratch, uint32_t *out) {
  tobj_tess_desc_d d;
  memset(&d, 0, sizeof d);
  d.points = p;
  d.n = n;
  d.flags = flags;
  d.out_indices = out;
  d.out_cap = 3u * n;
  d.scratch = g_scratch;
  d.scratch_size = scratch;
  d.quality = g_quality;
  d.out_pair = g_pair;
  tobj_tess_result r;
  tobj_tess_polygon_d(&d, &r);
  return r;
}

static void check_face(const double *p, uint32_t n, face_spec sp) {
  size_t need = g_quality ? tobj_tess_scratch_size_quality(n)
                          : tobj_tess_scratch_size_dp(n);
  if (need > g_scratch_cap) {
    g_scratch_cap = need;
    g_scratch = realloc(g_scratch, need);
  }
  if (3u * n > g_out_cap) {
    g_out_cap = 3u * n;
    g_out = realloc(g_out, g_out_cap * sizeof *g_out);
    g_out2 = realloc(g_out2, g_out_cap * sizeof *g_out2);
    g_alt = realloc(g_alt, g_out_cap * sizeof *g_alt);
    g_pair = realloc(g_pair, n);
  }
  tobj_tess_result r = tess(p, n, 0, need, g_out);
  if (r.num_triangles != n - 2) {
    FAIL("%u triangles for %u corners", r.num_triangles, n);
    return;
  }
  if (sp.expect == EXPECT_OK && r.status != TOBJ_TESS_OK)
    FAIL("status %d, expected OK", (int)r.status);
  if (sp.expect == EXPECT_DEGEN && r.status != TOBJ_TESS_DEGENERATE_BESTEFFORT)
    FAIL("status %d, expected DEGENERATE", (int)r.status);
  for (uint32_t i = 0; i < r.num_triangles; i++) {
    uint32_t a = g_out[3 * i], b = g_out[3 * i + 1], c = g_out[3 * i + 2];
    if (a >= n || b >= n || c >= n || a == b || b == c || a == c) {
      FAIL("bad triangle %u (%u %u %u)", i, a, b, c);
      return;
    }
  }
  if (sp.fan && !g_quality)
    for (uint32_t i = 0; i < r.num_triangles; i++)
      if (g_out[3 * i] != 0 || g_out[3 * i + 1] != i + 1 ||
          g_out[3 * i + 2] != i + 2) {
        FAIL("not the fan from corner 0");
        break;
      }
  if (sp.check == CHECK_VALID) check_valid(p, n, g_out, r.num_triangles);

  if (g_quality == TOBJ_TESS_QUALITY_QUAD && r.status == TOBJ_TESS_OK &&
      sp.check == CHECK_VALID) {
    /* each pair shares its diagonal as documented, and swapping every pair
     * to its other diagonal is still valid: every quad is strictly convex */
    memcpy(g_alt, g_out, 3u * sizeof(uint32_t) * r.num_triangles);
    for (uint32_t t = 0; t < r.num_triangles; t++) {
      g_tris++;
      if (!g_pair[t]) continue;
      const uint32_t *a = g_out + 3 * t, *b = a + 3;
      if (t + 1 >= r.num_triangles || g_pair[t + 1] || a[1] != b[2] || a[2] != b[1]) {
        FAIL("bad pair at triangle %u", t);
        return;
      }
      uint32_t x = a[0], A = a[1], y = b[0], B = a[2];
      uint32_t *c = g_alt + 3 * t;
      c[0] = x; c[1] = A; c[2] = y;
      c[3] = y; c[4] = B; c[5] = x;
      g_paired += 2;
      t++;
      g_tris++;
    }
    check_valid(p, n, g_alt, r.num_triangles);
  }
  if (g_quality) {
    if (sp.check != CHECK_VALID || r.status != TOBJ_TESS_OK || n < 4) return;
    uint32_t q = g_quality;
    g_quality = 0;
    tobj_tess_result r0 = tess(p, n, 0, need, g_out2);
    g_quality = q;
    double ma, cv, ss, ma0, cv0, ss0;
    metrics(p, g_out, r.num_triangles, &ma, &cv, &ss);
    metrics(p, g_out2, r0.num_triangles, &ma0, &cv0, &ss0);
    g_sum_minang += ma;
    g_sum_cv += cv;
    g_sum_minang0 += ma0;
    g_sum_cv0 += cv0;
    g_nmetric++;
    /* Delaunay maximises the minimum angle (exact on axis-plane faces); the
     * AREA DP is optimal and its flips only lower the sum of squares. */
    if (q == TOBJ_TESS_QUALITY_SHAPE && axis_plane(p, n) && ma < ma0 - 1e-9)
      FAIL("SHAPE min angle %.6f below DEFAULT %.6f", ma, ma0);
    if (q == TOBJ_TESS_QUALITY_AREA && ss > ss0 * (1.0 + 1e-9))
      FAIL("AREA sum of squares %.17g above DEFAULT %.17g", ss, ss0);
    return;
  }

  /* The linear search is quadratic or worse on the large worst-case
   * fixtures; tess_tester covers the equivalence on big random rings. */
  if (n > 1024u) return;
  tobj_tess_result a = tess(p, n, TOBJ_TESS_FLAG_NO_DP, tobj_tess_scratch_size(n), g_out2);
  tobj_tess_result b = tess(p, n, TOBJ_TESS_FLAG_NO_DP, need, g_out);
  if (a.status != b.status ||
      memcmp(g_out, g_out2, 3u * sizeof(uint32_t) * a.num_triangles) != 0)
    FAIL("z-order and linear ear search differ");
}

static int run_file(const char *path) {
  g_file = path;
  size_t nspec = 0;
  face_spec *spec = read_specs(path, &nspec);
  if (!spec) {
    fprintf(stderr, "%s: cannot read\n", path);
    return 1;
  }
  tobj_load_config cfg = tobj_default_config();
  cfg.triangulate = false;
  tobj_scene_d sc;
  tobj_result lr = tobj_load_obj_from_file_d(&sc, path, &cfg, NULL);
  if (lr != TOBJ_OK) {
    fprintf(stderr, "%s: load failed: %s\n", path, tobj_result_string(lr));
    free(spec);
    return 1;
  }
  size_t face = 0, faces = 0;
  double *p = NULL;
  size_t pcap = 0;
  for (size_t s = 0; s < sc.num_shapes; s++) {
    const tobj_mesh_d *mesh = &sc.shapes[s].mesh;
    size_t off = 0;
    for (size_t f = 0; f < mesh->num_faces; f++, face++) {
      uint32_t n = mesh->num_face_vertices[f];
      g_face = face;
      if (n > pcap) {
        pcap = n;
        p = realloc(p, 3 * sizeof(double) * pcap);
      }
      for (uint32_t i = 0; i < n; i++) {
        int vi = mesh->indices[off + i].vertex_index;
        for (int c = 0; c < 3; c++) p[3 * i + c] = sc.attrib.vertices.ptr[3 * vi + c];
      }
      off += n;
      face_spec sp = face < nspec ? spec[face] : (face_spec){EXPECT_ANY, CHECK_COUNT, 0};
      if (n >= 3) check_face(p, n, sp);
      faces++;
    }
  }
  if (faces != nspec)
    fprintf(stderr, "%s: %zu faces loaded, %zu f lines\n", path, faces, nspec),
        g_fail++;
  printf("%-44s %5zu faces\n", path, faces);
  free(p);
  free(spec);
  tobj_scene_free_d(&sc);
  return 0;
}

/* The z-order soundness proof (formal/Obj/TessZOrder.lean) uses a
 * reference interleave and models tobj_tess_zq as the clamped floor; check
 * the C against both: spread exhaustively, the quantiser on edge values. */
static int selftest_zorder(void) {
  int bad = 0;
  for (uint32_t x = 0; x < 32768u; x++) {
    uint32_t ref = 0;
    for (int i = 0; i < 15; i++) ref |= ((x >> i) & 1u) << (2 * i);
    if (tobj_tess_spread(x) != ref) bad++;
  }
  static const double ts[] = {-1e300, -1.0, -0.5, 0.0, 0.25, 1.0, 1.5,
                              2.999999, 3.0, 1234.75, 32766.5, 32767.0,
                              32767.9, 32768.0, 1e300};
  for (size_t i = 0; i < sizeof ts / sizeof ts[0]; i++) {
    double f = ts[i] < 0 ? 0.0 : (ts[i] > 32767.0 ? 32767.0 : ts[i]);
    uint32_t want = 0;
    while ((double)(want + 1u) <= f) want++;
    if (tobj_tess_zq(ts[i], 0.0, 1.0) != want) bad++;
  }
  double nan = 0.0;
  nan = nan / nan;
  if (tobj_tess_zq(nan, 0.0, 1.0) != 0u) bad++;
  if (bad) fprintf(stderr, "tess_fixtures: z-order self-test: %d mismatches\n", bad);
  return bad != 0;
}

int main(int argc, char **argv) {
  int bad = selftest_zorder();
  for (int i = 1; i < argc; i++) {
    if (!strncmp(argv[i], "--quality=", 10)) {
      const char *q = argv[i] + 10;
      g_quality = !strcmp(q, "shape") ? TOBJ_TESS_QUALITY_SHAPE
                  : !strcmp(q, "area") ? TOBJ_TESS_QUALITY_AREA
                  : !strcmp(q, "quad") ? TOBJ_TESS_QUALITY_QUAD
                                       : 0;
      continue;
    }
    bad |= run_file(argv[i]);
  }
  if (g_quality == TOBJ_TESS_QUALITY_QUAD && g_tris)
    printf("tess_fixtures: %zu of %zu triangles paired into convex quads\n",
           g_paired, g_tris);
  if (g_quality && g_nmetric)
    printf("tess_fixtures: %zu faces, mean min angle %.2f deg (default %.2f), "
           "mean area CV %.3f (default %.3f)\n",
           g_nmetric, g_sum_minang / g_nmetric, g_sum_minang0 / g_nmetric,
           g_sum_cv / g_nmetric, g_sum_cv0 / g_nmetric);
  if (bad || g_fail) {
    fprintf(stderr, "tess_fixtures: %d failure(s)\n", g_fail + bad);
    return 1;
  }
  printf("tess_fixtures: ok\n");
  return 0;
}
