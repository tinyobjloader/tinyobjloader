/*
 * refine_tester.c -- tobj_refine. Run from tests/:
 *   make check_refine
 */
#include "../src/tobj_refine.h"
#include "../src/tobj_tess.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int g_fail;
#define CHECK(c, ...)                         \
  do {                                        \
    if (!(c)) {                               \
      g_fail++;                               \
      fprintf(stderr, "FAIL %s:%d: ", __FILE__, __LINE__); \
      fprintf(stderr, __VA_ARGS__);           \
      fprintf(stderr, "\n");                  \
    }                                         \
  } while (0)

/* two 10x10 squares sharing the edge x = 10 (the right one with 3 corners
 * on that edge, the left with 2: still watertight, since no face adds a
 * boundary vertex), uv = (x, y) / 10, normal +z; then an L in z = 5 */
static const char *k_obj =
    "v 0 0 0\nv 10 0 0\nv 10 10 0\nv 0 10 0\nv 20 0 0\nv 20 10 0\n"
    "vt 0 0\nvt 1 0\nvt 1 1\nvt 0 1\nvt 2 0\nvt 2 1\n"
    "vn 0 0 1\n"
    "f 1/1/1 2/2/1 3/3/1 4/4/1\n"
    "f 2/2/1 5/5/1 6/6/1 3/3/1\n"
    "v 0 0 5\nv 12 0 5\nv 12 4 5\nv 4 4 5\nv 4 12 5\nv 0 12 5\n"
    "f 7 8 9 10 11 12\n";

static int cmp_u64(const void *x, const void *y) {
  uint64_t a = *(const uint64_t *)x, b = *(const uint64_t *)y;
  return a < b ? -1 : a > b;
}

static double tri_area(const double *a, const double *b, const double *c,
                       double n[3]) {
  double u[3] = {b[0] - a[0], b[1] - a[1], b[2] - a[2]};
  double v[3] = {c[0] - a[0], c[1] - a[1], c[2] - a[2]};
  n[0] = u[1] * v[2] - u[2] * v[1];
  n[1] = u[2] * v[0] - u[0] * v[2];
  n[2] = u[0] * v[1] - u[1] * v[0];
  return 0.5 * sqrt(n[0] * n[0] + n[1] * n[1] + n[2] * n[2]);
}

static double min_angle(const double *a, const double *b, const double *c) {
  const double *p[3] = {a, b, c};
  double mn = 180.0;
  for (int k = 0; k < 3; k++) {
    const double *o = p[k], *x = p[(k + 1) % 3], *y = p[(k + 2) % 3];
    double u[3] = {x[0] - o[0], x[1] - o[1], x[2] - o[2]};
    double v[3] = {y[0] - o[0], y[1] - o[1], y[2] - o[2]};
    double d = u[0] * v[0] + u[1] * v[1] + u[2] * v[2];
    double cx = u[1] * v[2] - u[2] * v[1], cy = u[2] * v[0] - u[0] * v[2],
           cz = u[0] * v[1] - u[1] * v[0];
    double ang = atan2(sqrt(cx * cx + cy * cy + cz * cz), d) * 57.29577951308232;
    if (ang < mn) mn = ang;
  }
  return mn;
}

static void run(int objective, double target, int split) {
  tobj_load_config cfg = tobj_default_config();
  cfg.triangulate = false;
  tobj_scene_d sc;
  CHECK(tobj_load_obj_from_memory_d(&sc, (const unsigned char *)k_obj, strlen(k_obj), &cfg, NULL) == TOBJ_OK,
        "load");
  tobj_refine_options o = tobj_refine_default_options();
  o.target_area = target;
  o.objective = objective;
  o.split_boundary = split;
  tobj_refine_mesh m;
  tobj_refine_report rep;
  CHECK(tobj_refine_scene_d(&sc, &o, &m, &rep) == 0, "refine");
  CHECK(rep.fallback == 0 && rep.refined >= (split ? 2u : 1u), "refined %zu of %zu (fallback %zu)", rep.refined, rep.faces,
        rep.fallback);
  CHECK(rep.vertices_added > 0, "no vertices added");
  CHECK(m.num_positions == 12 + rep.vertices_added, "positions %zu", m.num_positions);
  CHECK(rep.small + rep.refined + rep.fallback == rep.faces, "report sums");

  static const double face_area[3] = {100.0, 100.0, 80.0};
  double area[3] = {0, 0, 0}, s2[3] = {0, 0, 0}, mn = 180.0;
  size_t cnt[3] = {0, 0, 0};
  for (size_t t = 0; t < m.num_triangles; t++) {
    const tobj_index *ix = m.indices + 3 * t;
    const double *a = m.positions + 3 * ix[0].vertex_index,
                 *b = m.positions + 3 * ix[1].vertex_index,
                 *c = m.positions + 3 * ix[2].vertex_index;
    double n[3];
    double ar = tri_area(a, b, c, n);
    CHECK(n[2] > 0.0, "triangle %zu turned over", t);
    size_t f = m.shape_ids[t] == 0 ? m.source_faces[t] : 0;
    if (f > 2) f = 2;
    area[f] += ar;
    s2[f] += ar * ar;
    cnt[f]++;
    double ma = min_angle(a, b, c);
    if (ma < mn) mn = ma;
    for (int k = 0; k < 3; k++) {
      const double *p = m.positions + 3 * ix[k].vertex_index;
      if (f < 2) { /* uv and normal are exact linear fields on the squares */
        CHECK(ix[k].texcoord_index >= 0 && ix[k].normal_index >= 0, "missing attrs");
        const double *uv = m.texcoords + 2 * ix[k].texcoord_index;
        const double *nn = m.normals + 3 * ix[k].normal_index;
        CHECK(fabs(uv[0] - p[0] / 10.0) < 1e-12 && fabs(uv[1] - p[1] / 10.0) < 1e-12,
              "uv (%g %g) at (%g %g)", uv[0], uv[1], p[0], p[1]);
        CHECK(fabs(nn[2] - 1.0) < 1e-12, "normal");
      } else {
        CHECK(ix[k].texcoord_index < 0 && ix[k].normal_index < 0, "invented attrs");
        CHECK(fabs(p[2] - 5.0) < 1e-12, "left the plane");
      }
    }
  }
  for (int f = 0; f < 3; f++) {
    CHECK(fabs(area[f] - face_area[f]) < 1e-9 * face_area[f], "face %d area %.17g", f,
          area[f]);
    double mean = area[f] / (double)cnt[f];
    double cv = sqrt(fmax(0.0, s2[f] / (double)cnt[f] - mean * mean)) / mean;
    printf("  objective %d split %d target %g face %d: %zu triangles, area CV %.3f\n", objective,
           split, target, f, cnt[f], cv);
    if (split) CHECK(cv < 0.25, "face %d area CV %.3f", f, cv);
  }
  printf("  min angle %.2f deg, %zu new vertices\n", mn, rep.vertices_added);
  if (split) CHECK(mn > 25.0, "min angle %.2f", mn);

  /* watertight: the edges used once are exactly the outline (two squares:
   * 60, so the shared edge x = 10 is used twice; L: 48; one shape), and no
   * edge is used more than twice */
  for (uint32_t sh = 0; sh < 1; sh++) {
    size_t ne = 0;
    uint64_t *e = malloc(3 * m.num_triangles * sizeof *e);
    for (size_t t = 0; t < m.num_triangles; t++) {
      if (m.shape_ids[t] != sh) continue;
      for (int k = 0; k < 3; k++) {
        uint64_t a = (uint64_t)m.indices[3 * t + k].vertex_index,
                 b = (uint64_t)m.indices[3 * t + (k + 1) % 3].vertex_index;
        e[ne++] = a < b ? (a << 32 | b) : (b << 32 | a);
      }
    }
    qsort(e, ne, sizeof *e, cmp_u64);
    double outline = 0.0;
    for (size_t i = 0; i < ne;) {
      size_t j = i;
      while (j < ne && e[j] == e[i]) j++;
      CHECK(j - i <= 2, "edge used %zu times", j - i);
      if (j - i == 1) {
        const double *pa = m.positions + 3 * (e[i] >> 32), *pb = m.positions + 3 * (e[i] & 0xffffffffu);
        outline += sqrt((pa[0] - pb[0]) * (pa[0] - pb[0]) + (pa[1] - pb[1]) * (pa[1] - pb[1]));
      }
      i = j;
    }
    double want = 108.0;
    CHECK(fabs(outline - want) < 1e-9, "shape %u outline %.17g", sh, outline);
    free(e);
  }
  tobj_refine_mesh_free(&m);
  tobj_scene_free_d(&sc);
}

/* Random rings (star-shaped, non-planar, sloped, self-intersecting): no
 * failure, every index in range, and every triangle of a refined
 * non-self-intersecting face turning with the face. */
static void fuzz(void) {
  static char buf[1 << 16];
  unsigned long long g = 88172645463325252ull;
#define RND() (g ^= g << 13, g ^= g >> 7, g ^= g << 17, (double)(g >> 11) / 9007199254740992.0)
  for (int it = 0; it < 1500; it++) {
    int n = 3 + (int)(RND() * 40), kind = it % 4, len = 0;
    for (int i = 0; i < n; i++) {
      double a = 6.283185307179586 * i / n, r = 1 + RND() * 9;
      double x = kind == 3 ? RND() * 10 : r * cos(a), y = kind == 3 ? RND() * 10 : r * sin(a);
      double z = kind == 1 ? RND() * 0.3 : kind == 2 ? x * 0.7 : 0.0;
      len += snprintf(buf + len, sizeof buf - (size_t)len, "v %.17g %.17g %.17g\nvt %g %g\n", x,
                      y, z, x, y);
    }
    len += snprintf(buf + len, sizeof buf - (size_t)len, "f");
    for (int i = 0; i < n; i++)
      len += snprintf(buf + len, sizeof buf - (size_t)len, " %d/%d", i + 1, i + 1);
    len += snprintf(buf + len, sizeof buf - (size_t)len, "\n");
    tobj_load_config cfg = tobj_default_config();
    cfg.triangulate = false;
    tobj_scene_d sc;
    if (tobj_load_obj_from_memory_d(&sc, buf, (size_t)len, &cfg, NULL) != TOBJ_OK) continue;
    tobj_refine_options o = tobj_refine_default_options();
    o.target_area = 0.05 + RND() * 3;
    o.objective = it & 1;
    o.split_boundary = (it >> 1) & 1;
    tobj_refine_mesh m;
    tobj_refine_report rep;
    CHECK(tobj_refine_scene_d(&sc, &o, &m, &rep) == 0, "fuzz %d failed", it);
    for (size_t t = 0; t < 3 * m.num_triangles; t++)
      CHECK(m.indices[t].vertex_index >= 0 &&
                (size_t)m.indices[t].vertex_index < m.num_positions &&
                m.indices[t].texcoord_index >= 0 &&
                (size_t)m.indices[t].texcoord_index < m.num_texcoords,
            "fuzz %d index", it);
    if (kind != 3 && rep.refined == 1) {
      double nn[3] = {0, 0, 0}, tn[3];
      for (size_t t = 0; t < m.num_triangles; t++) {
        const tobj_index *ix = m.indices + 3 * t;
        tri_area(m.positions + 3 * ix[0].vertex_index, m.positions + 3 * ix[1].vertex_index,
                 m.positions + 3 * ix[2].vertex_index, tn);
        for (int j = 0; j < 3; j++) nn[j] += tn[j];
      }
      for (size_t t = 0; t < m.num_triangles; t++) {
        const tobj_index *ix = m.indices + 3 * t;
        tri_area(m.positions + 3 * ix[0].vertex_index, m.positions + 3 * ix[1].vertex_index,
                 m.positions + 3 * ix[2].vertex_index, tn);
        CHECK(tn[0] * nn[0] + tn[1] * nn[1] + tn[2] * nn[2] > 0.0, "fuzz %d turned over", it);
      }
    }
    tobj_refine_mesh_free(&m);
    tobj_scene_free_d(&sc);
  }
#undef RND
}

static void test_refine_budget(void) {
  static const char obj[] =
      "v -20 0 0\nv 0 0 0\nv 0 10 0\nv -20 10 0\nv 2 0 0\nv 2 10 0\n"
      "f 4 3 2 1\nf 2 3 6 5\n";
  tobj_load_config cfg = tobj_default_config();
  cfg.triangulate = false;
  tobj_scene_d sc;
  int status = tobj_load_obj_from_memory_d(&sc, obj, sizeof obj - 1, &cfg, NULL);
  CHECK(status == TOBJ_OK, "budget fixture load");
  if (status != TOBJ_OK) return;
  tobj_refine_options o = tobj_refine_default_options();
  o.max_vertices_per_face = 16;
  o.target_edge = 2;
  tobj_refine_mesh m;
  CHECK(tobj_refine_scene_d(&sc, &o, &m, NULL) == 0, "boundary budget");
  CHECK(m.num_positions > 6, "expected splits on the smaller face");
  size_t shared = 0;
  for (size_t t = 0; t < m.num_triangles; ++t) {
    for (size_t k = 0; k < 3; ++k) {
      int a = m.indices[3 * t + k].vertex_index;
      int b = m.indices[3 * t + (k + 1) % 3].vertex_index;
      if ((a == 1 && b == 2) || (a == 2 && b == 1)) ++shared;
    }
  }
  CHECK(shared == 2, "shared edge incidences: %zu", shared);
  tobj_refine_mesh_free(&m);
  o.target_area = 1e-300;
  o.split_boundary = 0;
  CHECK(tobj_refine_scene_d(&sc, &o, &m, NULL) == 0, "extreme lattice dimensions");
  CHECK(m.num_positions == 6 && m.num_triangles == 4, "expected corners-only fallback");
  tobj_refine_mesh_free(&m);
  tobj_scene_free_d(&sc);
}

int main(void) {
  test_refine_budget();
  for (int split = 1; split >= 0; split--) {
    run(TOBJ_REFINE_EQUAL_AREA, 4.0, split);
    run(TOBJ_REFINE_SHAPE, 4.0, split);
    run(TOBJ_REFINE_EQUAL_AREA, 1.0, split);
    run(TOBJ_REFINE_SHAPE, 0.05, split);
  }
  fuzz();

  if (g_fail) {
    fprintf(stderr, "refine_tester: %d failure(s)\n", g_fail);
    return 1;
  }
  printf("refine_tester: ok\n");
  return 0;
}
