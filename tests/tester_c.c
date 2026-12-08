/*
 * tester_c.c -- loader tests for tiny_obj_c (pure C11, acutest).
 * Run from the tests/ directory so that "../models/..." paths resolve.
 * Built with TOBJ_ENABLE_FILE_IO + TOBJ_ENABLE_MMAP under ASan+UBSan.
 */
#include "acutest.h"
#include "tiny_obj_c.h"
#include "tobj_tess.h"

#include <string.h>

/* ---- helpers ----------------------------------------------------------- */

static tobj_result load_file_f(const char *path, tobj_scene_f *sc) {
  tobj_load_config cfg = tobj_default_config();
  return tobj_load_obj_from_file_f(sc, path, &cfg, NULL);
}

/* sum of per-face vertex counts must equal the index count */
static int mesh_consistent_f(const tobj_scene_f *sc) {
  for (size_t s = 0; s < sc->num_shapes; s++) {
    const tobj_mesh_f *m = &sc->shapes[s].mesh;
    size_t sum = 0;
    for (size_t f = 0; f < m->num_faces; f++) sum += m->num_face_vertices[f];
    if (sum != m->num_indices) return 0;
    /* every index that references a vertex must be in range */
    size_t numv = sc->attrib.vertices.count / 3;
    for (size_t i = 0; i < m->num_indices; i++) {
      int vi = m->indices[i].vertex_index;
      if (vi >= 0 && (size_t)vi >= numv) return 0;
    }
  }
  return 1;
}

typedef struct mem_io {
  const uint8_t *data;
  size_t len;
  size_t pos;
  size_t chunk;
  int closed;
} mem_io;

static tobj_result mem_io_read(void *ud, uint8_t *dst, size_t dst_size,
                               size_t *bytes_read) {
  mem_io *m = (mem_io *)ud;
  size_t left = m->len - m->pos;
  size_t n = left < dst_size ? left : dst_size;
  if (m->chunk && n > m->chunk) n = m->chunk;
  if (n) memcpy(dst, m->data + m->pos, n);
  m->pos += n;
  *bytes_read = n;
  return TOBJ_OK;
}

static void mem_io_close(void *ud) { ((mem_io *)ud)->closed = 1; }

static tobj_result load_memory_f(const uint8_t *buf, size_t len,
                                 const tobj_load_config *cfg,
                                 tobj_scene_f *sc) {
  mem_io mio;
  mio.data = buf;
  mio.len = len;
  mio.pos = 0;
  mio.chunk = 0;
  mio.closed = 0;
  tobj_io_callbacks io;
  io.read = mem_io_read;
  io.close = mem_io_close;
  io.user_data = &mio;
  return tobj_load_obj_from_io_f(sc, &io, cfg, NULL);
}

static const char *load_string_f(const char *obj, tobj_scene_f *sc,
                                  bool triangulate) {
  tobj_load_config cfg = tobj_default_config();
  cfg.triangulate = triangulate;
  tobj_result r = load_memory_f((const uint8_t *)obj, strlen(obj), &cfg, sc);
  return tobj_result_string(r);
}

static tobj_result io_overreport_read(void *ud, uint8_t *dst, size_t dst_size,
                                      size_t *bytes_read) {
  (void)ud;
  if (dst_size) dst[0] = 'x';
  *bytes_read = dst_size + 1;
  return TOBJ_OK;
}

static tobj_result io_error_read(void *ud, uint8_t *dst, size_t dst_size,
                                 size_t *bytes_read) {
  (void)ud;
  (void)dst;
  (void)dst_size;
  *bytes_read = 0;
  return TOBJ_ERR_IO;
}

/* ---- corpus ------------------------------------------------------------ */

/* Only files committed to the repo (CI checks out a clean tree; sandbox files
 * are local scratch files and are intentionally not used here). The
 * pathological-geometry triangulation cases are covered directly by
 * tests/tess_tester.c. */
static const char *kCorpus[] = {
    "../models/cube.obj",
    "../models/cornell_box.obj",
    "../models/catmark_torus_creases0.obj",
    "../models/smoothing-group-two-squares.obj",
    "../models/issue-162-smoothing-group.obj",
    "../models/smoothing-normal.obj",
    "../models/issue-295-trianguation-failure.obj",
    NULL};

static void test_corpus_loads(void) {
  for (int i = 0; kCorpus[i]; i++) {
    tobj_scene_f sc;
    tobj_result r = load_file_f(kCorpus[i], &sc);
    TEST_CHECK_(r == TOBJ_OK, "%s -> %s", kCorpus[i], tobj_result_string(r));
    if (r == TOBJ_OK) {
      TEST_CHECK_(mesh_consistent_f(&sc), "%s mesh consistent", kCorpus[i]);
      tobj_scene_free_f(&sc);
    }
  }
}

static void test_both_precisions(void) {
  tobj_scene_f sf;
  tobj_scene_d sd;
  tobj_load_config cfg = tobj_default_config();
  TEST_CHECK(tobj_load_obj_from_file_f(&sf, "../models/cube.obj", &cfg, NULL) ==
             TOBJ_OK);
  TEST_CHECK(tobj_load_obj_from_file_d(&sd, "../models/cube.obj", &cfg, NULL) ==
             TOBJ_OK);
  /* identical topology across precision families */
  TEST_CHECK(sf.num_shapes == sd.num_shapes);
  TEST_CHECK(sf.attrib.vertices.count == sd.attrib.vertices.count);
  size_t fi = 0, di = 0;
  for (size_t s = 0; s < sf.num_shapes; s++) fi += sf.shapes[s].mesh.num_indices;
  for (size_t s = 0; s < sd.num_shapes; s++) di += sd.shapes[s].mesh.num_indices;
  TEST_CHECK(fi == di);
  tobj_scene_free_f(&sf);
  tobj_scene_free_d(&sd);
}

static void test_core_load_flat_both_precisions(void) {
  const char *obj =
      "v 0 0 0\nv 1 0 0\nv 0 1 0\n"
      "vt 0 0\nvt 1 0\nvt 0 1\nvn 0 0 1\n"
      "f 1/1/1 2/2/1 3/3/1\n";
  const uint8_t *buf = (const uint8_t *)obj;
  size_t len = strlen(obj);
  tobj_core_limits lim;
  lim.vertices = 3;
  lim.arity = 3;
  lim.line_bytes = 64;

  /* Fixed buffers deliberately exceed this input's needs. */
  tobj_core_rec rec[32];
  int corners[32];
  uint32_t arity[4];
  uint8_t posok[4];
  float pts_f[32];
  double pts_d[32];
  size_t nrec_f = 0, nrec_d = 0, eline_f = 0, eline_d = 0;
  size_t cap = sizeof rec / sizeof rec[0];

  TEST_CHECK(tobj_core_load_flat_f(buf, len, &lim, rec, cap, corners, arity,
                                   posok, pts_f, &nrec_f, &eline_f) == TOBJ_OK);
  TEST_CHECK(tobj_core_load_flat_d(buf, len, &lim, rec, cap, corners, arity,
                                   posok, pts_d, &nrec_d, &eline_d) == TOBJ_OK);
  TEST_CHECK(nrec_f == 11 && nrec_d == 11);
  TEST_CHECK(eline_f == 0 && eline_d == 0);
  if (nrec_f != 11 || nrec_d != 11) return;
  TEST_CHECK(rec[0].kind == TOBJ_CORE_R_V);
  TEST_CHECK(rec[nrec_d - 1].kind == TOBJ_CORE_R_F);
  TEST_CHECK(rec[nrec_d - 1].code == 3);

  const int want_corners[9] = {0, 0, 0, 1, 0, 1, 2, 0, 2};
  const float want_pts_f[9] = {0, 0, 0, 1, 0, 0, 0, 1, 0};
  const double want_pts_d[9] = {0, 0, 0, 1, 0, 0, 0, 1, 0};
  TEST_CHECK(memcmp(corners, want_corners, sizeof want_corners) == 0);
  TEST_CHECK(memcmp(pts_f, want_pts_f, sizeof want_pts_f) == 0);
  TEST_CHECK(memcmp(pts_d, want_pts_d, sizeof want_pts_d) == 0);
  TEST_CHECK(arity[0] == 3 && posok[0] == 1);
}

/* ---- targeted regressions --------------------------------------------- */

static void test_quad_triangulation(void) {
  tobj_scene_f sc;
  const char *obj = "v 0 0 0\nv 1 0 0\nv 1 1 0\nv 0 1 0\nf 1 2 3 4\n";
  load_string_f(obj, &sc, true);
  TEST_CHECK(sc.num_shapes == 1);
  TEST_CHECK(sc.shapes[0].mesh.num_faces == 2);   /* 2 triangles */
  TEST_CHECK(sc.shapes[0].mesh.num_indices == 6); /* 6 indices */
  tobj_scene_free_f(&sc);
}

/* tess_flags reaches the tessellator: FORCE_FAN gives the fan from each
 * face's first corner, the default (DP for these small faces) does not,
 * and NO_DP keeps the triangle count. */
static void test_tess_flags(void) {
  static const uint32_t modes[3] = {0u, TOBJ_TESS_FLAG_NO_DP,
                                    TOBJ_TESS_FLAG_FORCE_FAN};
  size_t counts[3];
  int fan[3];
  for (int m = 0; m < 3; m++) {
    tobj_load_config cfg = tobj_default_config();
    cfg.tess_flags = modes[m];
    tobj_scene_d sc;
    TEST_CHECK(tobj_load_obj_from_file_d(&sc, "tess/fixtures/dp_small.obj", &cfg,
                                         NULL) == TOBJ_OK);
    const tobj_mesh_d *mesh = &sc.shapes[0].mesh;
    counts[m] = mesh->num_indices;
    /* every face of dp_small.obj has its own vertices, numbered in order,
       so face f's corners start at its first triangle's first index */
    fan[m] = 1;
    size_t t = 0;
    while (t < mesh->num_faces) {
      int c0 = mesh->indices[3 * t].vertex_index;
      size_t k = 0;
      while (t + k < mesh->num_faces &&
             mesh->indices[3 * (t + k)].vertex_index == c0 &&
             mesh->indices[3 * (t + k) + 1].vertex_index == c0 + (int)k + 1 &&
             mesh->indices[3 * (t + k) + 2].vertex_index == c0 + (int)k + 2)
        k++;
      if (k == 0) {
        fan[m] = 0;
        break;
      }
      t += k;
    }
    tobj_scene_free_d(&sc);
  }
  TEST_CHECK(counts[0] == counts[1] && counts[0] == counts[2]);
  TEST_CHECK_(fan[2], "FORCE_FAN output is a fan per face");
  TEST_CHECK_(!fan[0], "default output is not all fans");
}

/* tess_quality reaches both loader paths (the batch core and, with
 * parse_freeform, the per-face builder) with identical results; QUAD pairs
 * share their diagonal and face_quad_pair exists only for QUAD. */
static void test_tess_quality(void) {
  static const uint32_t qs[4] = {0u, TOBJ_TESS_QUALITY_SHAPE,
                                 TOBJ_TESS_QUALITY_AREA, TOBJ_TESS_QUALITY_QUAD};
  size_t nidx0 = 0;
  for (int qi = 0; qi < 4; qi++) {
    tobj_scene_d sc[2];
    for (int path = 0; path < 2; path++) {
      tobj_load_config cfg = tobj_default_config();
      cfg.tess_quality = qs[qi];
      cfg.parse_freeform = path == 1;
      TEST_CHECK(tobj_load_obj_from_file_d(&sc[path], "tess/fixtures/gen-lattice.obj",
                                           &cfg, NULL) == TOBJ_OK);
    }
    const tobj_mesh_d *m0 = &sc[0].shapes[0].mesh, *m1 = &sc[1].shapes[0].mesh;
    TEST_CHECK(m0->num_indices == m1->num_indices);
    TEST_CHECK(memcmp(m0->indices, m1->indices,
                      m0->num_indices * sizeof(tobj_index)) == 0);
    if (qi == 0) nidx0 = m0->num_indices;
    TEST_CHECK(m0->num_indices == nidx0);
    if (qs[qi] != TOBJ_TESS_QUALITY_QUAD) {
      TEST_CHECK(m0->face_quad_pair == NULL && m1->face_quad_pair == NULL);
    } else {
      TEST_CHECK(m0->face_quad_pair != NULL && m1->face_quad_pair != NULL);
      size_t pairs = 0;
      for (size_t f = 0; f < m0->num_faces; f++) {
        TEST_CHECK(m0->face_quad_pair[f] == m1->face_quad_pair[f]);
        if (!m0->face_quad_pair[f]) continue;
        TEST_CHECK(f + 1 < m0->num_faces);
        const tobj_index *a = m0->indices + 3 * f, *b = a + 3;
        TEST_CHECK(a[1].vertex_index == b[2].vertex_index &&
                   a[2].vertex_index == b[1].vertex_index);
        pairs++;
        f++;
      }
      TEST_CHECK_(pairs * 2 > m0->num_faces * 3 / 4, "%zu pairs of %zu triangles",
                  pairs, m0->num_faces);
    }
    tobj_scene_free_d(&sc[0]);
    tobj_scene_free_d(&sc[1]);
  }
}

static void test_no_triangulation(void) {
  tobj_scene_f sc;
  const char *obj = "v 0 0 0\nv 1 0 0\nv 1 1 0\nv 0 1 0\nf 1 2 3 4\n";
  load_string_f(obj, &sc, false);
  TEST_CHECK(sc.shapes[0].mesh.num_faces == 1);
  TEST_CHECK(sc.shapes[0].mesh.num_face_vertices[0] == 4);
  TEST_CHECK(sc.shapes[0].mesh.num_indices == 4);
  tobj_scene_free_f(&sc);
}

static void test_negative_relative_index(void) {
  tobj_scene_f sc;
  /* -1 -2 -3 refer to the three most recent vertices */
  const char *obj = "v 0 0 0\nv 1 0 0\nv 0 1 0\nf -3 -2 -1\n";
  load_string_f(obj, &sc, true);
  TEST_CHECK(sc.shapes[0].mesh.num_indices == 3);
  TEST_CHECK(sc.shapes[0].mesh.indices[0].vertex_index == 0);
  TEST_CHECK(sc.shapes[0].mesh.indices[1].vertex_index == 1);
  TEST_CHECK(sc.shapes[0].mesh.indices[2].vertex_index == 2);
  tobj_scene_free_f(&sc);
}

static void test_bom_and_crlf(void) {
  tobj_scene_f sc;
  const char obj[] = "\xEF\xBB\xBFv 0 0 0\r\nv 1 0 0\r\nv 0 1 0\r\nf 1 2 3\r\n";
  tobj_load_config cfg = tobj_default_config();
  tobj_result r = load_memory_f((const uint8_t *)obj, sizeof(obj) - 1, &cfg,
                                &sc);
  TEST_CHECK(r == TOBJ_OK);
  TEST_CHECK(sc.attrib.vertices.count == 9);
  TEST_CHECK(sc.shapes[0].mesh.num_indices == 3);
  tobj_scene_free_f(&sc);
}

static void test_vertex_colors(void) {
  tobj_scene_f sc;
  const char *obj = "v 0 0 0 1 0 0\nv 1 0 0 0 1 0\nv 0 1 0 0 0 1\nf 1 2 3\n";
  load_string_f(obj, &sc, true);
  TEST_CHECK(sc.attrib.colors.count == 9);
  TEST_CHECK(sc.attrib.colors.ptr[0] == 1.0f); /* red on v0 */
  TEST_CHECK(sc.attrib.colors.ptr[4] == 1.0f); /* green on v1 */
  tobj_scene_free_f(&sc);
}

static void test_color_fallback_white(void) {
  tobj_scene_f sc;
  const char *obj = "v 0 0 0\nv 1 0 0\nv 0 1 0\nf 1 2 3\n";
  load_string_f(obj, &sc, true);
  TEST_CHECK(sc.attrib.colors.count == 9);
  for (int i = 0; i < 9; i++) TEST_CHECK(sc.attrib.colors.ptr[i] == 1.0f);
  tobj_scene_free_f(&sc);
}

static void test_lines_and_points(void) {
  tobj_scene_f sc;
  const char *obj =
      "v 0 0 0\nv 1 0 0\nv 2 0 0\nv 3 0 0\nl 1 2 3\np 1 4\n";
  load_string_f(obj, &sc, true);
  TEST_CHECK(sc.shapes[0].lines.num_lines == 1);
  TEST_CHECK(sc.shapes[0].lines.num_indices == 3);
  TEST_CHECK(sc.shapes[0].lines.num_line_vertices[0] == 3);
  TEST_CHECK(sc.shapes[0].points.num_indices == 2);
  tobj_scene_free_f(&sc);
}

static void test_degenerate_face_skipped(void) {
  tobj_scene_f sc;
  const char *obj = "v 0 0 0\nv 1 0 0\nf 1 2\nf 1 2 1\n"; /* <3 verts skipped */
  load_string_f(obj, &sc, true);
  /* the 2-vertex face is skipped; the 3-"vertex" one is kept */
  TEST_CHECK(sc.num_shapes == 1);
  tobj_scene_free_f(&sc);
}

static void test_empty_and_garbage(void) {
  tobj_scene_f sc;
  tobj_load_config cfg = tobj_default_config();
  TEST_CHECK(load_memory_f((const uint8_t *)"", 0, &cfg, &sc) == TOBJ_OK);
  tobj_scene_free_f(&sc);
  const char *garbage = "\x00\x01\x02 random !!! f f f\n v v v\n 99999999999";
  TEST_CHECK(load_memory_f((const uint8_t *)garbage, sizeof(garbage) - 1, &cfg,
                           &sc) == TOBJ_OK);
  tobj_scene_free_f(&sc);
}

static void test_mtl_standalone(void) {
  tobj_material_list_f ml;
  const char *mtl =
      "newmtl m\nKd 0.1 0.2 0.3\nNs 42\nmap_Kd -s 2 2 1 tex.png\nfoo bar baz\n";
  tobj_result r =
      tobj_parse_mtl_from_memory_f(&ml, (const uint8_t *)mtl, strlen(mtl), NULL,
                                   NULL);
  TEST_CHECK(r == TOBJ_OK);
  TEST_CHECK(ml.count == 1);
  TEST_CHECK(ml.items[0].diffuse[0] == 0.1f);
  TEST_CHECK(ml.items[0].shininess == 42.0f);
  TEST_CHECK(strcmp(ml.items[0].diffuse_texname, "tex.png") == 0);
  TEST_CHECK(ml.items[0].diffuse_texopt.scale[0] == 2.0f);
  const char *foo = tobj_material_get_param_f(&ml.items[0], "foo");
  TEST_CHECK(foo && strcmp(foo, "bar baz") == 0);
  tobj_material_list_free_f(&ml);
}

static void test_io_callbacks(void) {
  const char *obj = "v 0 0 0\nv 1 0 0\nv 0 1 0\nf 1 2 3\n";
  mem_io mio;
  mio.data = (const uint8_t *)obj;
  mio.len = strlen(obj);
  mio.pos = 0;
  mio.chunk = 5;
  mio.closed = 0;
  tobj_io_callbacks io;
  io.read = mem_io_read;
  io.close = mem_io_close;
  io.user_data = &mio;
  tobj_load_config cfg = tobj_default_config();
  tobj_scene_f sc;
  tobj_result r = tobj_load_obj_from_io_f(&sc, &io, &cfg, NULL);
  TEST_CHECK(r == TOBJ_OK);
  TEST_CHECK(mio.closed == 1);
  TEST_CHECK(sc.num_shapes == 1);
  TEST_CHECK(sc.shapes[0].mesh.num_indices == 3);
  tobj_scene_free_f(&sc);
}

static void test_memory_io_embedded_nul(void) {
  tobj_scene_f sc;
  const char obj[] = "v 0 0 0\n\0\nv 1 0 0\nv 0 1 0\nf 1 2 3\n";
  tobj_load_config cfg = tobj_default_config();
  tobj_result r = load_memory_f((const uint8_t *)obj, sizeof(obj) - 1, &cfg, &sc);
  TEST_CHECK(r == TOBJ_OK);
  TEST_CHECK(sc.attrib.vertices.count == 9);
  TEST_CHECK(sc.num_shapes == 1);
  TEST_CHECK(sc.shapes[0].mesh.num_indices == 3);
  tobj_scene_free_f(&sc);
}

static void test_allocator_limit_failure(void) {
  const char *obj = "v 0 0 0\nv 1 0 0\nv 0 1 0\nf 1 2 3\n";
  tobj_load_config cfg = tobj_default_config();
  cfg.allocator = tobj_default_allocator();
  cfg.allocator.max_alloc_size = 16;
  tobj_scene_f sc;
  tobj_result r = load_memory_f((const uint8_t *)obj, strlen(obj), &cfg, &sc);
  TEST_CHECK(r == TOBJ_ERR_ALLOC);
  TEST_CHECK(sc.num_shapes == 0);
}

static void test_input_limit_failure(void) {
  const char *obj = "v 0 0 0\n";
  tobj_load_config cfg = tobj_default_config();
  cfg.max_input_bytes = 4;
  tobj_scene_f sc;
  tobj_result r = load_memory_f((const uint8_t *)obj, strlen(obj), &cfg, &sc);
  TEST_CHECK(r == TOBJ_ERR_LIMIT_EXCEEDED);
}

static void test_io_input_limit_exact_and_over(void) {
  const char *obj = "v 0 0 0\n";
  tobj_load_config cfg = tobj_default_config();
  cfg.max_input_bytes = strlen(obj);

  mem_io exact;
  exact.data = (const uint8_t *)obj;
  exact.len = strlen(obj);
  exact.pos = 0;
  exact.chunk = 3;
  exact.closed = 0;
  tobj_io_callbacks io;
  io.read = mem_io_read;
  io.close = mem_io_close;
  io.user_data = &exact;
  tobj_scene_f sc;
  tobj_result r = tobj_load_obj_from_io_f(&sc, &io, &cfg, NULL);
  TEST_CHECK(r == TOBJ_OK);
  TEST_CHECK(exact.closed == 1);
  tobj_scene_free_f(&sc);

  const char *too_big = "v 0 0 0\n# extra\n";
  mem_io over;
  over.data = (const uint8_t *)too_big;
  over.len = strlen(too_big);
  over.pos = 0;
  over.chunk = 0;
  over.closed = 0;
  io.user_data = &over;
  r = tobj_load_obj_from_io_f(&sc, &io, &cfg, NULL);
  TEST_CHECK(r == TOBJ_ERR_LIMIT_EXCEEDED);
  TEST_CHECK(over.closed == 1);
  TEST_CHECK(sc.num_shapes == 0);
}

static void test_io_callback_errors(void) {
  tobj_io_callbacks io;
  io.close = mem_io_close;

  mem_io state;
  state.data = NULL;
  state.len = 0;
  state.pos = 0;
  state.chunk = 0;
  state.closed = 0;
  io.user_data = &state;
  io.read = io_overreport_read;
  tobj_scene_f sc;
  tobj_result r = tobj_load_obj_from_io_f(&sc, &io, NULL, NULL);
  TEST_CHECK(r == TOBJ_ERR_IO);
  TEST_CHECK(state.closed == 1);

  state.closed = 0;
  io.read = io_error_read;
  r = tobj_load_obj_from_io_f(&sc, &io, NULL, NULL);
  TEST_CHECK(r == TOBJ_ERR_IO);
  TEST_CHECK(state.closed == 1);
}

static void test_invalid_allocator_rejected(void) {
  const char *obj = "v 0 0 0\n";
  tobj_load_config cfg = tobj_default_config();
  cfg.allocator = tobj_default_allocator();
  cfg.allocator.free = NULL;
  tobj_scene_f sc;
  tobj_result r = load_memory_f((const uint8_t *)obj, strlen(obj), &cfg, &sc);
  TEST_CHECK(r == TOBJ_ERR_INVALID_ARG);
  TEST_CHECK(sc.num_shapes == 0);
}

static void test_allocator_without_calloc_or_realloc(void) {
  const char *obj =
      "v 0 0 0\nv 1 0 0\nv 2 0 0\nv 3 0 0\nv 4 0 0\n"
      "v 5 0 0\nv 6 0 0\nv 7 0 0\nv 8 0 0\n"
      "f 1 2 3\nf 4 5 6\nf 7 8 9\n";
  tobj_load_config cfg = tobj_default_config();
  cfg.allocator = tobj_default_allocator();
  cfg.allocator.calloc = NULL;
  cfg.allocator.realloc = NULL;
  tobj_scene_f sc;
  tobj_result r = load_memory_f((const uint8_t *)obj, strlen(obj), &cfg, &sc);
  TEST_CHECK(r == TOBJ_OK);
  TEST_CHECK(sc.attrib.vertices.count == 27);
  TEST_CHECK(sc.shapes[0].mesh.num_indices == 9);
  tobj_scene_free_f(&sc);
}

typedef struct cb_rec {
  int idx[64];
  size_t nidx;
  size_t nv;
} cb_rec;

static void rec_vertex(void *ud, float x, float y, float z, float w) {
  (void)x; (void)y; (void)z; (void)w;
  ((cb_rec *)ud)->nv++;
}

static void rec_index(void *ud, const tobj_index *ix, int n) {
  cb_rec *r = (cb_rec *)ud;
  for (int i = 0; i < n && r->nidx < 64; i++)
    r->idx[r->nidx++] = ix[i].vertex_index;
}

static void test_callbacks_chunked(void) {
  static const char obj[] =
      "v 0 0 0\nv 1 0 0\nv 0 1 0\nf 1 2 3\n"
      "v 1 1 0\nf -3 -2 -1\nv 2 2 0\nf 1 -1 -2\n";
  tobj_callbacks_f cb;
  memset(&cb, 0, sizeof cb);
  cb.vertex_cb = rec_vertex;
  cb.index_cb = rec_index;

  cb_rec whole;
  memset(&whole, 0, sizeof whole);
  cb.user_data = &whole;
  TEST_CHECK(tobj_load_obj_with_callbacks_f((const uint8_t *)obj,
                                            sizeof obj - 1, &cb, NULL,
                                            NULL) == TOBJ_OK);
  TEST_CHECK(whole.nv == 5 && whole.nidx == 9);

  /* every newline-aligned split point must give identical results */
  for (size_t cut = 0; cut < sizeof obj - 1; cut++) {
    if (cut && obj[cut - 1] != '\n') continue;
    cb_rec part;
    tobj_stream_state st;
    memset(&part, 0, sizeof part);
    memset(&st, 0, sizeof st);
    cb.user_data = &part;
    TEST_CHECK(tobj_load_obj_with_callbacks_ex_f(
                   (const uint8_t *)obj, cut, &cb, NULL, NULL, &st) == TOBJ_OK);
    TEST_CHECK(tobj_load_obj_with_callbacks_ex_f(
                   (const uint8_t *)obj + cut, sizeof obj - 1 - cut, &cb, NULL,
                   NULL, &st) == TOBJ_OK);
    TEST_CHECK(st.num_v == 5);
    TEST_CHECK(part.nidx == whole.nidx);
    TEST_CHECK(memcmp(part.idx, whole.idx, whole.nidx * sizeof(int)) == 0);
    TEST_MSG("cut at %zu", cut);
  }
}

TEST_LIST = {
    {"corpus_loads", test_corpus_loads},
    {"both_precisions", test_both_precisions},
    {"core_load_flat_both_precisions", test_core_load_flat_both_precisions},
    {"quad_triangulation", test_quad_triangulation},
    {"no_triangulation", test_no_triangulation},
    {"tess_flags", test_tess_flags},
    {"tess_quality", test_tess_quality},
    {"negative_relative_index", test_negative_relative_index},
    {"bom_and_crlf", test_bom_and_crlf},
    {"vertex_colors", test_vertex_colors},
    {"color_fallback_white", test_color_fallback_white},
    {"lines_and_points", test_lines_and_points},
    {"degenerate_face_skipped", test_degenerate_face_skipped},
    {"empty_and_garbage", test_empty_and_garbage},
    {"mtl_standalone", test_mtl_standalone},
    {"io_callbacks", test_io_callbacks},
    {"callbacks_chunked", test_callbacks_chunked},
    {"memory_io_embedded_nul", test_memory_io_embedded_nul},
    {"allocator_limit_failure", test_allocator_limit_failure},
    {"input_limit_failure", test_input_limit_failure},
    {"io_input_limit_exact_and_over", test_io_input_limit_exact_and_over},
    {"io_callback_errors", test_io_callback_errors},
    {"invalid_allocator_rejected", test_invalid_allocator_rejected},
    {"allocator_without_calloc_or_realloc",
     test_allocator_without_calloc_or_realloc},
    {NULL, NULL}};
