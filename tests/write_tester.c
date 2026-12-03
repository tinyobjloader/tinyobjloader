/*
 * write_tester.c -- validates tobj_write (the canonical .obj writer) against
 * the loader and against the Lean specification (formal/Obj/Write.lean).
 *
 * Build (from repo root):
 *   cc -std=c11 -O1 -g -fsanitize=address,undefined -I. -DTOBJ_ENABLE_FILE_IO \
 *      tests/write_tester.c tobj_write.c tiny_obj_c.c tobj_tess.c -lm \
 *      -o tests/write_tester
 * Run from tests/ (model paths are relative to it).
 */
#include "tobj_write.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int failures;
#define CHECK(c)                                                            \
  do {                                                                      \
    if (!(c)) {                                                             \
      fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #c);          \
      failures++;                                                           \
    }                                                                       \
  } while (0)

static int eqb(const void *p, const void *q, size_t n) {
  return n == 0 || memcmp(p, q, n) == 0;
}

typedef struct mem_io {
  const uint8_t *data;
  size_t len;
  size_t pos;
} mem_io;

static tobj_result mem_io_read(void *ud, uint8_t *dst, size_t dst_size,
                               size_t *bytes_read) {
  mem_io *m = (mem_io *)ud;
  size_t left = m->len - m->pos;
  size_t n = left < dst_size ? left : dst_size;
  if (n) memcpy(dst, m->data + m->pos, n);
  m->pos += n;
  *bytes_read = n;
  return TOBJ_OK;
}

static tobj_result load_memory_f(const uint8_t *buf, size_t len,
                                 const tobj_load_config *cfg,
                                 tobj_scene_f *sc) {
  mem_io mem;
  mem.data = buf;
  mem.len = len;
  mem.pos = 0;
  tobj_io_callbacks io;
  io.read = mem_io_read;
  io.close = NULL;
  io.user_data = &mem;
  return tobj_load_obj_from_io_f(sc, &io, cfg, NULL);
}

static int scenes_equal(const tobj_scene_f *a, const tobj_scene_f *b) {
  if (a->attrib.vertices.count != b->attrib.vertices.count ||
      a->attrib.texcoords.count != b->attrib.texcoords.count ||
      a->attrib.normals.count != b->attrib.normals.count)
    return 0;
  if (!eqb(a->attrib.vertices.ptr, b->attrib.vertices.ptr,
           a->attrib.vertices.count * sizeof(float)) ||
      !eqb(a->attrib.texcoords.ptr, b->attrib.texcoords.ptr,
           a->attrib.texcoords.count * sizeof(float)) ||
      !eqb(a->attrib.normals.ptr, b->attrib.normals.ptr,
           a->attrib.normals.count * sizeof(float)))
    return 0;
  /* shapes with no faces are not written, so compare the non-empty ones */
  size_t ia = 0, ib = 0;
  for (;;) {
    while (ia < a->num_shapes && a->shapes[ia].mesh.num_faces == 0) ia++;
    while (ib < b->num_shapes && b->shapes[ib].mesh.num_faces == 0) ib++;
    if (ia == a->num_shapes || ib == b->num_shapes) break;
    const tobj_mesh_f *ma = &a->shapes[ia].mesh, *mb = &b->shapes[ib].mesh;
    if (ma->num_faces != mb->num_faces || ma->num_indices != mb->num_indices)
      return 0;
    if (!eqb(ma->num_face_vertices, mb->num_face_vertices,
             ma->num_faces * sizeof(unsigned)))
      return 0;
    if (!eqb(ma->smoothing_group_ids, mb->smoothing_group_ids,
             ma->num_faces * sizeof(unsigned)))
      return 0;
    for (size_t i = 0; i < ma->num_indices; i++)
      if (ma->indices[i].vertex_index != mb->indices[i].vertex_index ||
          ma->indices[i].texcoord_index != mb->indices[i].texcoord_index ||
          ma->indices[i].normal_index != mb->indices[i].normal_index)
        return 0;
    ia++;
    ib++;
  }
  return ia == a->num_shapes && ib == b->num_shapes;
}

static int roundtrip_text(const char *text, int triangulate, const char *label) {
  tobj_load_config cfg = tobj_default_config();
  cfg.triangulate = triangulate;
  tobj_scene_f a, b;
  memset(&a, 0, sizeof a);
  memset(&b, 0, sizeof b);
  tobj_result r = load_memory_f((const uint8_t *)text, strlen(text), &cfg, &a);
  if (r != TOBJ_OK) {
    fprintf(stderr, "load failed (%s)\n", label);
    return 0;
  }
  size_t need = tobj_write_obj_f(&a, NULL, 0);
  char *out = (char *)malloc(need + 1);
  size_t got = tobj_write_obj_f(&a, out, need + 1);
  int ok = got == need;
  r = load_memory_f((const uint8_t *)out, need, &cfg, &b);
  ok = ok && r == TOBJ_OK && scenes_equal(&a, &b);
  if (!ok) fprintf(stderr, "round trip mismatch (%s):\n%s\n", label, out);
  /* idempotence: writing the reloaded scene reproduces the same text */
  if (ok) {
    char *out2 = (char *)malloc(need + 1);
    size_t got2 = tobj_write_obj_f(&b, out2, need + 1);
    ok = got2 == need && memcmp(out, out2, need) == 0;
    free(out2);
  }
  free(out);
  tobj_scene_free_f(&a);
  tobj_scene_free_f(&b);
  return ok;
}

int main(void) {
  /* Byte-for-byte match with the Lean example
   *   writeObj [] [[0,0,0]] [] [] [⟨"a", [(0,-1,-1)x3], [3], [-1], [0]⟩]
   *   = "v 0 0 0\ng a\nusemtl\ns 0\nf 1 1 1\n"                           */
  {
    const char *src = "v 0 0 0\ng a\nf 1 1 1\n";
    tobj_load_config cfg = tobj_default_config();
    cfg.triangulate = false;
    tobj_scene_f sc;
    memset(&sc, 0, sizeof sc);
    CHECK(load_memory_f((const uint8_t *)src, strlen(src), &cfg, &sc) ==
          TOBJ_OK);
    char buf[128];
    size_t n = tobj_write_obj_f(&sc, buf, sizeof buf);
    const char *want = "v 0 0 0\ng a\nusemtl\ns 0\nf 1 1 1\n";
    CHECK(n == strlen(want) && strcmp(buf, want) == 0);
    /* truncation reports the full length and stays NUL terminated */
    char small[8];
    CHECK(tobj_write_obj_f(&sc, small, sizeof small) == strlen(want));
    CHECK(strlen(small) == sizeof small - 1);
    tobj_scene_free_f(&sc);
  }

  /* all four corner forms, negative (relative) indices, groups, smoothing */
  const char *mixed =
      "v 0 0 0\nv 1 0 0\nv 1 1 0\nv 0 1 0\n"
      "vt 0 0\nvt 1 0\nvt 1 1\nvt 0 1\n"
      "vn 0 0 1\nvn 0 0 -1\n"
      "g first\ns 1\nf 1 2 3 4\nf 1/1 2/2 3/3\nf 1//1 2//1 3//2\n"
      "o second\ns off\nf 1/1/1 2/2/1 3/3/2 4/4/2\nf -1 -2 -3\n";
  CHECK(roundtrip_text(mixed, 0, "mixed raw"));
  CHECK(roundtrip_text(mixed, 1, "mixed triangulated"));

  /* corpus models */
  const char *models[] = {"../models/cube.obj", "../models/cornell_box.obj",
                          "../models/cube-vertexcol.obj",
                          "../models/catmark_torus_creases0.obj"};
  for (size_t i = 0; i < sizeof models / sizeof *models; i++) {
    FILE *f = fopen(models[i], "rb");
    if (!f) continue;
    fseek(f, 0, SEEK_END);
    long len = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *txt = (char *)malloc((size_t)len + 1);
    size_t rd = fread(txt, 1, (size_t)len, f);
    txt[rd] = '\0';
    fclose(f);
    CHECK(roundtrip_text(txt, 0, models[i]));
    CHECK(roundtrip_text(txt, 1, models[i]));
    free(txt);
  }

  if (failures) {
    fprintf(stderr, "%d failure(s)\n", failures);
    return 1;
  }
  puts("write_tester: all checks passed");
  return 0;
}
