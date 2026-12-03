/*
 * scene_dump.c -- dump every field of a loaded scene (bit-exact reals) for
 * both precisions and triangulate on/off, plus diagnostics. Used to diff the
 * verified-core loader against the legacy dispatcher (-DTOBJ_FORCE_LEGACY).
 */
#include "tiny_obj_c.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void on_msg(void *ud, tobj_severity sev, size_t line, const char *m,
                   size_t n) {
  (void)ud;
  printf("diag %d %zu %.*s", (int)sev, line, (int)n, m);
}

static void put_f(float x) { uint32_t u; memcpy(&u, &x, 4); printf(" %08x", u); }
static void put_d(double x) { uint64_t u; memcpy(&u, &x, 8); printf(" %016llx", (unsigned long long)u); }
static void put_idx(const tobj_index *ix, size_t n) {
  for (size_t i = 0; i < n; i++)
    printf(" %d/%d/%d", ix[i].vertex_index, ix[i].texcoord_index, ix[i].normal_index);
  printf("\n");
}

static tobj_result resolver(void *ud, const char *name, tobj_mtl_source *out) {
  const char *dir = (const char *)ud;
  char path[4096];
  snprintf(path, sizeof path, "%s/%s", dir, name);
  FILE *fp = fopen(path, "rb");
  if (!fp) return TOBJ_ERR_NOT_FOUND;
  fseek(fp, 0, SEEK_END);
  long n = ftell(fp);
  fseek(fp, 0, SEEK_SET);
  uint8_t *d = (uint8_t *)malloc(n ? (size_t)n : 1);
  if (fread(d, 1, (size_t)n, fp) != (size_t)n) { fclose(fp); free(d); return TOBJ_ERR_IO; }
  fclose(fp);
  out->data = d;
  out->len = (size_t)n;
  out->release = NULL;
  return TOBJ_OK; /* leaked: test tool */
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

#define DUMP(SUF, PUT)                                                         \
  static void dump##SUF(const uint8_t *buf, size_t len, bool tri, char *dir) { \
    tobj_load_config cfg = tobj_default_config();                              \
    cfg.triangulate = tri;                                                     \
    cfg.mtl_resolver = resolver;                                               \
    cfg.mtl_resolver_user_data = dir;                                          \
    tobj_diag dg;                                                              \
    memset(&dg, 0, sizeof dg);                                                 \
    dg.on_message = on_msg;                                                    \
    tobj_scene##SUF sc;                                                        \
    mem_io mem = {buf, len, 0};                                                \
    tobj_io_callbacks io = {mem_io_read, NULL, &mem};                          \
    tobj_result r = tobj_load_obj_from_io##SUF(&sc, &io, &cfg, &dg);           \
    printf("== " #SUF " tri=%d result=%d\n", (int)tri, (int)r);                \
    if (r != TOBJ_OK) return;                                                  \
    const tobj_attrib##SUF *a = &sc.attrib;                                    \
    const tobj_real_buf##SUF *bufs[6] = {&a->vertices, &a->vertex_weights,     \
        &a->normals, &a->texcoords, &a->texcoord_ws, &a->colors};              \
    for (int k = 0; k < 6; k++) {                                              \
      printf("attr%d %zu", k, bufs[k]->count);                                 \
      for (size_t i = 0; i < bufs[k]->count; i++) PUT(bufs[k]->ptr[i]);        \
      printf("\n");                                                            \
    }                                                                          \
    printf("skin %zu\n", a->num_skin_weights);                                 \
    for (size_t i = 0; i < a->num_skin_weights; i++) {                         \
      printf(" vid %d n %zu", a->skin_weights[i].vertex_id,                    \
             a->skin_weights[i].num_weights);                                  \
      for (size_t j = 0; j < a->skin_weights[i].num_weights; j++) {            \
        printf(" %d", a->skin_weights[i].weights[j].joint_id);                 \
        PUT(a->skin_weights[i].weights[j].weight);                             \
      }                                                                        \
      printf("\n");                                                            \
    }                                                                          \
    printf("materials %zu\n", sc.num_materials);                               \
    for (size_t i = 0; i < sc.num_materials; i++)                              \
      printf(" mat %s\n", sc.materials[i].name);                               \
    printf("shapes %zu\n", sc.num_shapes);                                     \
    for (size_t s = 0; s < sc.num_shapes; s++) {                               \
      const tobj_shape##SUF *sh = &sc.shapes[s];                               \
      printf("shape '%s' faces %zu idx %zu\n", sh->name, sh->mesh.num_faces,   \
             sh->mesh.num_indices);                                            \
      put_idx(sh->mesh.indices, sh->mesh.num_indices);                         \
      for (size_t f = 0; f < sh->mesh.num_faces; f++)                          \
        printf(" %u:%d:%u", sh->mesh.num_face_vertices[f],                     \
               sh->mesh.material_ids[f], sh->mesh.smoothing_group_ids[f]);     \
      printf("\nlines %zu idx %zu\n", sh->lines.num_lines,                     \
             sh->lines.num_indices);                                           \
      put_idx(sh->lines.indices, sh->lines.num_indices);                       \
      for (size_t l = 0; l < sh->lines.num_lines; l++)                         \
        printf(" %d", sh->lines.num_line_vertices[l]);                         \
      printf("\npoints %zu\n", sh->points.num_indices);                        \
      put_idx(sh->points.indices, sh->points.num_indices);                     \
    }                                                                          \
    tobj_scene_free##SUF(&sc);                                                 \
  }
DUMP(_f, put_f)
DUMP(_d, put_d)

int main(int argc, char **argv) {
  if (argc != 2) return 2;
  FILE *fp = fopen(argv[1], "rb");
  if (!fp) return 1;
  fseek(fp, 0, SEEK_END);
  long n = ftell(fp);
  fseek(fp, 0, SEEK_SET);
  uint8_t *buf = (uint8_t *)malloc(n ? (size_t)n : 1);
  if (fread(buf, 1, (size_t)n, fp) != (size_t)n) return 1;
  fclose(fp);
  char dir[4096];
  snprintf(dir, sizeof dir, "%s", argv[1]);
  char *sl = strrchr(dir, '/');
  if (sl) *sl = 0; else strcpy(dir, ".");
  for (int t = 0; t < 2; t++) {
    dump_f(buf, (size_t)n, t != 0, dir);
    dump_d(buf, (size_t)n, t != 0, dir);
  }
  free(buf);
  return 0;
}
