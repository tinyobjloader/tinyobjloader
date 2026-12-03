/*
 * obj_dump.c -- print the canonical topology dump of an .obj file loaded by
 * tiny_obj_c without triangulation; identical format to formal/ObjDiff.lean
 * so the two can be diffed (formal/tools/objdiff.sh).
 *
 * cc -std=c11 -O1 -I. -DTOBJ_ENABLE_FILE_IO tests/obj_dump.c tiny_obj_c.c \
 *    tobj_tess.c -lm -o obj_dump
 */
#include "tiny_obj_c.h"

#include <stdio.h>
#include <string.h>

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: obj_dump FILE.obj\n");
    return 2;
  }
  tobj_load_config cfg = tobj_default_config();
  cfg.triangulate = false;
  tobj_scene_f sc;
  memset(&sc, 0, sizeof sc);
  tobj_result r = tobj_load_obj_from_file_f(&sc, argv[1], &cfg, NULL);
  if (r != TOBJ_OK) {
    fprintf(stderr, "load failed: %s\n", tobj_result_string(r));
    return 1;
  }
  for (size_t s = 0; s < sc.num_shapes; s++) {
    const tobj_mesh_f *m = &sc.shapes[s].mesh;
    if (m->num_faces == 0) continue; /* the model drops face-less shapes */
    /* The Lean model keeps names as space-joined tokens, so collapse runs of
     * blanks (the loader preserves the raw text between keyword and EOL). */
    printf("shape");
    {
      const char *nm = sc.shapes[s].name ? sc.shapes[s].name : "";
      int sep = 1;
      for (; *nm; nm++) {
        if (*nm == ' ' || *nm == '\t') {
          sep = 1;
        } else {
          if (sep) putchar(' ');
          sep = 0;
          putchar(*nm);
        }
      }
      if (sep && sc.shapes[s].name && !*sc.shapes[s].name) putchar(' ');
    }
    putchar('\n');
    size_t at = 0;
    for (size_t f = 0; f < m->num_faces; f++) {
      printf(" f");
      for (unsigned k = 0; k < m->num_face_vertices[f]; k++, at++)
        printf(" %d/%d/%d", m->indices[at].vertex_index,
               m->indices[at].texcoord_index, m->indices[at].normal_index);
      printf("\n");
    }
    printf(" sg");
    for (size_t f = 0; f < m->num_faces; f++)
      printf(" %u", m->smoothing_group_ids[f]);
    printf("\n");
  }
  tobj_scene_free_f(&sc);
  return 0;
}
