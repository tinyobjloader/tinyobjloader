/*
 * refine_obj -- remesh an OBJ's faces with tobj_refine and print the
 * result as OBJ (positions, texcoords, normals, triangles; materials and
 * groups are not carried over).
 *
 *   cc -std=c11 -O2 -DTOBJ_ENABLE_FILE_IO -I../.. -o refine_obj refine_obj.c \
 *      ../../tiny_obj_c.c ../../tobj_tess.c ../../tobj_refine.c -lm
 *   ./refine_obj [--shape] [--keep-boundary] <edge-length> in.obj > out.obj
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "tobj_refine.h"

int main(int argc, char **argv) {
  tobj_refine_options o = tobj_refine_default_options();
  int a = 1;
  for (; a < argc && argv[a][0] == '-' && argv[a][1] == '-'; a++) {
    if (!strcmp(argv[a], "--shape")) o.objective = TOBJ_REFINE_SHAPE;
    else if (!strcmp(argv[a], "--keep-boundary")) o.split_boundary = 0;
    else break;
  }
  if (argc - a != 2) {
    fprintf(stderr, "usage: %s [--shape] [--keep-boundary] <edge-length> in.obj\n", argv[0]);
    return 2;
  }
  o.target_edge = atof(argv[a]);
  tobj_load_config cfg = tobj_default_config();
  cfg.triangulate = false;
  tobj_scene_d sc;
  if (tobj_load_obj_from_file_d(&sc, argv[a + 1], &cfg, NULL) != TOBJ_OK) {
    fprintf(stderr, "cannot load %s\n", argv[a + 1]);
    return 1;
  }
  tobj_refine_mesh m;
  tobj_refine_report r;
  if (tobj_refine_scene_d(&sc, &o, &m, &r) != 0) {
    fprintf(stderr, "refinement failed\n");
    tobj_scene_free_d(&sc);
    return 1;
  }
  fprintf(stderr, "%zu faces: %zu refined, %zu small, %zu fallback; %zu new vertices, %zu triangles\n",
          r.faces, r.refined, r.small, r.fallback, r.vertices_added, m.num_triangles);
  for (size_t i = 0; i < m.num_positions; i++)
    printf("v %.9g %.9g %.9g\n", m.positions[3 * i], m.positions[3 * i + 1], m.positions[3 * i + 2]);
  for (size_t i = 0; i < m.num_texcoords; i++)
    printf("vt %.9g %.9g\n", m.texcoords[2 * i], m.texcoords[2 * i + 1]);
  for (size_t i = 0; i < m.num_normals; i++)
    printf("vn %.9g %.9g %.9g\n", m.normals[3 * i], m.normals[3 * i + 1], m.normals[3 * i + 2]);
  for (size_t t = 0; t < m.num_triangles; t++) {
    printf("f");
    for (int k = 0; k < 3; k++) {
      const tobj_index *ix = &m.indices[3 * t + k];
      printf(" %d/", ix->vertex_index + 1);
      if (ix->texcoord_index >= 0) printf("%d", ix->texcoord_index + 1);
      if (ix->normal_index >= 0) printf("/%d", ix->normal_index + 1);
    }
    printf("\n");
  }
  tobj_refine_mesh_free(&m);
  tobj_scene_free_d(&sc);
  return 0;
}
