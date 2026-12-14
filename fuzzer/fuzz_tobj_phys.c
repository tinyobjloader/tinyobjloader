/*
 * fuzz_tobj_phys.c -- libFuzzer/AFL entry for the physics sidecar reader.
 *
 * Build (libFuzzer):
 *   clang -std=c11 -g -O1 -fsanitize=address,undefined,fuzzer -I../src \
 *     fuzz_tobj_phys.c ../src/tobj_phys.c ../src/tiny_obj_c.c ../src/tobj_tess.c -lm \
 *     -o fuzz_tobj_phys
 * Run with the seed corpus:
 *   ./fuzz_tobj_phys corpus/phys
 *
 * Parses the input as a .phys document and as an OBJ, validates mesh
 * bindings against the input itself, and requires the canonical writer to be
 * a fixed point: write(parse(write(parse(x)))) == write(parse(x)).
 */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "tobj_phys.h"

static tobj_result self(void *user, const char *base, const char *relative,
                        tobj_mtl_source *out) {
  (void)base; (void)relative;
  *out = *(const tobj_mtl_source *)user;
  out->release = NULL;
  return TOBJ_OK;
}

static char *canonical(const tobj_phys_scene *s, size_t *len) {
  size_t n = tobj_phys_write(s, NULL, 0);
  if (n == SIZE_MAX) abort();
  char *text = malloc(n + 1);
  if (!text) return NULL;
  if (tobj_phys_write(s, text, n + 1) != n || text[n]) abort();
  *len = n;
  return text;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
  tobj_mtl_source input = {data, size, NULL, NULL};
  tobj_phys_config cfg = {0};
  cfg.resolve = self;
  cfg.user_data = &input;
  tobj_phys_error err;
  for (int obj = 0; obj < 2; ++obj) {
    tobj_phys_scene scene = {0};
    tobj_result r = obj
        ? tobj_phys_parse_obj(&scene, data, size, "fuzz.obj", &cfg, &err)
        : tobj_phys_parse(&scene, data, size, "fuzz.phys", &cfg, &err);
    if (r != TOBJ_OK) {
      if (scene.storage || !err.message) abort();
      continue;
    }
    (void)tobj_phys_validate_meshes(&scene, data, size, &cfg, &err);
    size_t n = 0, m = 0;
    char *first = canonical(&scene, &n);
    if (first && scene.count) {
      tobj_phys_scene again = {0};
      if (tobj_phys_parse(&again, first, n, scene.source, NULL, &err) == TOBJ_OK) {
        char *second = canonical(&again, &m);
        if (second && (m != n || memcmp(first, second, n))) abort();
        free(second);
      } else if (!scene.host) {
        abort();
      }
      tobj_phys_free(&again);
    }
    free(first);
    tobj_phys_free(&scene);
  }
  return 0;
}
