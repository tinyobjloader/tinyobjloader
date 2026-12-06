#ifndef TOBJ_PHYS_H_
#define TOBJ_PHYS_H_

#include "tiny_obj_c.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef enum tobj_phys_kind {
  TOBJ_PHYS_GRAVITY, TOBJ_PHYS_BODY, TOBJ_PHYS_MASS, TOBJ_PHYS_MATERIAL,
  TOBJ_PHYS_COLLIDER, TOBJ_PHYS_JOINT, TOBJ_PHYS_LIMIT,
  TOBJ_PHYS_JOINT_DYNAMICS, TOBJ_PHYS_DRIVE, TOBJ_PHYS_MIMIC,
  TOBJ_PHYS_FILTER, TOBJ_PHYS_PAIR
} tobj_phys_kind;

/* Field order follows phys-obj.md. 'id' is the first ID and 'mode' is the
 * record's enum token. 'names' holds the remaining references, then mesh
 * asset/object tokens. 'values' holds numeric fields in their text order. */
typedef struct tobj_phys_record {
  tobj_phys_kind kind;
  const char *id;
  const char *mode;
  const char *names[4];
  size_t refs[3]; /* index into records, SIZE_MAX for absent */
  double values[14];
  unsigned present; /* bit per populated value */
  size_t line;
} tobj_phys_record;

typedef struct tobj_phys_scene {
  const tobj_phys_record *records;
  size_t count;
  const char *source;
  const char *host;
  tobj_allocator allocator;
  void *storage;
  size_t storage_size;
} tobj_phys_scene;

typedef struct tobj_phys_error {
  const char *message;
  char source[256];
  size_t line;
} tobj_phys_error;

/* The resolver receives the declaring asset and the relative path verbatim. */
typedef tobj_result (*tobj_phys_resolver)(void *, const char *, const char *,
                                          tobj_mtl_source *);

typedef struct tobj_phys_config {
  tobj_allocator allocator;
  size_t max_bytes, max_line, max_records;
  tobj_phys_resolver resolve;
  void *user_data;
} tobj_phys_config;

/* Initialize with {0}, and free an existing result before parsing into it.
 * A successful parse owns its strings until tobj_phys_free. No input bytes
 * are retained. 'host_obj' is required only for mesh asset "-" bindings. */
TOBJ_API tobj_result tobj_phys_parse(tobj_phys_scene *, const void *, size_t,
    const char *, const tobj_phys_config *, tobj_phys_error *);
TOBJ_API tobj_result tobj_phys_parse_obj(tobj_phys_scene *, const void *, size_t,
    const char *, const tobj_phys_config *, tobj_phys_error *);
TOBJ_API tobj_result tobj_phys_validate_meshes(const tobj_phys_scene *,
    const void *host_obj, size_t host_len, const tobj_phys_config *,
    tobj_phys_error *);
/* Query with NULL. Returns bytes excluding NUL, or SIZE_MAX on overflow. */
TOBJ_API size_t tobj_phys_write(const tobj_phys_scene *, char *, size_t);
TOBJ_API void tobj_phys_free(tobj_phys_scene *);

#ifdef __cplusplus
}
#endif
#endif
