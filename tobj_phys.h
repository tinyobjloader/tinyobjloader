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

/* 'values' holds numeric fields in phys-obj.md text order; bit i of
 * 'present' is set when values[i] was given rather than '-'. Records are
 * sorted by kind, then key bytewise. refs index 'records', SIZE_MAX when the
 * token is '-' (world or default).
 *
 *   kind            id         mode     names[]                  refs[]
 *   body            body       motion
 *   mass            body                                         0 body
 *   material        material
 *   collider        collider   shape    0 owner, 1 material,     0 owner,
 *                                       2 asset, 3 object (mesh) 1 material
 *   joint           joint      type     0 body0, 1 body1         0, 1 bodies
 *   limit/dynamics  joint                                        0 joint
 *   drive           drive               0 joint                  0 joint
 *   mimic           joint               0 source                 0 joint,
 *                                                                1 source
 *   filter                     policy
 *   pair            collider0  action   0 collider1 (id <= it)   0, 1 */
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
 * are retained. Numbers are converted with correct rounding, independent of
 * the C locale. Zero config limits select 64 MiB of physics text, 4096-byte
 * lines and 100000 records. tobj_phys_parse_obj applies them to physics lines
 * only, skips geometry unread, returns an empty scene for an OBJ without
 * physics, and follows one 'physlib' line through the resolver. This module
 * needs a hosted libc. */
TOBJ_API tobj_result tobj_phys_parse(tobj_phys_scene *, const void *, size_t,
    const char *, const tobj_phys_config *, tobj_phys_error *);
TOBJ_API tobj_result tobj_phys_parse_obj(tobj_phys_scene *, const void *, size_t,
    const char *, const tobj_phys_config *, tobj_phys_error *);
/* Checks that each mesh collider names one 'o' block with faces in an asset
 * the C loader accepts. 'host_obj' is the hosting OBJ for asset "-". Each
 * asset is resolved once; mesh files use the loader's default limits. */
TOBJ_API tobj_result tobj_phys_validate_meshes(const tobj_phys_scene *,
    const void *host_obj, size_t host_len, const tobj_phys_config *,
    tobj_phys_error *);
/* Like snprintf: returns the full length excluding NUL (SIZE_MAX on
 * overflow) and NUL-terminates within 'cap' when buf is non-NULL. */
TOBJ_API size_t tobj_phys_write(const tobj_phys_scene *, char *, size_t);
TOBJ_API void tobj_phys_free(tobj_phys_scene *);

#ifdef __cplusplus
}
#endif
#endif
