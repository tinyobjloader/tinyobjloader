/*
 * tiny_obj_c.h -- Pure C11 Wavefront .obj / .mtl loader.
 *
 * A from-scratch C11 reimplementation of tinyobjloader. NOT header-only:
 * compile tiny_obj_c.c (and tobj_tess.c) and link against this header.
 *
 * Design goals: secure, portable, freestanding-capable, dependency-free,
 * fast, robust. Multithreading / SIMD / mmap / file I/O are opt-in behind
 * macros; the default build is scalar, single-threaded and libc-backed.
 *
 * Two precision families coexist in one build:
 *   - "_f" suffix : float positions/normals/texcoords/materials
 *   - "_d" suffix : double  ditto
 * Pick whichever you need at the call site, or define TOBJ_DEFAULT_DOUBLE to
 * make the unsuffixed convenience aliases map to the double family.
 *
 * SPDX-License-Identifier: MIT
 */
#ifndef TINY_OBJ_C_H_
#define TINY_OBJ_C_H_

#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>

/* ------------------------------------------------------------------------- */
/* Configuration macros (see plan / README):                                 */
/*                                                                           */
/*   TOBJ_NO_LIBC / TOBJ_FREESTANDING : forbid libc; caller must supply an   */
/*                                      allocator; no default file I/O.      */
/*   TOBJ_SCAN_DOUBLE_OVERRIDE(pp,end,out): optional bounded number scanner.  */
/*     Declare it before compiling the implementation; default is unchanged. */
/*   TOBJ_ENABLE_FILE_IO              : tobj_load_obj_from_file_* helpers.   */
/*   TOBJ_ENABLE_MMAP                 : use mmap / MapViewOfFile in file I/O. */
/*   TOBJ_ENABLE_MULTITHREADING       : parallel chunked parse.             */
/*   TOBJ_ENABLE_SIMD                 : SIMD newline scan.                   */
/*   TOBJ_DISABLE_FAST_FLOAT          : scalar fallback float parser.        */
/*   TOBJ_DEFAULT_DOUBLE              : unsuffixed aliases -> double family.  */
/* ------------------------------------------------------------------------- */

#if defined(TOBJ_FREESTANDING) && !defined(TOBJ_NO_LIBC)
#define TOBJ_NO_LIBC 1
#endif

#if defined(TOBJ_NO_LIBC) && (defined(TOBJ_ENABLE_FILE_IO) || defined(TOBJ_ENABLE_MMAP))
#error "TOBJ_NO_LIBC is incompatible with TOBJ_ENABLE_FILE_IO / TOBJ_ENABLE_MMAP"
#endif

#ifndef TOBJ_API
#define TOBJ_API extern
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* ======================================================================= */
/* Precision-independent types                                             */
/* ======================================================================= */

/* Result / status codes. TOBJ_OK is returned even when non-fatal warnings
 * were produced (parity with the historic loader returning `true` plus a warn
 * string). Any non-zero code is a hard failure; the output object is zeroed. */
typedef enum tobj_result {
  TOBJ_OK = 0,
  TOBJ_ERR_INVALID_ARG,
  TOBJ_ERR_ALLOC,
  TOBJ_ERR_OVERFLOW,
  TOBJ_ERR_PARSE,
  TOBJ_ERR_IO,
  TOBJ_ERR_NOT_FOUND,
  TOBJ_ERR_LIMIT_EXCEEDED,
  TOBJ_ERR_UNSUPPORTED
} tobj_result;

typedef enum tobj_severity {
  TOBJ_SEV_WARNING = 0,
  TOBJ_SEV_ERROR = 1
} tobj_severity;

/* Injectable allocator. If a config's allocator.alloc is NULL the default
 * libc allocator is used (only available when !TOBJ_NO_LIBC). `align` is a
 * power of two. calloc/realloc are optional; alloc and free are required for
 * custom allocators. max_alloc_size == 0 means "unbounded". */
typedef struct tobj_allocator {
  void *(*alloc)(void *ud, size_t size, size_t align);
  void *(*calloc)(void *ud, size_t count, size_t size, size_t align);
  void *(*realloc)(void *ud, void *ptr, size_t old_size, size_t new_size,
                   size_t align);
  void (*free)(void *ud, void *ptr, size_t size);
  size_t max_alloc_size;
  void *user_data;
} tobj_allocator;

#ifndef TOBJ_NO_LIBC
TOBJ_API tobj_allocator tobj_default_allocator(void);
#endif

/* Diagnostics sink. If on_message is non-NULL it is invoked per message and
 * nothing is aggregated. Otherwise messages are appended to the `warn`/`err`
 * buffers (allocated via the load config's allocator); free with
 * tobj_diag_free. A NULL tobj_diag* passed to a loader silences diagnostics. */
typedef struct tobj_diag {
  void (*on_message)(void *ud, tobj_severity sev, size_t line_no,
                     const char *msg, size_t msg_len);
  void *user_data;
  char *warn;
  size_t warn_len;
  char *err;
  size_t err_len;
} tobj_diag;

TOBJ_API void tobj_diag_free(tobj_diag *diag, const tobj_allocator *alloc);

/* Per-corner index triple. -1 means "not present". Precision-independent. */
typedef struct tobj_index {
  int vertex_index;
  int normal_index;
  int texcoord_index;
} tobj_index;

/* Key/value pair for material unknown_parameter maps (interned strings). */
typedef struct tobj_kv {
  const char *key;
  const char *value;
} tobj_kv;

typedef enum tobj_texture_type {
  TOBJ_TEXTURE_TYPE_NONE = 0,
  TOBJ_TEXTURE_TYPE_SPHERE,
  TOBJ_TEXTURE_TYPE_CUBE_TOP,
  TOBJ_TEXTURE_TYPE_CUBE_BOTTOM,
  TOBJ_TEXTURE_TYPE_CUBE_FRONT,
  TOBJ_TEXTURE_TYPE_CUBE_BACK,
  TOBJ_TEXTURE_TYPE_CUBE_LEFT,
  TOBJ_TEXTURE_TYPE_CUBE_RIGHT
} tobj_texture_type;

/* Free-form curve/surface type (cstype). */
typedef enum tobj_cstype {
  TOBJ_CSTYPE_NONE = 0,
  TOBJ_CSTYPE_BMATRIX,
  TOBJ_CSTYPE_BEZIER,
  TOBJ_CSTYPE_BSPLINE,
  TOBJ_CSTYPE_CARDINAL,
  TOBJ_CSTYPE_TAYLOR
} tobj_cstype;

/* Raw bytes for one .mtl source, produced by a material resolver. If
 * `release` is set the loader calls it once it is done with the bytes. */
typedef struct tobj_mtl_source {
  const uint8_t *data;
  size_t len;
  void (*release)(void *ud, const uint8_t *data, size_t len);
  void *release_ud;
} tobj_mtl_source;

/* Resolve a `mtllib` name to bytes. Return TOBJ_OK and fill *out, or
 * TOBJ_ERR_NOT_FOUND (treated as a warning by the loader). Called once per
 * distinct name encountered. Replaces the historic virtual MaterialReader. */
typedef tobj_result (*tobj_material_resolver)(void *ud, const char *mtllib_name,
                                              tobj_mtl_source *out);

/* Pull-style byte input. read returns TOBJ_OK and writes 0 bytes at EOF. The
 * loader owns neither callbacks nor user_data, but calls close when non-NULL. */
typedef struct tobj_io_callbacks {
  tobj_result (*read)(void *ud, uint8_t *dst, size_t dst_size,
                      size_t *bytes_read);
  void (*close)(void *ud);
  void *user_data;
} tobj_io_callbacks;

/* Running counts for tobj_load_obj_with_callbacks_ex (chunked parsing). */
typedef struct tobj_stream_state {
  size_t num_v;
  size_t num_vt;
  size_t num_vn;
  size_t num_lines;
} tobj_stream_state;

/* Load configuration (precision-independent: it has no real fields). */
typedef struct tobj_load_config {
  tobj_allocator allocator;     /* {0} -> default libc allocator */

  bool triangulate;             /* default true */
  bool store_vertex_colors;     /* default true */
  bool vertex_color_fallback;   /* fill missing colors with white; default true */
  bool parse_freeform;          /* parse cstype/curv/surf/...; default false */
  bool use_arena;               /* bulk-arena output; default false */

  int num_threads;              /* -1 auto, 0/1 single-threaded (MT builds) */

  /* Hard caps; 0 selects a built-in default. Exceeding -> LIMIT_EXCEEDED. */
  size_t max_vertices;
  size_t max_indices;
  size_t max_faces;
  size_t max_face_arity;
  size_t max_materials;
  size_t max_shapes;
  size_t max_line_bytes;
  size_t max_input_bytes;

  tobj_material_resolver mtl_resolver;
  void *mtl_resolver_user_data;

  /* TOBJ_TESS_FLAG_* (tobj_tess.h) for faces with more than three corners,
   * when triangulate is set; default 0 (adaptive: exact quad split, optimal
   * DP for small faces, exact ear clipping). TOBJ_TESS_FLAG_NO_DP skips the
   * DP; FORCE_FAN / ASSUME_CONVEX emit a fan from corner 0 (FORCE_FAN marks
   * the face degenerate). NORMAL_GIVEN is ignored. */
  uint32_t tess_flags;

  /* TOBJ_TESS_QUALITY_* (tobj_tess.h) for the same faces; default 0 keeps
   * the output above. SHAPE: near-equilateral (Delaunay flips); AREA: equal
   * areas; QUAD: SHAPE, with triangles paired into convex quads and flagged
   * in tobj_mesh.face_quad_pair. Uses about 63 bytes of scratch per corner
   * of the largest face. */
  uint32_t tess_quality;
} tobj_load_config;

TOBJ_API tobj_load_config tobj_default_config(void);

/* ======================================================================= */
/* Per-precision types and API (generated for _f and _d)                   */
/* ======================================================================= */

#define TOBJ_CAT_(a, b) a##b
#define TOBJ_CAT(a, b) TOBJ_CAT_(a, b)
/* Paste the active precision suffix (TOBJ_SUF) onto an identifier. */
#define TOBJ_T(name) TOBJ_CAT(name, TOBJ_SUF)

/* float family */
#define TOBJ_REAL float
#define TOBJ_SUF _f
#include "tiny_obj_c_pub.inc"
#undef TOBJ_REAL
#undef TOBJ_SUF

/* double family */
#define TOBJ_REAL double
#define TOBJ_SUF _d
#include "tiny_obj_c_pub.inc"
#undef TOBJ_REAL
#undef TOBJ_SUF

/* Convenience aliases for the default precision.
 *
 * IMPORTANT: type aliases are typedefs and function aliases are *function-like*
 * macros. Object-like macros sharing these base names would be expanded inside
 * TOBJ_T()/TOBJ_CAT() token-pasting (which fully expands its arguments) and
 * corrupt the suffixed identifiers in the implementation. Typedef names and
 * unparenthesized function-like macro names are not expanded there, so both
 * forms are safe. */
#ifdef TOBJ_DEFAULT_DOUBLE
typedef double tobj_real;
typedef tobj_real_buf_d tobj_real_buf;
typedef tobj_texture_option_d tobj_texture_option;
typedef tobj_material_d tobj_material;
typedef tobj_attrib_d tobj_attrib;
typedef tobj_mesh_d tobj_mesh;
typedef tobj_lines_d tobj_lines;
typedef tobj_points_d tobj_points;
typedef tobj_shape_d tobj_shape;
typedef tobj_scene_d tobj_scene;
typedef tobj_callbacks_d tobj_callbacks;
typedef tobj_material_list_d tobj_material_list;

#define tobj_load_obj_from_memory(...) tobj_load_obj_from_memory_d(__VA_ARGS__)
#define tobj_load_obj_from_file(...) tobj_load_obj_from_file_d(__VA_ARGS__)
#define tobj_load_obj_with_callbacks(...) \
  tobj_load_obj_with_callbacks_d(__VA_ARGS__)
#define tobj_load_obj_with_callbacks_ex(...) \
  tobj_load_obj_with_callbacks_ex_d(__VA_ARGS__)
#define tobj_load_obj_from_io(...) tobj_load_obj_from_io_d(__VA_ARGS__)
#define tobj_scene_free(...) tobj_scene_free_d(__VA_ARGS__)
#define tobj_parse_mtl_from_memory(...) tobj_parse_mtl_from_memory_d(__VA_ARGS__)
#define tobj_material_list_free(...) tobj_material_list_free_d(__VA_ARGS__)
#define tobj_material_get_param(...) tobj_material_get_param_d(__VA_ARGS__)
#else
typedef float tobj_real;
typedef tobj_real_buf_f tobj_real_buf;
typedef tobj_texture_option_f tobj_texture_option;
typedef tobj_material_f tobj_material;
typedef tobj_attrib_f tobj_attrib;
typedef tobj_mesh_f tobj_mesh;
typedef tobj_lines_f tobj_lines;
typedef tobj_points_f tobj_points;
typedef tobj_shape_f tobj_shape;
typedef tobj_scene_f tobj_scene;
typedef tobj_callbacks_f tobj_callbacks;
typedef tobj_material_list_f tobj_material_list;

#define tobj_load_obj_from_memory(...) tobj_load_obj_from_memory_f(__VA_ARGS__)
#define tobj_load_obj_from_file(...) tobj_load_obj_from_file_f(__VA_ARGS__)
#define tobj_load_obj_with_callbacks(...) \
  tobj_load_obj_with_callbacks_f(__VA_ARGS__)
#define tobj_load_obj_with_callbacks_ex(...) \
  tobj_load_obj_with_callbacks_ex_f(__VA_ARGS__)
#define tobj_load_obj_from_io(...) tobj_load_obj_from_io_f(__VA_ARGS__)
#define tobj_scene_free(...) tobj_scene_free_f(__VA_ARGS__)
#define tobj_parse_mtl_from_memory(...) tobj_parse_mtl_from_memory_f(__VA_ARGS__)
#define tobj_material_list_free(...) tobj_material_list_free_f(__VA_ARGS__)
#define tobj_material_get_param(...) tobj_material_get_param_f(__VA_ARGS__)
#endif

/* ======================================================================= */
/* Verified core API (precision-independent, allocation-free)              */
/* ======================================================================= */
/*
 * The OBJ geometry parser that tobj_load_obj_* is built on, exposed directly.
 * It is the code verified in formal/ (Lean 4): byte offsets into the input
 * instead of interior pointers, no allocator, no callbacks, no threads.
 *
 * Usage is two-pass:
 *   1. tobj_core_parse(buf, len, &lim, NULL, &counts)   -- count only
 *   2. allocate every array of tobj_core_out from `counts`, set its caps
 *   3. tobj_core_parse(buf, len, &lim, &out, &counts)   -- fill
 * Names (g/o, usemtl, mtllib) are returned as (offset, length) into `buf`.
 * Reals are parsed as double; positions/normals/... are stored as double.
 */

/* Warning codes recorded by the core (the loader turns them into text). */
typedef enum tobj_core_warn_code {
  TOBJ_CORE_W_FEW_V = 1,      /* 'v' with fewer than 3 components */
  TOBJ_CORE_W_BAD_INDEX = 2,  /* invalid vertex index in face/line/point */
  TOBJ_CORE_W_DEGEN_FACE = 3, /* face with < 3 corners (dropped) */
  TOBJ_CORE_W_DEGEN_LINE = 4  /* line with < 2 corners (dropped) */
} tobj_core_warn_code;

typedef enum tobj_core_event_kind {
  TOBJ_CORE_EV_MTLLIB = 1,
  TOBJ_CORE_EV_USEMTL = 2
} tobj_core_event_kind;

/* Record kinds of the output stream. */
typedef enum tobj_core_rec_kind {
  TOBJ_CORE_R_V = 1,   /* d[0..7] = up to 8 numbers (0 if absent), code = VF_* */
  TOBJ_CORE_R_VT = 2,  /* d[0..2] = u v w (0 if absent), code = VF_W if w */
  TOBJ_CORE_R_VN = 3,  /* d[0..2] = x y z (0 if absent) */
  TOBJ_CORE_R_FC = 4,  /* i[0..2] = vertex, normal, texcoord index (face corner) */
  TOBJ_CORE_R_F = 5,   /* end of face: code = arity, i[0] = all vertex indices in
                          [0, #v) (else fan fallback), u[0] = usemtl event + 1
                          (0 = none), u[1] = smoothing group, u[2] = line */
  TOBJ_CORE_R_LC = 6,  /* polyline corner (as FC) */
  TOBJ_CORE_R_L = 7,   /* end of polyline: code = corner count */
  TOBJ_CORE_R_PC = 8,  /* point (as FC) */
  TOBJ_CORE_R_SEG = 9, /* g / o: u[0] = name offset, u[1] = name length, u[2] = line */
  TOBJ_CORE_R_EV = 10, /* mtllib / usemtl: code = kind, u[0..1] = text, u[2] = line */
  TOBJ_CORE_R_W = 11,  /* warning: code = tobj_core_warn_code, u[0] = line */
  TOBJ_CORE_R_JW = 12, /* vw joint/weight: i[0] = joint, d[1] = weight */
  TOBJ_CORE_R_VW = 13, /* vw (after its JW records): code = negative?, u[0] =
                          |vertex id|, u[1] = number of JW records */
  TOBJ_CORE_R_T = 14,  /* `t` line verbatim: u[0] = offset, u[1] = length, u[2] = line */
  TOBJ_CORE_R_SKEL = 15 /* `skel_*` line verbatim: u[0] = offset, u[1] = length,
                           u[2] = line */
} tobj_core_rec_kind;

/* VF_* bits of R_V / R_VT */
#define TOBJ_CORE_VF_W 1u /* v: 4-number form (weight = d[3]); vt: 3rd number */
#define TOBJ_CORE_VF_C 2u /* v: 6/7-number form (color = d[3..5]) */

typedef struct tobj_core_limits {
  size_t vertices;   /* max 'v' lines */
  size_t arity;      /* max corners per face / line */
  size_t line_bytes; /* max bytes per line */
} tobj_core_limits;

/* One output record (112 bytes, no padding). */
typedef struct tobj_core_rec {
  uint32_t kind; /* tobj_core_rec_kind */
  uint32_t code;
  int32_t i[3];
  uint32_t pad;
  uint64_t u[3];
  double d[8];
} tobj_core_rec;

/* Parse an OBJ buffer into a stream of records. With out == NULL only
 * *nrec is produced; otherwise the first min(cap, *nrec) records are written
 * (call once with NULL, allocate *nrec records, call again). Returns TOBJ_OK,
 * TOBJ_ERR_LIMIT_EXCEEDED or TOBJ_ERR_PARSE (malformed vw); *err_line names
 * the offending line (0 if none). Names are (offset, length) into buf. */
TOBJ_API tobj_result tobj_core_parse(const uint8_t *buf, size_t len,
                                     const tobj_core_limits *lim,
                                     tobj_core_rec *out, size_t cap,
                                     size_t *nrec, size_t *err_line);

/* Parser state carried between consecutive newline-aligned windows of one
 * file. Zero-initialize it for the first window. */
typedef struct tobj_core_state {
  size_t nv, nvt, nvn; /* v / vt / vn seen so far (relative indices) */
  size_t nev;          /* material events so far */
  size_t line;         /* lines consumed so far */
  size_t cur_ev1;      /* active usemtl event + 1, 0 = none */
  uint32_t cur_sg;     /* smoothing group */
} tobj_core_state;

/* tobj_core_parse resumed from `in` (NULL = start of file). `buf` must start
 * at a line start and end just after a line terminator or at end of file.
 * Indices, event ids and *err_line are global; name offsets are relative to
 * `buf`. If `next` is non-NULL it receives the state after the window (also
 * on error). The byte-order mark is only skipped when in->line == 0. */
TOBJ_API tobj_result tobj_core_parse_ex(const uint8_t *buf, size_t len,
                                        const tobj_core_limits *lim,
                                        tobj_core_rec *out, size_t cap,
                                        size_t *nrec, size_t *err_line,
                                        const tobj_core_state *in,
                                        tobj_core_state *next);

/* Allocation-free flat loader: parse into caller-provided `rec`/`corners`/
 * `arity`/`posok`/`pts` buffers and return the parsed record stream.  This is
 * the allocation-free counterpart to the arena-backed scene loaders: all
 * buffers must be sized from a preceding NULL-output tobj_core_parse pass
 * (nrec records, 3*nfc corners, nf arity/posok entries, 3*nv reals). */
TOBJ_API tobj_result tobj_core_load_flat_f(const uint8_t *buf, size_t len,
                                           const tobj_core_limits *lim,
                                           tobj_core_rec *rec, size_t cap,
                                           int *corners, uint32_t *arity,
                                           uint8_t *posok, float *pts,
                                           size_t *nrec, size_t *err_line);
TOBJ_API tobj_result tobj_core_load_flat_d(const uint8_t *buf, size_t len,
                                           const tobj_core_limits *lim,
                                           tobj_core_rec *rec, size_t cap,
                                           int *corners, uint32_t *arity,
                                           uint8_t *posok, double *pts,
                                           size_t *nrec, size_t *err_line);

/* Single fuzz entry (uses the float family internally). */
TOBJ_API int tobj_fuzz_one(const uint8_t *data, size_t size);

/* Human-readable name for a result code (static storage). */
TOBJ_API const char *tobj_result_string(tobj_result r);

#ifdef __cplusplus
}
#endif

#endif /* TINY_OBJ_C_H_ */
