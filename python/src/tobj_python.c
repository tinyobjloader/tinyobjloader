/*
 * tobj_python.c -- CPython extension for the tinyobjloader C11 loader.
 *
 * The extension is deliberately dumb: it loads a scene, exposes every buffer
 * as a read-only memoryview (zero copy, buffer protocol) and returns plain
 * dicts. All ergonomics live in the pure-Python layer, and numpy is never
 * required. The two precision families follow the loader's own
 * TOBJ_REAL/TOBJ_SUF two-instantiation pattern.
 *
 * SPDX-License-Identifier: MIT
 */
#define PY_SSIZE_T_CLEAN
#include <Python.h>

#include "tiny_obj_c.h"
#include "tobj_tess.h"
#include "tobj_subd.h"
#include "tobj_skel.h"
#include "tobj_mtlx.h"
#include "tobj_write.h"

#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(_MSC_VER)
#include <intrin.h>
#endif

#ifndef TOBJ_PY_VERSION
#define TOBJ_PY_VERSION "0.0.0"
#endif

/* The single shared object of an .obj corner triple must be three ints. */
_Static_assert(sizeof(tobj_index) == 3 * sizeof(int),
               "tobj_index must be three contiguous ints");
_Static_assert(offsetof(tobj_index, vertex_index) == 0, "tobj_index layout");
_Static_assert(offsetof(tobj_index, normal_index) == sizeof(int),
               "tobj_index layout");
_Static_assert(offsetof(tobj_index, texcoord_index) == 2 * sizeof(int),
               "tobj_index layout");

/* 1 if *flag went from 0 to 1. Atomic: free-threaded builds have no GIL to
 * serialize the check and the set. */
static int tobj_py_try_acquire(volatile long *flag) {
#if defined(_MSC_VER) && !defined(__clang__)
  return _InterlockedCompareExchange(flag, 1, 0) == 0;
#else
  long expected = 0;
  return __atomic_compare_exchange_n(flag, &expected, 1, 0, __ATOMIC_ACQ_REL,
                                     __ATOMIC_ACQUIRE);
#endif
}

static void tobj_py_release(volatile long *flag) {
#if defined(_MSC_VER) && !defined(__clang__)
  _InterlockedExchange(flag, 0);
#else
  __atomic_store_n(flag, 0, __ATOMIC_RELEASE);
#endif
}

#define TOBJ_PY_CAT_(a, b) a##b
#define TOBJ_PY_CAT(a, b) TOBJ_PY_CAT_(a, b)
#define TOBJ_PY_FN(name) TOBJ_PY_CAT(name, TOBJ_SUF)

/* ------------------------------------------------------------------------- */
/* Small helpers                                                             */
/* ------------------------------------------------------------------------- */

static int tobj_py_set(PyObject *dict, const char *key, PyObject *value) {
  int rc;
  if (!value) return -1;
  rc = PyDict_SetItemString(dict, key, value);
  Py_DECREF(value);
  return rc;
}

/*
 * Zero-copy array export.
 *
 * PyMemoryView_FromBuffer() does not keep the exporter alive (the resulting
 * memoryview has no base object), so each view is built from a tiny heap type
 * that owns the scene capsule and implements bf_getbuffer. The memoryview then
 * holds a reference to the exporter, which holds the capsule, which owns the
 * scene arena -- so every view stays valid for as long as it is used.
 */
typedef struct tobj_py_buffer {
  PyObject_HEAD
  PyObject *owner;
  const void *ptr;
  Py_ssize_t len;   /* in bytes */
  Py_ssize_t count; /* in elements */
  Py_ssize_t itemsize;
  char format[2];
} tobj_py_buffer;

static int tobj_py_buffer_getbuffer(PyObject *self, Py_buffer *view, int flags) {
  tobj_py_buffer *buffer = (tobj_py_buffer *)self;
  if (PyBuffer_FillInfo(view, self, (void *)buffer->ptr, buffer->len, 1,
                        flags) < 0)
    return -1;
  view->itemsize = buffer->itemsize;
  /* A NULL format means "B"; it must agree with itemsize, so always set it. */
  view->format = buffer->format;
  /* PyBuffer_FillInfo assumes itemsize 1, so its shape is the byte length.
   * Report the element count instead. The view keeps `self` alive. */
  if (flags & PyBUF_ND) view->shape = &buffer->count;
  view->strides = NULL;
  return 0;
}

static void tobj_py_buffer_dealloc(PyObject *self) {
  tobj_py_buffer *buffer = (tobj_py_buffer *)self;
  PyTypeObject *type = Py_TYPE(self);
  Py_CLEAR(buffer->owner);
  PyObject_Free(self);
  /* Heap-type instances own a reference to their type. */
  Py_DECREF(type);
}

static PyObject *tobj_py_buffer_new(PyObject *type, PyObject *owner,
                                    const void *ptr, Py_ssize_t count,
                                    Py_ssize_t itemsize, const char *format) {
  tobj_py_buffer *buffer =
      (tobj_py_buffer *)PyType_GenericAlloc((PyTypeObject *)type, 0);
  if (!buffer) return NULL;
  Py_INCREF(owner);
  buffer->owner = owner;
  buffer->ptr = ptr;
  buffer->len = count * itemsize;
  buffer->count = count;
  buffer->itemsize = itemsize;
  buffer->format[0] = format[0];
  buffer->format[1] = '\0';
  return (PyObject *)buffer;
}

/* One-dimensional read-only memoryview over `count` elements. */
static PyObject *tobj_py_mv(PyObject *buffer_type, PyObject *owner,
                            const void *ptr, size_t count, size_t itemsize,
                            const char *format) {
  PyObject *exporter, *mv;
  if (!ptr || count == 0) return Py_NewRef(Py_None);
  if (count > (size_t)PY_SSIZE_T_MAX / itemsize) return PyErr_NoMemory();
  exporter = tobj_py_buffer_new(buffer_type, owner, ptr, (Py_ssize_t)count,
                                (Py_ssize_t)itemsize, format);
  if (!exporter) return NULL;
  mv = PyMemoryView_FromObject(exporter);
  Py_DECREF(exporter);
  return mv;
}

static PyObject *tobj_py_string(const char *s) {
  if (!s) return Py_NewRef(Py_None);
  return PyUnicode_FromString(s);
}

static PyObject *tobj_py_str_list(const char *const *items, size_t count) {
  PyObject *list;
  size_t i;
  if (count == 0) return PyList_New(0);
  list = PyList_New((Py_ssize_t)count);
  if (!list) return NULL;
  for (i = 0; i < count; i++) {
    PyObject *item = tobj_py_string(items[i]);
    if (!item) {
      Py_DECREF(list);
      return NULL;
    }
    if (PyList_SetItem(list, (Py_ssize_t)i, item) < 0) {
      Py_DECREF(item);
      Py_DECREF(list);
      return NULL;
    }
  }
  return list;
}

/* Split a NUL-terminated diagnostic buffer on '\n' into a list of strings. */
static PyObject *tobj_py_message_list(const char *text, size_t len) {
  PyObject *list = PyList_New(0);
  size_t start = 0;
  if (!list) return NULL;
  while (start < len) {
    size_t end = start;
    PyObject *line;
    while (end < len && text[end] != '\n') end++;
    if (end > start) {
      line = PyUnicode_FromStringAndSize(text + start, (Py_ssize_t)(end - start));
      if (!line || PyList_Append(list, line) < 0) {
        Py_XDECREF(line);
        Py_DECREF(list);
        return NULL;
      }
      Py_DECREF(line);
    }
    start = end + 1;
  }
  return list;
}

static PyObject *tobj_py_float(double v) { return PyFloat_FromDouble(v); }
static PyObject *tobj_py_int(long long v) { return PyLong_FromLongLong(v); }
static PyObject *tobj_py_bool(int v) { return PyBool_FromLong(v != 0); }

/* Raise the module's LoadError with the loader's message, trimmed, and an
 * optional context (the file being loaded). */
static PyObject *tobj_py_raise_load(PyObject *module, tobj_result r,
                                    const tobj_diag *diag,
                                    const char *context) {
  PyObject *exc = PyObject_GetAttrString(module, "LoadError");
  PyObject *detail = NULL, *message = NULL;
  const char *text = NULL;
  size_t len = 0;

  if (diag && diag->err && diag->err_len) {
    text = diag->err;
    len = diag->err_len;
    while (len && (text[len - 1] == '\n' || text[len - 1] == '\r' ||
                   text[len - 1] == ' ' || text[len - 1] == '\t'))
      len--;
  }
  if (!exc) {
    PyErr_Clear();
    exc = PyExc_RuntimeError;
    Py_INCREF(exc);
  }
  if (len)
    detail = PyUnicode_FromStringAndSize(text, (Py_ssize_t)len);
  else
    detail = PyUnicode_FromString(tobj_result_string(r));
  if (!detail) goto done;
  if (len && context)
    message = PyUnicode_FromFormat("%s: %U (while loading '%s')",
                                   tobj_result_string(r), detail, context);
  else if (len)
    message = PyUnicode_FromFormat("%s: %U", tobj_result_string(r), detail);
  else if (context)
    message = PyUnicode_FromFormat("%s (while loading '%s')",
                                   tobj_result_string(r), context);
  else
    message = PyUnicode_FromString(tobj_result_string(r));
  if (message) PyErr_SetObject(exc, message);

done:
  Py_XDECREF(message);
  Py_XDECREF(detail);
  Py_DECREF(exc);
  return NULL;
}

static const char *tobj_py_texture_type_name(tobj_texture_type type) {
  switch (type) {
    case TOBJ_TEXTURE_TYPE_NONE: return "none";
    case TOBJ_TEXTURE_TYPE_SPHERE: return "sphere";
    case TOBJ_TEXTURE_TYPE_CUBE_TOP: return "cube_top";
    case TOBJ_TEXTURE_TYPE_CUBE_BOTTOM: return "cube_bottom";
    case TOBJ_TEXTURE_TYPE_CUBE_FRONT: return "cube_front";
    case TOBJ_TEXTURE_TYPE_CUBE_BACK: return "cube_back";
    case TOBJ_TEXTURE_TYPE_CUBE_LEFT: return "cube_left";
    case TOBJ_TEXTURE_TYPE_CUBE_RIGHT: return "cube_right";
  }
  return "none";
}

static const char *tobj_py_tess_status_name(tobj_tess_status status) {
  switch (status) {
    case TOBJ_TESS_OK: return "ok";
    case TOBJ_TESS_DEGENERATE_BESTEFFORT: return "degenerate_besteffort";
    case TOBJ_TESS_INVALID: return "invalid";
    case TOBJ_TESS_OOM: return "oom";
  }
  return "invalid";
}

/* ------------------------------------------------------------------------- */
/* In-memory .mtl resolver (no Python calls while the GIL is released)       */
/* ------------------------------------------------------------------------- */

typedef struct tobj_py_mtl_entry {
  const char *name;
  size_t name_len;
  const uint8_t *data;
  size_t len;
  int any;
  Py_buffer view;
} tobj_py_mtl_entry;

typedef struct tobj_py_mtl_table {
  tobj_py_mtl_entry *items;
  size_t count;
  PyObject *keep;
} tobj_py_mtl_table;

static void tobj_py_mtl_table_clear(tobj_py_mtl_table *table) {
  size_t i;
  for (i = 0; i < table->count; i++)
    if (table->items[i].view.obj) PyBuffer_Release(&table->items[i].view);
  free(table->items);
  table->items = NULL;
  table->count = 0;
  Py_CLEAR(table->keep);
}

static int tobj_py_name_eq(const char *want, const char *name, size_t name_len) {
  size_t start = 0, i, n;
  if (!name) return 0;
  for (i = 0; i < name_len; i++)
    if (name[i] == '/' || name[i] == '\\') start = i + 1;
  n = name_len - start;
  if (strlen(want) != n) return 0;
  for (i = 0; i < n; i++) {
    unsigned char ca = (unsigned char)want[i];
    unsigned char cb = (unsigned char)name[start + i];
    if (ca >= 'A' && ca <= 'Z') ca = (unsigned char)(ca - 'A' + 'a');
    if (cb >= 'A' && cb <= 'Z') cb = (unsigned char)(cb - 'A' + 'a');
    if (ca != cb) return 0;
  }
  return 1;
}

static const char *tobj_py_basename(const char *path) {
  const char *base = path ? path : "";
  const char *p;
  for (p = base; *p; p++)
    if (*p == '/' || *p == '\\') base = p + 1;
  return base;
}

static tobj_result tobj_py_mtl_resolver(void *ud, const char *mtllib_name,
                                        tobj_mtl_source *out) {
  const tobj_py_mtl_table *table = (const tobj_py_mtl_table *)ud;
  const char *want = tobj_py_basename(mtllib_name);
  size_t i;
  for (i = 0; i < table->count; i++) {
    const tobj_py_mtl_entry *entry = &table->items[i];
    if (!entry->any && !tobj_py_name_eq(want, entry->name, entry->name_len))
      continue;
    out->data = entry->data;
    out->len = entry->len;
    out->release = NULL;
    out->release_ud = NULL;
    return TOBJ_OK;
  }
  return TOBJ_ERR_NOT_FOUND;
}

static int tobj_py_mtl_entry_fill(tobj_py_mtl_entry *entry, PyObject *name,
                                  PyObject *value) {
  if (name) {
    if (PyUnicode_Check(name)) {
      Py_ssize_t len;
      entry->name = PyUnicode_AsUTF8AndSize(name, &len);
      if (!entry->name) return -1;
      entry->name_len = (size_t)len;
    } else if (PyBytes_Check(name)) {
      entry->name = PyBytes_AsString(name);
      if (!entry->name) return -1;
      entry->name_len = (size_t)PyBytes_Size(name);
    } else {
      PyErr_SetString(PyExc_TypeError, "mtl names must be str or bytes");
      return -1;
    }
  } else {
    entry->any = 1;
  }
  if (PyUnicode_Check(value) || !PyObject_CheckBuffer(value)) {
    PyErr_SetString(PyExc_TypeError,
                    "mtl contents must be bytes-like (bytes, bytearray, ...)");
    return -1;
  }
  if (PyObject_GetBuffer(value, &entry->view, PyBUF_CONTIG_RO) < 0) return -1;
  entry->data = (const uint8_t *)entry->view.buf;
  entry->len = (size_t)entry->view.len;
  return 0;
}

static int tobj_py_mtl_table_build(PyObject *obj, tobj_py_mtl_table *table) {
  PyObject *keep = NULL, *items = NULL;
  Py_ssize_t count = 0, i;

  memset(table, 0, sizeof *table);
  if (!obj || obj == Py_None) return 0;
  if (PyUnicode_Check(obj)) {
    PyErr_SetString(PyExc_TypeError,
                    "mtl must be bytes-like or a mapping of name -> bytes");
    return -1;
  }
  /* Check the buffer protocol first: bytes and friends also answer
   * PyMapping_Check() (they implement subscript), but they are a raw blob. */
  if (PyObject_CheckBuffer(obj)) {
    table->items = (tobj_py_mtl_entry *)calloc(1, sizeof(*table->items));
    if (!table->items) {
      PyErr_NoMemory();
      return -1;
    }
    Py_INCREF(obj);
    table->keep = obj;
    table->count = 1;
    if (tobj_py_mtl_entry_fill(&table->items[0], NULL, obj) < 0) {
      tobj_py_mtl_table_clear(table);
      return -1;
    }
    return 0;
  } else if (PyMapping_Check(obj) && !PySequence_Check(obj)) {
    items = PyMapping_Items(obj);
    if (!items) return -1;
    keep = items;
    count = PyList_Size(items);
    if (count < 0) goto fail;
  } else if (PySequence_Check(obj)) {
    items = PySequence_Fast(obj, "mtl must be a mapping or a sequence of pairs");
    if (!items) return -1;
    keep = items;
    count = PySequence_Size(items);
    if (count < 0) goto fail;
  } else {
    PyErr_SetString(PyExc_TypeError,
                    "mtl must be bytes-like or a mapping of name -> bytes");
    return -1;
  }

  if (count == 0) {
    table->keep = keep;
    return 0;
  }
  table->items = (tobj_py_mtl_entry *)calloc((size_t)count,
                                            sizeof(*table->items));
  if (!table->items) {
    PyErr_NoMemory();
    goto fail;
  }
  table->count = (size_t)count;
  for (i = 0; i < count; i++) {
    PyObject *pair = PySequence_GetItem(keep, i);
    PyObject *name, *value;
    int rc;
    if (!pair) goto fail;
    if (!PySequence_Check(pair) || PySequence_Size(pair) != 2) {
      Py_DECREF(pair);
      PyErr_SetString(PyExc_TypeError,
                      "each mtl entry must be a (name, bytes) pair");
      goto fail;
    }
    name = PySequence_GetItem(pair, 0);
    value = PySequence_GetItem(pair, 1);
    if (!name || !value) {
      Py_XDECREF(name);
      Py_XDECREF(value);
      Py_DECREF(pair);
      goto fail;
    }
    rc = tobj_py_mtl_entry_fill(&table->items[i], name, value);
    Py_DECREF(name);
    Py_DECREF(value);
    Py_DECREF(pair);
    if (rc < 0) goto fail;
  }
  table->keep = keep;
  return 0;

fail:
  Py_XDECREF(keep);
  tobj_py_mtl_table_clear(table);
  return -1;
}

/* ------------------------------------------------------------------------- */
/* Tessellation output owner                                                 */
/* ------------------------------------------------------------------------- */

typedef struct tobj_py_tess_buffer {
  uint32_t *ptr;
} tobj_py_tess_buffer;

static void tobj_py_tess_buffer_destroy(PyObject *capsule) {
  tobj_py_tess_buffer *buffer =
      (tobj_py_tess_buffer *)PyCapsule_GetPointer(capsule,
                                                  "tinyobjloader.tessbuf");
  if (!buffer) {
    PyErr_Clear();
    return;
  }
  free(buffer->ptr);
  free(buffer);
}

static PyObject *tobj_py_tess_capsule(uint32_t *ptr) {
  tobj_py_tess_buffer *buffer;
  PyObject *capsule;
  buffer = (tobj_py_tess_buffer *)malloc(sizeof(*buffer));
  if (!buffer) return PyErr_NoMemory();
  buffer->ptr = ptr;
  capsule = PyCapsule_New(buffer, "tinyobjloader.tessbuf",
                          tobj_py_tess_buffer_destroy);
  if (!capsule) free(buffer);
  return capsule;
}

static void *tobj_py_tess_alloc(void *ud, size_t size) {
  (void)ud;
  return malloc(size ? size : 1);
}

static void tobj_py_tess_free(void *ud, void *ptr) {
  (void)ud;
  free(ptr);
}

static const tobj_tess_allocator tobj_py_tess_allocator = {
    tobj_py_tess_alloc, tobj_py_tess_free, NULL};

/* ------------------------------------------------------------------------- */
/* Per-precision binding (instantiated for float and double)                 */
/* ------------------------------------------------------------------------- */

#define TOBJ_REAL float
#define TOBJ_SUF _f
#define TOBJ_PY_FMT "f"
#define TOBJ_PY_CAPSULE "tinyobjloader.scene_f"
#include "tobj_py_load.inc"
#include "tobj_py_stream.inc"
#include "tobj_py_ext.inc"
#undef TOBJ_REAL
#undef TOBJ_SUF
#undef TOBJ_PY_FMT
#undef TOBJ_PY_CAPSULE

#define TOBJ_REAL double
#define TOBJ_SUF _d
#define TOBJ_PY_FMT "d"
#define TOBJ_PY_CAPSULE "tinyobjloader.scene_d"
#include "tobj_py_load.inc"
#include "tobj_py_stream.inc"
#include "tobj_py_ext.inc"
#undef TOBJ_REAL
#undef TOBJ_SUF
#undef TOBJ_PY_FMT
#undef TOBJ_PY_CAPSULE

/* ------------------------------------------------------------------------- */
/* Sequences of lines                                                        */
/* ------------------------------------------------------------------------- */

/*
 * Convert a Python sequence to a malloc'd array of C strings. `*keep` holds a
 * reference to the fast sequence so the UTF-8 pointers stay valid; the caller
 * frees the array and decrefs `*keep`.
 */
static int tobj_py_line_array(PyObject *obj, const char ***out, size_t *out_n,
                              PyObject **keep) {
  PyObject *seq;
  Py_ssize_t n, i;
  const char **array;

  *out = NULL;
  *out_n = 0;
  *keep = NULL;
  seq = PySequence_Fast(obj, "expected a sequence of strings");
  if (!seq) return -1;
  n = PySequence_Size(seq);
  if (n < 0) {
    Py_DECREF(seq);
    return -1;
  }
  if (n > 0) {
    array = (const char **)calloc((size_t)n, sizeof(*array));
    if (!array) {
      Py_DECREF(seq);
      PyErr_NoMemory();
      return -1;
    }
    for (i = 0; i < n; i++) {
      PyObject *item = PySequence_GetItem(seq, i);
      if (!item) goto fail;
      if (PyUnicode_Check(item)) {
        Py_ssize_t len;
        const char *s = PyUnicode_AsUTF8AndSize(item, &len);
        if (!s) {
          Py_DECREF(item);
          goto fail;
        }
        array[i] = s;
      } else if (PyBytes_Check(item)) {
        array[i] = PyBytes_AsString(item);
        if (!array[i]) {
          Py_DECREF(item);
          goto fail;
        }
      } else {
        Py_DECREF(item);
        PyErr_SetString(PyExc_TypeError,
                        "expected str or bytes in the line sequence");
        goto fail;
      }
      Py_DECREF(item);
    }
    *out = array;
    *out_n = (size_t)n;
  }
  *keep = seq;
  return 0;
fail:
  free(array);
  Py_DECREF(seq);
  return -1;
}

/* Read a contiguous buffer of 4-byte elements. */
static int tobj_py_get_32(PyObject *obj, Py_buffer *view, const char *what) {
  if (PyObject_GetBuffer(obj, view, PyBUF_CONTIG_RO) < 0) return -1;
  if (view->itemsize != 4 || view->len % 4 != 0) {
    PyBuffer_Release(view);
    PyErr_Format(PyExc_TypeError, "%s must be a contiguous array of 4-byte elements",
                 what);
    return -1;
  }
  return 0;
}

/* ------------------------------------------------------------------------- */
/* subd / skel / mtlx                                                        */
/* ------------------------------------------------------------------------- */

static const char *tobj_py_subd_scheme(int v) {
  switch (v) {
    case TOBJ_SUBD_CATMARK: return "catmark";
    case TOBJ_SUBD_LOOP: return "loop";
    case TOBJ_SUBD_BILINEAR: return "bilinear";
    default: return NULL;
  }
}

static const char *tobj_py_subd_crease_method(int v) {
  switch (v) {
    case TOBJ_SUBD_CREASE_NORMAL: return "normal";
    case TOBJ_SUBD_CREASE_CHAIKIN: return "chaikin";
    default: return NULL;
  }
}

static const char *tobj_py_subd_smooth(int v) {
  switch (v) {
    case TOBJ_SUBD_TRI_CATMARK: return "catmark";
    case TOBJ_SUBD_TRI_SMOOTH: return "smooth";
    default: return NULL;
  }
}

static PyObject *tobj_py_subd_analyze(PyObject *module, PyObject *args) {
  PyObject *lines_obj, *faces_obj, *corners_obj, *keep = NULL;
  Py_buffer faces = {0}, corners = {0};
  const char **lines = NULL;
  size_t num_lines = 0;
  size_t num_faces, num_corners, i;
  int *vertex_indices = NULL;
  tobj_subd subd;
  PyObject *result = NULL, *tmp;
  char *canonical = NULL;
  size_t canonical_len = 0;
  int rc;

  (void)module;
  if (!PyArg_ParseTuple(args, "OOO:subd_analyze", &lines_obj, &faces_obj,
                        &corners_obj))
    return NULL;
  memset(&subd, 0, sizeof subd);
  if (tobj_py_line_array(lines_obj, &lines, &num_lines, &keep) < 0) return NULL;
  if (tobj_py_get_32(faces_obj, &faces, "face_sizes") < 0) goto done;
  if (tobj_py_get_32(corners_obj, &corners, "corner_indices") < 0) goto done;
  if (corners.len % (3 * 4) != 0) {
    PyErr_SetString(PyExc_ValueError,
                    "corner_indices must be a flat array of (v, n, t) triples");
    goto done;
  }
  num_faces = (size_t)faces.len / 4;
  num_corners = (size_t)corners.len / 12;
  {
    /* tobj_subd_parse_lines() walks sum(face_sizes) corners of the index
     * array, so inconsistent inputs must be rejected here. */
    const unsigned int *sizes = (const unsigned int *)faces.buf;
    size_t sum = 0, k;
    for (k = 0; k < num_faces; k++) {
      if (sizes[k] > num_corners - sum) {
        PyErr_SetString(
            PyExc_ValueError,
            "face_sizes must sum to the number of corner index triples");
        goto done;
      }
      sum += sizes[k];
    }
    if (sum != num_corners) {
      PyErr_SetString(
          PyExc_ValueError,
          "face_sizes must sum to the number of corner index triples");
      goto done;
    }
  }
  if (num_corners) {
    const int *src = (const int *)corners.buf;
    vertex_indices = (int *)malloc(num_corners * sizeof(*vertex_indices));
    if (!vertex_indices) {
      PyErr_NoMemory();
      goto done;
    }
    for (i = 0; i < num_corners; i++) vertex_indices[i] = src[i * 3];
  }
  rc = tobj_subd_parse_lines(lines, num_lines, (const unsigned int *)faces.buf,
                             num_faces, vertex_indices, &subd);
  if (rc != 0) {
    PyErr_NoMemory();
    goto done;
  }
  result = PyDict_New();
  if (!result) goto done;
  if (tobj_py_set(result, "ok", tobj_py_bool(subd.ok)) < 0) goto fail;
  if (tobj_py_set(result, "errors", tobj_py_str_list((const char *const *)subd.errors, subd.num_errors)) < 0)
    goto fail;
  tmp = tobj_py_subd_scheme(subd.scheme) ? tobj_py_string(tobj_py_subd_scheme(subd.scheme))
                                         : Py_NewRef(Py_None);
  if (tobj_py_set(result, "scheme", tmp) < 0) goto fail;
  if (tobj_py_set(result, "scheme_id", tobj_py_int(subd.scheme)) < 0) goto fail;
  if (tobj_py_set(result, "interpolate_boundary",
                  subd.interp_boundary == TOBJ_SUBD_UNSET
                      ? Py_NewRef(Py_None)
                      : tobj_py_int(subd.interp_boundary)) < 0)
    goto fail;
  if (tobj_py_set(result, "fvar_interpolate_boundary",
                  subd.fvar_interp_boundary == TOBJ_SUBD_UNSET
                      ? Py_NewRef(Py_None)
                      : tobj_py_int(subd.fvar_interp_boundary)) < 0)
    goto fail;
  tmp = tobj_py_subd_crease_method(subd.crease_method)
            ? tobj_py_string(tobj_py_subd_crease_method(subd.crease_method))
            : Py_NewRef(Py_None);
  if (tobj_py_set(result, "crease_method", tmp) < 0) goto fail;
  tmp = tobj_py_subd_smooth(subd.smooth_triangles)
            ? tobj_py_string(tobj_py_subd_smooth(subd.smooth_triangles))
            : Py_NewRef(Py_None);
  if (tobj_py_set(result, "smooth_triangles", tmp) < 0) goto fail;

  tmp = PyList_New(0);
  if (!tmp) goto fail;
  for (i = 0; i < subd.num_creases; i++) {
    PyObject *item = Py_BuildValue("(nnd)", (Py_ssize_t)subd.creases[i].v0,
                                   (Py_ssize_t)subd.creases[i].v1,
                                   tobj_subd_sharpness(subd.creases[i].sharpness));
    if (!item || PyList_Append(tmp, item) < 0) {
      Py_XDECREF(item);
      Py_DECREF(tmp);
      goto fail;
    }
    Py_DECREF(item);
  }
  if (tobj_py_set(result, "creases", tmp) < 0) goto fail;

  tmp = PyList_New(0);
  if (!tmp) goto fail;
  for (i = 0; i < subd.num_corners; i++) {
    PyObject *item = Py_BuildValue("(nd)", (Py_ssize_t)subd.corners[i].v,
                                   tobj_subd_sharpness(subd.corners[i].sharpness));
    if (!item || PyList_Append(tmp, item) < 0) {
      Py_XDECREF(item);
      Py_DECREF(tmp);
      goto fail;
    }
    Py_DECREF(item);
  }
  if (tobj_py_set(result, "corners", tmp) < 0) goto fail;

  tmp = PyList_New(0);
  if (!tmp) goto fail;
  for (i = 0; i < subd.num_holes; i++) {
    PyObject *item = PyLong_FromSize_t(subd.holes[i]);
    if (!item || PyList_Append(tmp, item) < 0) {
      Py_XDECREF(item);
      Py_DECREF(tmp);
      goto fail;
    }
    Py_DECREF(item);
  }
  if (tobj_py_set(result, "holes", tmp) < 0) goto fail;
  if (tobj_py_set(result, "unknown", tobj_py_str_list((const char *const *)subd.unknown, subd.num_unknown)) < 0)
    goto fail;

  canonical = tobj_subd_to_lines(&subd, &canonical_len);
  tmp = canonical ? PyBytes_FromStringAndSize(canonical, (Py_ssize_t)canonical_len)
                  : PyBytes_FromStringAndSize("", 0);
  free(canonical);
  if (tobj_py_set(result, "canonical", tmp) < 0) goto fail;
  goto done;

fail:
  Py_CLEAR(result);
done:
  free(vertex_indices);
  free((void *)lines);
  Py_XDECREF(keep);
  if (faces.obj) PyBuffer_Release(&faces);
  if (corners.obj) PyBuffer_Release(&corners);
  tobj_subd_free(&subd);
  return result;
}

static PyObject *tobj_py_skel_analyze(PyObject *module, PyObject *args) {
  PyObject *lines_obj, *keep = NULL;
  long max_joint_id = -1;
  const char **lines = NULL;
  size_t num_lines = 0, i, j;
  tobj_skel skel;
  PyObject *result = NULL, *tmp;
  char *canonical = NULL;
  size_t canonical_len = 0;
  int rc;

  (void)module;
  if (!PyArg_ParseTuple(args, "Ol:skel_analyze", &lines_obj, &max_joint_id))
    return NULL;
  memset(&skel, 0, sizeof skel);
  if (tobj_py_line_array(lines_obj, &lines, &num_lines, &keep) < 0) return NULL;
  rc = tobj_skel_parse_lines(lines, num_lines, max_joint_id, &skel);
  if (rc != 0) {
    PyErr_NoMemory();
    goto done;
  }
  result = PyDict_New();
  if (!result) goto done;
  if (tobj_py_set(result, "ok", tobj_py_bool(skel.ok)) < 0) goto fail;
  if (tobj_py_set(result, "ext", tobj_py_bool(skel.ext)) < 0) goto fail;
  if (tobj_py_set(result, "errors", tobj_py_str_list((const char *const *)skel.errors, skel.num_errors)) < 0)
    goto fail;
  if (tobj_py_set(result, "lib", tobj_py_string(skel.lib)) < 0) goto fail;
  if (tobj_py_set(result, "lib_skeleton", tobj_py_string(skel.lib_skeleton)) < 0)
    goto fail;
  if (tobj_py_set(result, "anim", tobj_py_string(skel.anim)) < 0) goto fail;
  if (tobj_py_set(result, "anim_name", tobj_py_string(skel.anim_name)) < 0)
    goto fail;

  tmp = PyList_New(0);
  if (!tmp) goto fail;
  for (i = 0; i < skel.num_joints; i++) {
    const tobj_skel_joint *joint = &skel.joints[i];
    PyObject *item = PyDict_New();
    PyObject *matrix;
    if (!item) {
      Py_DECREF(tmp);
      goto fail;
    }
    if (tobj_py_set(item, "name", tobj_py_string(joint->name)) < 0 ||
        tobj_py_set(item, "parent", tobj_py_int(joint->parent)) < 0) {
      Py_DECREF(item);
      Py_DECREF(tmp);
      goto fail;
    }
    matrix = PyList_New(0);
    if (!matrix) {
      Py_DECREF(item);
      Py_DECREF(tmp);
      goto fail;
    }
    if (joint->bind) {
      for (j = 0; j < 16; j++) {
        PyObject *v = PyFloat_FromDouble(tobj_skel_number(joint->bind[j]));
        if (!v || PyList_Append(matrix, v) < 0) {
          Py_XDECREF(v);
          Py_DECREF(matrix);
          Py_DECREF(item);
          Py_DECREF(tmp);
          goto fail;
        }
        Py_DECREF(v);
      }
      if (tobj_py_set(item, "bind", matrix) < 0) {
        Py_DECREF(item);
        Py_DECREF(tmp);
        goto fail;
      }
    } else {
      Py_DECREF(matrix);
      if (tobj_py_set(item, "bind", Py_NewRef(Py_None)) < 0) {
        Py_DECREF(item);
        Py_DECREF(tmp);
        goto fail;
      }
    }
    matrix = PyList_New(0);
    if (!matrix) {
      Py_DECREF(item);
      Py_DECREF(tmp);
      goto fail;
    }
    if (joint->rest) {
      for (j = 0; j < 16; j++) {
        PyObject *v = PyFloat_FromDouble(tobj_skel_number(joint->rest[j]));
        if (!v || PyList_Append(matrix, v) < 0) {
          Py_XDECREF(v);
          Py_DECREF(matrix);
          Py_DECREF(item);
          Py_DECREF(tmp);
          goto fail;
        }
        Py_DECREF(v);
      }
      if (tobj_py_set(item, "rest", matrix) < 0) {
        Py_DECREF(item);
        Py_DECREF(tmp);
        goto fail;
      }
    } else {
      Py_DECREF(matrix);
      if (tobj_py_set(item, "rest", Py_NewRef(Py_None)) < 0) {
        Py_DECREF(item);
        Py_DECREF(tmp);
        goto fail;
      }
    }
    if (PyList_Append(tmp, item) < 0) {
      Py_DECREF(item);
      Py_DECREF(tmp);
      goto fail;
    }
    Py_DECREF(item);
  }
  if (tobj_py_set(result, "joints", tmp) < 0) goto fail;

  canonical = tobj_skel_to_lines(&skel, &canonical_len);
  tmp = canonical ? PyBytes_FromStringAndSize(canonical, (Py_ssize_t)canonical_len)
                  : PyBytes_FromStringAndSize("", 0);
  free(canonical);
  if (tobj_py_set(result, "canonical", tmp) < 0) goto fail;
  goto done;

fail:
  Py_CLEAR(result);
done:
  free((void *)lines);
  Py_XDECREF(keep);
  tobj_skel_free(&skel);
  return result;
}

static PyObject *tobj_py_text_argument(PyObject *obj, const char **out,
                                       Py_ssize_t *out_len) {
  if (PyUnicode_Check(obj)) {
    *out = PyUnicode_AsUTF8AndSize(obj, out_len);
    return *out ? (PyObject *)1 : NULL;
  }
  if (PyBytes_Check(obj)) {
    *out = PyBytes_AsString(obj);
    if (!*out) return NULL;
    *out_len = PyBytes_Size(obj);
    return (PyObject *)1;
  }
  PyErr_SetString(PyExc_TypeError, "expected str or bytes");
  return NULL;
}

static PyObject *tobj_py_mtlx_material_dict(const tobj_mtlx_material *m) {
  PyObject *d = PyDict_New();
  PyObject *list;
  size_t i;

  if (!d) return NULL;
  if (tobj_py_set(d, "name", tobj_py_string(m->name)) < 0 ||
      tobj_py_set(d, "ext", tobj_py_bool(m->ext)) < 0 ||
      tobj_py_set(d, "ok", tobj_py_bool(m->ok)) < 0 ||
      tobj_py_set(d, "errors", tobj_py_str_list((const char *const *)m->errors, m->num_errors)) < 0 ||
      tobj_py_set(d, "versions", tobj_py_str_list((const char *const *)m->versions, m->num_versions)) < 0 ||
      tobj_py_set(d, "includes", tobj_py_str_list((const char *const *)m->includes, m->num_includes)) < 0)
    goto fail;

  list = PyList_New(0);
  if (!list) goto fail;
  for (i = 0; i + 1 < m->num_surface; i += 2) {
    PyObject *pair = Py_BuildValue("(ss)", m->surface[i], m->surface[i + 1]);
    if (!pair || PyList_Append(list, pair) < 0) {
      Py_XDECREF(pair);
      Py_DECREF(list);
      goto fail;
    }
    Py_DECREF(pair);
  }
  if (tobj_py_set(d, "surface", list) < 0) goto fail;

  list = PyList_New(0);
  if (!list) goto fail;
  for (i = 0; i < m->num_nodes; i++) {
    PyObject *node = Py_BuildValue("{s:s,s:s,s:s}", "name", m->nodes[i].name,
                                   "category", m->nodes[i].category, "type",
                                   m->nodes[i].type);
    if (!node || PyList_Append(list, node) < 0) {
      Py_XDECREF(node);
      Py_DECREF(list);
      goto fail;
    }
    Py_DECREF(node);
  }
  if (tobj_py_set(d, "nodes", list) < 0) goto fail;

  list = PyList_New(0);
  if (!list) goto fail;
  for (i = 0; i < m->num_inputs; i++) {
    PyObject *input = Py_BuildValue("{s:s,s:s,s:s,s:s}", "node", m->inputs[i].node,
                                    "port", m->inputs[i].port, "type",
                                    m->inputs[i].type, "value", m->inputs[i].value);
    if (!input || PyList_Append(list, input) < 0) {
      Py_XDECREF(input);
      Py_DECREF(list);
      goto fail;
    }
    Py_DECREF(input);
  }
  if (tobj_py_set(d, "inputs", list) < 0) goto fail;

  list = PyList_New(0);
  if (!list) goto fail;
  for (i = 0; i < m->num_conns; i++) {
    PyObject *conn = Py_BuildValue("{s:s,s:s,s:s,s:s,s:s}", "src",
                                   m->conns[i].src, "dst", m->conns[i].dst,
                                   "port", m->conns[i].port, "type",
                                   m->conns[i].type, "src_out",
                                   m->conns[i].src_out ? m->conns[i].src_out
                                                       : "");
    if (!conn || PyList_Append(list, conn) < 0) {
      Py_XDECREF(conn);
      Py_DECREF(list);
      goto fail;
    }
    Py_DECREF(conn);
  }
  if (tobj_py_set(d, "conns", list) < 0) goto fail;

  list = PyList_New(0);
  if (!list) goto fail;
  for (i = 0; i < m->num_colorspaces; i++) {
    PyObject *cs = Py_BuildValue("{s:s,s:s,s:s}", "node",
                                 m->colorspaces[i].node, "port",
                                 m->colorspaces[i].port, "colorspace",
                                 m->colorspaces[i].colorspace);
    if (!cs || PyList_Append(list, cs) < 0) {
      Py_XDECREF(cs);
      Py_DECREF(list);
      goto fail;
    }
    Py_DECREF(cs);
  }
  if (tobj_py_set(d, "colorspaces", list) < 0) goto fail;
  return d;

fail:
  Py_DECREF(d);
  return NULL;
}

static PyObject *tobj_py_mtlx_parse(PyObject *module, PyObject *args) {
  PyObject *text_obj, *result = NULL, *list = NULL;
  const char *text;
  Py_ssize_t len;
  tobj_mtlx_doc doc;
  size_t i;

  (void)module;
  if (!PyArg_ParseTuple(args, "O:mtlx_parse", &text_obj)) return NULL;
  if (!tobj_py_text_argument(text_obj, &text, &len)) return NULL;
  memset(&doc, 0, sizeof doc);
  if (tobj_mtlx_parse(text, (size_t)len, &doc) != 0) return PyErr_NoMemory();
  result = PyDict_New();
  if (!result) goto done;
  list = PyList_New(0);
  if (!list) goto done;
  for (i = 0; i < doc.num_materials; i++) {
    PyObject *item = tobj_py_mtlx_material_dict(&doc.materials[i]);
    if (!item || PyList_Append(list, item) < 0) {
      Py_XDECREF(item);
      goto done;
    }
    Py_DECREF(item);
  }
  if (tobj_py_set(result, "materials", list) < 0) {
    list = NULL;
    Py_CLEAR(result);
  }
  list = NULL;
done:
  Py_XDECREF(list);
  tobj_mtlx_free(&doc);
  return result;
}

static PyObject *tobj_py_mtlx_render(PyObject *module, PyObject *args,
                                     PyObject *kwds) {
  static char *kwlist[] = {"text", "fmt", NULL};
  PyObject *text_obj, *out = NULL;
  const char *fmt = "xml";
  const char *text;
  Py_ssize_t len;
  tobj_mtlx_doc doc;
  char *rendered = NULL;
  size_t rendered_len = 0;

  (void)module;
  if (!PyArg_ParseTupleAndKeywords(args, kwds, "O|s:mtlx_render", kwlist,
                                   &text_obj, &fmt))
    return NULL;
  if (!tobj_py_text_argument(text_obj, &text, &len)) return NULL;
  memset(&doc, 0, sizeof doc);
  if (tobj_mtlx_parse(text, (size_t)len, &doc) != 0) return PyErr_NoMemory();
  if (strcmp(fmt, "xml") == 0)
    rendered = tobj_mtlx_to_xml(&doc, &rendered_len);
  else if (strcmp(fmt, "mtl") == 0)
    rendered = tobj_mtlx_to_mtl(&doc, &rendered_len);
  else if (strcmp(fmt, "dump") == 0)
    rendered = tobj_mtlx_dump(&doc, &rendered_len);
  else
    PyErr_Format(PyExc_ValueError, "unknown fmt %r (use 'xml', 'mtl' or 'dump')",
                 fmt);
  if (rendered)
    out = PyBytes_FromStringAndSize(rendered, (Py_ssize_t)rendered_len);
  else if (!PyErr_Occurred())
    PyErr_NoMemory();
  free(rendered);
  tobj_mtlx_free(&doc);
  return out;
}

/* ------------------------------------------------------------------------- */
/* Module                                                                    */
/* ------------------------------------------------------------------------- */

static PyMethodDef tobj_py_methods[] = {
    {"shape_f", shape_f, METH_VARARGS, "Build one shape dict (lazy)."},
    {"material_f", material_f, METH_VARARGS, "Build one material dict (lazy)."},
    {"merged_f", merged_f, METH_VARARGS,
     "Concatenate every shape's faces into contiguous arrays."},
    {"stream_new_f", (PyCFunction)(void (*)(void))stream_new_f,
     METH_VARARGS | METH_KEYWORDS, "Create a chunked-parse state."},
    {"stream_feed_f", stream_feed_f, METH_VARARGS,
     "Parse one newline-aligned window into zero-copy arrays."},
    {"load_from_memory_f", (PyCFunction)(void (*)(void))load_from_memory_f,
     METH_VARARGS | METH_KEYWORDS, "Load an .obj buffer into a raw scene dict (float32)."},
    {"load_from_file_f", (PyCFunction)(void (*)(void))load_from_file_f,
     METH_VARARGS | METH_KEYWORDS, "Load an .obj file into a raw scene dict (float32)."},
    {"parse_mtl_f", (PyCFunction)(void (*)(void))parse_mtl_f, METH_VARARGS,
     "Parse a .mtl buffer into a list of raw material dicts (float32)."},
    {"tess_polygon_f", (PyCFunction)(void (*)(void))tess_polygon_f,
     METH_VARARGS | METH_KEYWORDS, "Triangulate one polygon ring (float32)."},
    {"write_obj_f", (PyCFunction)(void (*)(void))write_obj_f, METH_VARARGS,
     "Write a loaded scene as canonical .obj text (float32)."},

    {"shape_d", shape_d, METH_VARARGS, "Build one shape dict (lazy)."},
    {"material_d", material_d, METH_VARARGS, "Build one material dict (lazy)."},
    {"merged_d", merged_d, METH_VARARGS,
     "Concatenate every shape's faces into contiguous arrays."},
    {"stream_new_d", (PyCFunction)(void (*)(void))stream_new_d,
     METH_VARARGS | METH_KEYWORDS, "Create a chunked-parse state."},
    {"stream_feed_d", stream_feed_d, METH_VARARGS,
     "Parse one newline-aligned window into zero-copy arrays."},
    {"load_from_memory_d", (PyCFunction)(void (*)(void))load_from_memory_d,
     METH_VARARGS | METH_KEYWORDS, "Load an .obj buffer into a raw scene dict (float64)."},
    {"load_from_file_d", (PyCFunction)(void (*)(void))load_from_file_d,
     METH_VARARGS | METH_KEYWORDS, "Load an .obj file into a raw scene dict (float64)."},
    {"parse_mtl_d", (PyCFunction)(void (*)(void))parse_mtl_d, METH_VARARGS,
     "Parse a .mtl buffer into a list of raw material dicts (float64)."},
    {"tess_polygon_d", (PyCFunction)(void (*)(void))tess_polygon_d,
     METH_VARARGS | METH_KEYWORDS, "Triangulate one polygon ring (float64)."},
    {"write_obj_d", (PyCFunction)(void (*)(void))write_obj_d, METH_VARARGS,
     "Write a loaded scene as canonical .obj text (float64)."},

    {"subd_analyze", tobj_py_subd_analyze, METH_VARARGS,
     "Parse and check subdivision tags against a mesh."},
    {"skel_analyze", tobj_py_skel_analyze, METH_VARARGS,
     "Parse and check skeleton lines against the skinning joint ids."},
    {"mtlx_parse", tobj_py_mtlx_parse, METH_VARARGS,
     "Parse MaterialX-in-MTL text into a raw document dict."},
    {"mtlx_render", (PyCFunction)(void (*)(void))tobj_py_mtlx_render,
     METH_VARARGS | METH_KEYWORDS,
     "Parse MaterialX-in-MTL text and render it as 'xml', 'mtl' or 'dump'."},
    {NULL, NULL, 0, NULL}};

static PyType_Slot tobj_py_buffer_slots[] = {
    {Py_tp_dealloc, (void *)tobj_py_buffer_dealloc},
    {Py_bf_getbuffer, (void *)tobj_py_buffer_getbuffer},
    {0, NULL}};

static PyType_Spec tobj_py_buffer_spec = {
    "tinyobjloader._core._Buffer",
    sizeof(tobj_py_buffer),
    0,
    Py_TPFLAGS_DEFAULT,
    tobj_py_buffer_slots,
};

static int tobj_py_module_exec(PyObject *module) {
  PyObject *exc, *buffer_type;

  if (PyModule_AddFunctions(module, tobj_py_methods) < 0) return -1;
  if (PyModule_AddStringConstant(module, "__version__", TOBJ_PY_VERSION) < 0)
    return -1;

  buffer_type = PyType_FromSpec(&tobj_py_buffer_spec);
  if (!buffer_type) return -1;
  if (PyModule_AddObject(module, "_Buffer", buffer_type) < 0) {
    Py_DECREF(buffer_type);
    return -1;
  }

  exc = PyErr_NewException("tinyobjloader.LoadError", PyExc_Exception, NULL);
  if (!exc) return -1;
  if (PyModule_AddObject(module, "LoadError", exc) < 0) {
    Py_DECREF(exc);
    return -1;
  }
  return 0;
}

static PyModuleDef_Slot tobj_py_slots[] = {
    {Py_mod_exec, tobj_py_module_exec},
#if !defined(TOBJ_PY_LIMITED_API) && PY_VERSION_HEX >= 0x030D0000
    {Py_mod_gil, Py_MOD_GIL_NOT_USED},
#endif
    {0, NULL}};

static struct PyModuleDef tobj_py_module = {
    PyModuleDef_HEAD_INIT,
    "tinyobjloader._core",
    "C11 loader core for tinyobjloader: raw scene dicts and zero-copy buffers.",
    0,
    NULL,
    tobj_py_slots,
    NULL,
    NULL,
    NULL,
};

PyMODINIT_FUNC PyInit__core(void) { return PyModuleDef_Init(&tobj_py_module); }
