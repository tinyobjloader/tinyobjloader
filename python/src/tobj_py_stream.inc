/*
 * tobj_py_stream.inc -- chunked (streaming) parsing, per precision.
 *
 * Included from tobj_python.c after tobj_py_load.inc. The Python layer reads
 * the file in newline-aligned windows and feeds each one here; the state
 * capsule carries the running vertex counts (for relative indices) and the
 * material / group name tables across calls, so memory stays proportional to
 * one window instead of the whole file.
 */

typedef struct TOBJ_PY_FN(grow) {
  void *ptr;
  size_t len; /* elements */
  size_t cap; /* elements */
} TOBJ_PY_FN(grow_t);

static int TOBJ_PY_FN(grow_reserve)(TOBJ_PY_FN(grow_t) *g, size_t extra,
                                    size_t itemsize) {
  size_t want = g->len + extra, cap;
  void *p;
  if (want < g->len) return -1;
  if (want <= g->cap) return 0;
  cap = g->cap ? g->cap : 1024;
  while (cap < want) {
    if (cap > ((size_t)-1) / 2 / itemsize) return -1;
    cap *= 2;
  }
  p = realloc(g->ptr, cap * itemsize);
  if (!p) return -1;
  g->ptr = p;
  g->cap = cap;
  return 0;
}

typedef struct TOBJ_PY_FN(names) {
  char **items;
  size_t count, cap;
  size_t *slots; /* open addressing: index + 1, 0 = empty */
  size_t nslots;
} TOBJ_PY_FN(names_t);

static size_t TOBJ_PY_FN(name_hash)(const char *s) {
  size_t h = (size_t)1469598103934665603ULL;
  while (*s) {
    h ^= (unsigned char)*s++;
    h *= (size_t)1099511628211ULL;
  }
  return h;
}

static void TOBJ_PY_FN(names_free)(TOBJ_PY_FN(names_t) *n) {
  size_t i;
  for (i = 0; i < n->count; i++) free(n->items[i]);
  free(n->items);
  free(n->slots);
  memset(n, 0, sizeof *n);
}

static int TOBJ_PY_FN(names_rehash)(TOBJ_PY_FN(names_t) *n, size_t nslots) {
  size_t *slots = (size_t *)calloc(nslots, sizeof(size_t)), i;
  if (!slots) return -1;
  for (i = 0; i < n->count; i++) {
    size_t h = TOBJ_PY_FN(name_hash)(n->items[i]) & (nslots - 1);
    while (slots[h]) h = (h + 1) & (nslots - 1);
    slots[h] = i + 1;
  }
  free(n->slots);
  n->slots = slots;
  n->nslots = nslots;
  return 0;
}

/* Index of `name`, inserting it if new. -1 on allocation failure. */
static long TOBJ_PY_FN(names_intern)(TOBJ_PY_FN(names_t) *n, const char *name) {
  size_t h, len;
  char *copy;
  if (n->nslots == 0 && TOBJ_PY_FN(names_rehash)(n, 64) < 0) return -1;
  h = TOBJ_PY_FN(name_hash)(name) & (n->nslots - 1);
  while (n->slots[h]) {
    size_t i = n->slots[h] - 1;
    if (strcmp(n->items[i], name) == 0) return (long)i;
    h = (h + 1) & (n->nslots - 1);
  }
  if (n->count == n->cap) {
    size_t cap = n->cap ? n->cap * 2 : 16;
    char **items = (char **)realloc(n->items, cap * sizeof(char *));
    if (!items) return -1;
    n->items = items;
    n->cap = cap;
  }
  len = strlen(name);
  copy = (char *)malloc(len + 1);
  if (!copy) return -1;
  memcpy(copy, name, len + 1);
  n->items[n->count] = copy;
  n->slots[h] = n->count + 1;
  n->count++;
  if (n->count * 2 > n->nslots &&
      TOBJ_PY_FN(names_rehash)(n, n->nslots * 2) < 0)
    return -1;
  return (long)(n->count - 1);
}

/* One fed window's output. Owned by a capsule; memoryviews keep it alive. */
typedef struct TOBJ_PY_FN(chunk) {
  TOBJ_PY_FN(grow_t) vertices;  /* TOBJ_REAL x3 */
  TOBJ_PY_FN(grow_t) colors;    /* TOBJ_REAL x3, parallel to vertices */
  TOBJ_PY_FN(grow_t) normals;   /* TOBJ_REAL x3 */
  TOBJ_PY_FN(grow_t) texcoords; /* TOBJ_REAL x2 */
  TOBJ_PY_FN(grow_t) indices;   /* tobj_index */
  TOBJ_PY_FN(grow_t) arity;     /* uint32 */
  TOBJ_PY_FN(grow_t) material_ids; /* int32 */
  TOBJ_PY_FN(grow_t) group_ids;    /* int32 */
  int any_color;
} TOBJ_PY_FN(chunk_t);

static void TOBJ_PY_FN(chunk_free)(TOBJ_PY_FN(chunk_t) *c) {
  if (!c) return;
  free(c->vertices.ptr);
  free(c->colors.ptr);
  free(c->normals.ptr);
  free(c->texcoords.ptr);
  free(c->indices.ptr);
  free(c->arity.ptr);
  free(c->material_ids.ptr);
  free(c->group_ids.ptr);
  free(c);
}

static void TOBJ_PY_FN(chunk_destroy)(PyObject *capsule) {
  TOBJ_PY_FN(chunk_free)(
      (TOBJ_PY_FN(chunk_t) *)PyCapsule_GetPointer(capsule, NULL));
}

typedef struct TOBJ_PY_FN(stream) {
  tobj_stream_state st;
  int triangulate;
  int vertex_color;
  long material_id;
  long group_id;
  TOBJ_PY_FN(names_t) materials;
  TOBJ_PY_FN(names_t) groups;
  /* per-feed scratch */
  TOBJ_PY_FN(chunk_t) *chunk;
  int failed;
  /* A failed feed may have interned names or moved the ids, so the state is
   * no longer consistent with what Python has seen; refuse further feeds. */
  int poisoned;
  /* Set while a feed runs (the parse releases the GIL); concurrent feeds on
   * one state are rejected instead of racing on `chunk`. */
  volatile long busy;
} TOBJ_PY_FN(stream_t);

static void TOBJ_PY_FN(stream_destroy)(PyObject *capsule) {
  TOBJ_PY_FN(stream_t) *s = (TOBJ_PY_FN(stream_t) *)PyCapsule_GetPointer(
      capsule, TOBJ_PY_CAPSULE ".stream");
  if (!s) {
    PyErr_Clear();
    return;
  }
  TOBJ_PY_FN(names_free)(&s->materials);
  TOBJ_PY_FN(names_free)(&s->groups);
  free(s);
}

#define TOBJ_PY_PUSH(g, type, n, s)                                         \
  (TOBJ_PY_FN(grow_reserve)(&(g), (n), sizeof(type)) < 0                    \
       ? ((s)->failed = 1, (type *)NULL)                                    \
       : ((g).len += (n), (type *)(g).ptr + (g).len - (n)))

static void TOBJ_PY_FN(scb_vertex_color)(void *ud, TOBJ_REAL x, TOBJ_REAL y,
                                         TOBJ_REAL z, TOBJ_REAL r, TOBJ_REAL g,
                                         TOBJ_REAL b, bool has_color) {
  TOBJ_PY_FN(stream_t) *s = (TOBJ_PY_FN(stream_t) *)ud;
  TOBJ_PY_FN(chunk_t) *c = s->chunk;
  TOBJ_REAL *v = TOBJ_PY_PUSH(c->vertices, TOBJ_REAL, 3, s);
  if (!v) return;
  v[0] = x;
  v[1] = y;
  v[2] = z;
  if (!s->vertex_color) return;
  if (has_color && !c->any_color) {
    /* First colored vertex: backfill white for the ones before it. */
    size_t before = c->vertices.len / 3 - 1, i;
    TOBJ_REAL *w = TOBJ_PY_PUSH(c->colors, TOBJ_REAL, before * 3, s);
    if (!w && before) return;
    for (i = 0; i < before * 3; i++) w[i] = (TOBJ_REAL)1;
    c->any_color = 1;
  }
  if (c->any_color) {
    TOBJ_REAL *col = TOBJ_PY_PUSH(c->colors, TOBJ_REAL, 3, s);
    if (!col) return;
    col[0] = r;
    col[1] = g;
    col[2] = b;
  }
}

static void TOBJ_PY_FN(scb_normal)(void *ud, TOBJ_REAL x, TOBJ_REAL y,
                                   TOBJ_REAL z) {
  TOBJ_PY_FN(stream_t) *s = (TOBJ_PY_FN(stream_t) *)ud;
  TOBJ_REAL *v = TOBJ_PY_PUSH(s->chunk->normals, TOBJ_REAL, 3, s);
  if (!v) return;
  v[0] = x;
  v[1] = y;
  v[2] = z;
}

static void TOBJ_PY_FN(scb_texcoord)(void *ud, TOBJ_REAL u, TOBJ_REAL v,
                                     TOBJ_REAL w) {
  TOBJ_PY_FN(stream_t) *s = (TOBJ_PY_FN(stream_t) *)ud;
  TOBJ_REAL *t = TOBJ_PY_PUSH(s->chunk->texcoords, TOBJ_REAL, 2, s);
  (void)w;
  if (!t) return;
  t[0] = u;
  t[1] = v;
}

static void TOBJ_PY_FN(scb_face)(TOBJ_PY_FN(stream_t) *s,
                                 const tobj_index *ix, int n) {
  TOBJ_PY_FN(chunk_t) *c = s->chunk;
  tobj_index *dst = TOBJ_PY_PUSH(c->indices, tobj_index, (size_t)n, s);
  unsigned int *ar;
  int *mid, *gid;
  if (!dst) return;
  memcpy(dst, ix, (size_t)n * sizeof(tobj_index));
  ar = TOBJ_PY_PUSH(c->arity, unsigned int, 1, s);
  mid = TOBJ_PY_PUSH(c->material_ids, int, 1, s);
  gid = TOBJ_PY_PUSH(c->group_ids, int, 1, s);
  if (!ar || !mid || !gid) return;
  *ar = (unsigned int)n;
  *mid = (int)s->material_id;
  *gid = (int)s->group_id;
}

static void TOBJ_PY_FN(scb_index)(void *ud, const tobj_index *ix, int n) {
  TOBJ_PY_FN(stream_t) *s = (TOBJ_PY_FN(stream_t) *)ud;
  int k;
  if (!s->triangulate || n == 3) {
    TOBJ_PY_FN(scb_face)(s, ix, n);
    return;
  }
  /* Fan triangulation; the full loader's robust tessellator needs the
   * positions, which may live in an earlier window. */
  for (k = 1; k + 1 < n; k++) {
    tobj_index tri[3];
    tri[0] = ix[0];
    tri[1] = ix[k];
    tri[2] = ix[k + 1];
    TOBJ_PY_FN(scb_face)(s, tri, 3);
  }
}

static void TOBJ_PY_FN(scb_usemtl)(void *ud, const char *name, int id) {
  TOBJ_PY_FN(stream_t) *s = (TOBJ_PY_FN(stream_t) *)ud;
  (void)id;
  s->material_id = TOBJ_PY_FN(names_intern)(&s->materials, name ? name : "");
  if (s->material_id < 0) s->failed = 1;
}

static void TOBJ_PY_FN(scb_group)(void *ud, const char *const *names, int n) {
  TOBJ_PY_FN(stream_t) *s = (TOBJ_PY_FN(stream_t) *)ud;
  s->group_id =
      TOBJ_PY_FN(names_intern)(&s->groups, (n > 0 && names[0]) ? names[0] : "");
  if (s->group_id < 0) s->failed = 1;
}

static void TOBJ_PY_FN(scb_object)(void *ud, const char *name) {
  TOBJ_PY_FN(scb_group)(ud, &name, 1);
}

static PyObject *TOBJ_PY_FN(stream_new)(PyObject *module, PyObject *args,
                                        PyObject *kwds) {
  static char *kwlist[] = {"triangulate", "vertex_color", NULL};
  int triangulate = 1, vertex_color = 1;
  TOBJ_PY_FN(stream_t) *s;
  PyObject *cap;
  (void)module;
  if (!PyArg_ParseTupleAndKeywords(args, kwds, "|pp:stream_new", kwlist,
                                   &triangulate, &vertex_color))
    return NULL;
  s = (TOBJ_PY_FN(stream_t) *)calloc(1, sizeof *s);
  if (!s) return PyErr_NoMemory();
  s->triangulate = triangulate;
  s->vertex_color = vertex_color;
  s->material_id = -1;
  s->group_id = -1;
  cap = PyCapsule_New(s, TOBJ_PY_CAPSULE ".stream",
                      TOBJ_PY_FN(stream_destroy));
  if (!cap) free(s);
  return cap;
}

static PyObject *TOBJ_PY_FN(names_tail)(const TOBJ_PY_FN(names_t) *n,
                                        size_t from) {
  PyObject *list = PyList_New((Py_ssize_t)(n->count - from));
  size_t i;
  if (!list) return NULL;
  for (i = from; i < n->count; i++) {
    PyObject *name = PyUnicode_DecodeUTF8(n->items[i], (Py_ssize_t)strlen(n->items[i]),
                                          "surrogateescape");
    if (!name) {
      Py_DECREF(list);
      return NULL;
    }
    PyList_SetItem(list, (Py_ssize_t)(i - from), name);
  }
  return list;
}

/*
 * stream_feed(state, data) -> dict
 *
 * `data` must end at a line boundary (or be the file's final bytes). Not
 * thread-safe for a single state: the Python wrapper serializes access.
 */
static PyObject *TOBJ_PY_FN(stream_feed)(PyObject *module, PyObject *args) {
  PyObject *cap, *data, *owner = NULL, *buffer_type = NULL, *out = NULL;
  TOBJ_PY_FN(stream_t) *s;
  TOBJ_PY_FN(chunk_t) *c;
  TOBJ_PY_CAT(tobj_callbacks, TOBJ_SUF) cb;
  tobj_load_config cfg;
  tobj_diag diag;
  tobj_result r;
  Py_buffer view;
  size_t mat_before, grp_before, v_before, vt_before, vn_before;

  if (!PyArg_ParseTuple(args, "OO:stream_feed", &cap, &data)) return NULL;
  s = (TOBJ_PY_FN(stream_t) *)PyCapsule_GetPointer(cap,
                                                   TOBJ_PY_CAPSULE ".stream");
  if (!s) return NULL;
  if (s->poisoned) {
    PyErr_SetString(PyExc_RuntimeError,
                    "stream state is unusable after a failed chunk");
    return NULL;
  }
  if (!tobj_py_try_acquire(&s->busy)) {
    PyErr_SetString(PyExc_RuntimeError,
                    "stream state is already in use by another thread");
    return NULL;
  }
  if (PyObject_GetBuffer(data, &view, PyBUF_CONTIG_RO) < 0) {
    tobj_py_release(&s->busy);
    return NULL;
  }
  c = (TOBJ_PY_FN(chunk_t) *)calloc(1, sizeof *c);
  if (!c) {
    PyBuffer_Release(&view);
    tobj_py_release(&s->busy);
    return PyErr_NoMemory();
  }
  memset(&cb, 0, sizeof cb);
  cb.vertex_color_cb = TOBJ_PY_FN(scb_vertex_color);
  cb.normal_cb = TOBJ_PY_FN(scb_normal);
  cb.texcoord_cb = TOBJ_PY_FN(scb_texcoord);
  cb.index_cb = TOBJ_PY_FN(scb_index);
  cb.usemtl_cb = TOBJ_PY_FN(scb_usemtl);
  cb.group_cb = TOBJ_PY_FN(scb_group);
  cb.object_cb = TOBJ_PY_FN(scb_object);
  cb.user_data = s;
  cfg = tobj_default_config();
  memset(&diag, 0, sizeof diag);
  mat_before = s->materials.count;
  grp_before = s->groups.count;
  v_before = s->st.num_v;
  vt_before = s->st.num_vt;
  vn_before = s->st.num_vn;
  s->chunk = c;
  s->failed = 0;

  Py_BEGIN_ALLOW_THREADS
  r = TOBJ_PY_CAT(tobj_load_obj_with_callbacks_ex, TOBJ_SUF)(
      (const uint8_t *)view.buf, (size_t)view.len, &cb, &cfg, &diag, &s->st);
  Py_END_ALLOW_THREADS

  s->chunk = NULL;
  tobj_py_release(&s->busy);
  PyBuffer_Release(&view);
  if (s->failed || r != TOBJ_OK) {
    s->poisoned = 1;
    if (s->failed)
      PyErr_NoMemory();
    else
      tobj_py_raise_load(module, r, &diag, NULL);
    tobj_diag_free(&diag, NULL);
    TOBJ_PY_FN(chunk_free)(c);
    return NULL;
  }
  tobj_diag_free(&diag, NULL);

  owner = PyCapsule_New(c, NULL, TOBJ_PY_FN(chunk_destroy));
  if (!owner) {
    TOBJ_PY_FN(chunk_free)(c);
    return NULL;
  }
  buffer_type = PyObject_GetAttrString(module, "_Buffer");
  out = buffer_type ? PyDict_New() : NULL;
  if (!out ||
      tobj_py_set(out, "vertices",
                  TOBJ_PY_FN(real_mv)(buffer_type, owner,
                                      (const TOBJ_REAL *)c->vertices.ptr,
                                      c->vertices.len)) < 0 ||
      tobj_py_set(out, "colors",
                  TOBJ_PY_FN(real_mv)(buffer_type, owner,
                                      (const TOBJ_REAL *)c->colors.ptr,
                                      c->colors.len)) < 0 ||
      tobj_py_set(out, "normals",
                  TOBJ_PY_FN(real_mv)(buffer_type, owner,
                                      (const TOBJ_REAL *)c->normals.ptr,
                                      c->normals.len)) < 0 ||
      tobj_py_set(out, "texcoords",
                  TOBJ_PY_FN(real_mv)(buffer_type, owner,
                                      (const TOBJ_REAL *)c->texcoords.ptr,
                                      c->texcoords.len)) < 0 ||
      tobj_py_set(out, "indices",
                  tobj_py_mv(buffer_type, owner, c->indices.ptr,
                             c->indices.len * 3, sizeof(int), "i")) < 0 ||
      tobj_py_set(out, "num_face_vertices",
                  tobj_py_mv(buffer_type, owner, c->arity.ptr, c->arity.len,
                             sizeof(unsigned int), "I")) < 0 ||
      tobj_py_set(out, "material_ids",
                  tobj_py_mv(buffer_type, owner, c->material_ids.ptr,
                             c->material_ids.len, sizeof(int), "i")) < 0 ||
      tobj_py_set(out, "group_ids",
                  tobj_py_mv(buffer_type, owner, c->group_ids.ptr,
                             c->group_ids.len, sizeof(int), "i")) < 0 ||
      tobj_py_set(out, "vertex_offset", PyLong_FromSize_t(v_before)) < 0 ||
      tobj_py_set(out, "texcoord_offset", PyLong_FromSize_t(vt_before)) < 0 ||
      tobj_py_set(out, "normal_offset", PyLong_FromSize_t(vn_before)) < 0 ||
      tobj_py_set(out, "new_material_names",
                  TOBJ_PY_FN(names_tail)(&s->materials, mat_before)) < 0 ||
      tobj_py_set(out, "new_group_names",
                  TOBJ_PY_FN(names_tail)(&s->groups, grp_before)) < 0)
    Py_CLEAR(out);
  Py_XDECREF(buffer_type);
  Py_DECREF(owner);
  return out;
}

#undef TOBJ_PY_PUSH
