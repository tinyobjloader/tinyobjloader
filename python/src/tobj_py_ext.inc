/*
 * tobj_py_ext.inc -- per-precision tessellation and .obj writing.
 *
 * Included from tobj_python.c after tobj_py_load.inc, with TOBJ_REAL, TOBJ_SUF,
 * TOBJ_PY_FMT and TOBJ_PY_CAPSULE defined.
 */

typedef TOBJ_PY_CAT(tobj_tess_desc, TOBJ_SUF) TOBJ_PY_FN(tess_desc_t);

static PyObject *TOBJ_PY_FN(tess_polygon)(PyObject *module, PyObject *args,
                                          PyObject *kwds) {
  static char *kwlist[] = {"points", "normal", "assume_convex", "force_fan",
                           NULL};
  PyObject *points_obj, *normal_obj = Py_None;
  int assume_convex = 0, force_fan = 0;
  Py_buffer points = {0}, normal = {0};
  TOBJ_PY_FN(tess_desc_t) desc;
  tobj_tess_result result;
  tobj_tess_status status;
  PyObject *tess_capsule = NULL, *out = NULL, *buffer_type = NULL;
  uint32_t *indices = NULL, *tess_ptr = NULL;
  size_t cap = 0, npoints;
  uint32_t n;

  if (!PyArg_ParseTupleAndKeywords(args, kwds, "O|Opp:tess_polygon_f", kwlist,
                                   &points_obj, &normal_obj, &assume_convex,
                                   &force_fan))
    return NULL;
  buffer_type = PyObject_GetAttrString(module, "_Buffer");
  if (!buffer_type) return NULL;
  if (PyObject_GetBuffer(points_obj, &points, PyBUF_CONTIG_RO) < 0) return NULL;
  if (points.itemsize != (Py_ssize_t)sizeof(TOBJ_REAL) || points.len % 3 != 0 ||
      points.len % (Py_ssize_t)sizeof(TOBJ_REAL) != 0) {
    PyErr_Format(PyExc_TypeError,
                 "points must be a contiguous array of %s triples",
                 sizeof(TOBJ_REAL) == 4 ? "float32" : "float64");
    goto done;
  }
  npoints = (size_t)points.len / sizeof(TOBJ_REAL);
  npoints /= 3;
  if (npoints > 0xffffffffu) {
    PyErr_SetString(PyExc_OverflowError, "too many points for one polygon");
    goto done;
  }
  n = (uint32_t)npoints;

  if (normal_obj != Py_None) {
    if (PyObject_GetBuffer(normal_obj, &normal, PyBUF_CONTIG_RO) < 0) goto done;
    if (normal.itemsize != (Py_ssize_t)sizeof(TOBJ_REAL) ||
        normal.len != (Py_ssize_t)(3 * sizeof(TOBJ_REAL))) {
      PyErr_Format(PyExc_TypeError,
                   "normal must be a contiguous array of 3 %s values",
                   sizeof(TOBJ_REAL) == 4 ? "float32" : "float64");
      goto done;
    }
  }

  if (n >= 3) {
    cap = (size_t)3 * (size_t)(n - 2);
    indices = (uint32_t *)malloc(cap * sizeof(uint32_t));
    if (!indices) {
      PyErr_NoMemory();
      goto done;
    }
  }

  memset(&desc, 0, sizeof desc);
  desc.points = (const TOBJ_REAL *)points.buf;
  desc.n = n;
  desc.normal = normal.buf ? (const TOBJ_REAL *)normal.buf : NULL;
  desc.flags = (assume_convex ? TOBJ_TESS_FLAG_ASSUME_CONVEX : 0u) |
               (force_fan ? TOBJ_TESS_FLAG_FORCE_FAN : 0u) |
               (normal.buf ? TOBJ_TESS_FLAG_NORMAL_GIVEN : 0u);
  desc.out_indices = indices;
  desc.out_cap = (uint32_t)cap;
  desc.alloc = &tobj_py_tess_allocator;

  memset(&result, 0, sizeof result);
  status = TOBJ_PY_CAT(tobj_tess_polygon, TOBJ_SUF)(&desc, &result);
  if (result.indices_allocated) {
    /* We supplied out_indices, so this cannot happen; free defensively. */
    free(result.indices);
    result.num_triangles = 0;
  }

  tess_capsule = tobj_py_tess_capsule(indices);
  if (!tess_capsule) goto done;
  /* From here the capsule owns the buffer (the memoryview keeps it alive). */
  tess_ptr = indices;
  indices = NULL;

  out = PyDict_New();
  if (!out) goto done;
  if (tobj_py_set(out, "indices",
                  tobj_py_mv(buffer_type, tess_capsule, tess_ptr,
                             (size_t)3 * result.num_triangles,
                             sizeof(uint32_t), "I")) < 0 ||
      tobj_py_set(out, "num_triangles",
                  PyLong_FromSize_t(result.num_triangles)) < 0 ||
      tobj_py_set(out, "status", tobj_py_int(status)) < 0 ||
      tobj_py_set(out, "status_name",
                  PyUnicode_FromString(tobj_py_tess_status_name(status))) < 0) {
    Py_CLEAR(out);
    goto done;
  }

done:
  Py_XDECREF(buffer_type);
  if (tess_capsule) Py_DECREF(tess_capsule);
  free(indices);
  if (points.obj) PyBuffer_Release(&points);
  if (normal.obj) PyBuffer_Release(&normal);
  return out;
}

static PyObject *TOBJ_PY_FN(write_obj)(PyObject *module, PyObject *args) {
  PyObject *capsule;
  TOBJ_PY_FN(scene_owner_t) *owner;
  char *buffer = NULL;
  size_t need;
  PyObject *out = NULL;

  (void)module;
  if (!PyArg_ParseTuple(args, "O:write_obj_f", &capsule)) return NULL;
  owner = (TOBJ_PY_FN(scene_owner_t) *)PyCapsule_GetPointer(capsule,
                                                            TOBJ_PY_CAPSULE);
  if (!owner) return NULL;
  need = TOBJ_PY_CAT(tobj_write_obj, TOBJ_SUF)(&owner->scene, NULL, 0);
  if (need == (size_t)-1) {
    PyErr_NoMemory();
    return NULL;
  }
  buffer = (char *)malloc(need + 1);
  if (!buffer) return PyErr_NoMemory();
  TOBJ_PY_CAT(tobj_write_obj, TOBJ_SUF)(&owner->scene, buffer, need + 1);
  out = PyBytes_FromStringAndSize(buffer, (Py_ssize_t)need);
  free(buffer);
  return out;
}
