/*
 * tobj_py_load.inc -- per-precision scene loading and dict building.
 *
 * Included from tobj_python.c with TOBJ_REAL, TOBJ_SUF, TOBJ_PY_FMT and
 * TOBJ_PY_CAPSULE defined (float family, then double family). Not standalone.
 */

typedef TOBJ_PY_CAT(tobj_scene, TOBJ_SUF) TOBJ_PY_FN(scene_t);
typedef TOBJ_PY_CAT(tobj_attrib, TOBJ_SUF) TOBJ_PY_FN(attrib_t);
typedef TOBJ_PY_CAT(tobj_mesh, TOBJ_SUF) TOBJ_PY_FN(mesh_t);
typedef TOBJ_PY_CAT(tobj_shape, TOBJ_SUF) TOBJ_PY_FN(shape_t);
typedef TOBJ_PY_CAT(tobj_material, TOBJ_SUF) TOBJ_PY_FN(material_t);
typedef TOBJ_PY_CAT(tobj_texture_option, TOBJ_SUF) TOBJ_PY_FN(texopt_t);
typedef TOBJ_PY_CAT(tobj_tag, TOBJ_SUF) TOBJ_PY_FN(tag_t);
typedef TOBJ_PY_CAT(tobj_real_buf, TOBJ_SUF) TOBJ_PY_FN(real_buf_t);

/* The capsule payload: the scene plus flattened skin weights. */
typedef struct TOBJ_PY_FN(scene_owner) {
  TOBJ_PY_FN(scene_t) scene;
  uint32_t *skin_vertex_ids;
  uint64_t *skin_offsets;
  int32_t *skin_joint_ids;
  TOBJ_REAL *skin_weights;
  size_t num_skin;
  long long max_joint_id;
} TOBJ_PY_FN(scene_owner_t);

typedef struct TOBJ_PY_FN(load_opts) {
  int triangulate;
  int vertex_color;
  int vertex_color_fallback;
  int parse_freeform;
  int num_threads;
  unsigned long long max_vertices;
  unsigned long long max_indices;
  unsigned long long max_faces;
  unsigned long long max_face_arity;
  unsigned long long max_materials;
  unsigned long long max_shapes;
  unsigned long long max_line_bytes;
  unsigned long long max_input_bytes;
} TOBJ_PY_FN(load_opts_t);

static PyObject *TOBJ_PY_FN(real_mv)(PyObject *buffer_type, PyObject *owner,
                                     const TOBJ_REAL *ptr, size_t count) {
  return tobj_py_mv(buffer_type, owner, ptr, count, sizeof(TOBJ_REAL),
                    TOBJ_PY_FMT);
}

static PyObject *TOBJ_PY_FN(vec3)(const TOBJ_REAL v[3]) {
  return Py_BuildValue("(ddd)", (double)v[0], (double)v[1], (double)v[2]);
}

/* ------------------------------------------------------------------------- */
/* Capsule owner                                                             */
/* ------------------------------------------------------------------------- */

static void TOBJ_PY_FN(scene_owner_free)(TOBJ_PY_FN(scene_owner_t) *o) {
  if (!o) return;
  free(o->skin_vertex_ids);
  free(o->skin_offsets);
  free(o->skin_joint_ids);
  free(o->skin_weights);
  TOBJ_PY_CAT(tobj_scene_free, TOBJ_SUF)(&o->scene);
  free(o);
}

static void TOBJ_PY_FN(scene_owner_destroy)(PyObject *capsule) {
  TOBJ_PY_FN(scene_owner_t) *o =
      (TOBJ_PY_FN(scene_owner_t) *)PyCapsule_GetPointer(capsule,
                                                        TOBJ_PY_CAPSULE);
  if (!o) {
    PyErr_Clear();
    return;
  }
  TOBJ_PY_FN(scene_owner_free)(o);
}

static TOBJ_PY_FN(scene_owner_t) *TOBJ_PY_FN(scene_from_capsule)(
    PyObject *capsule) {
  return (TOBJ_PY_FN(scene_owner_t) *)PyCapsule_GetPointer(capsule,
                                                           TOBJ_PY_CAPSULE);
}

/* ------------------------------------------------------------------------- */
/* Materials                                                                 */
/* ------------------------------------------------------------------------- */

static PyObject *TOBJ_PY_FN(build_texopt)(const TOBJ_PY_FN(texopt_t) *t) {
  PyObject *d = PyDict_New();
  if (!d) return NULL;
  if (tobj_py_set(d, "type",
                  PyUnicode_FromString(tobj_py_texture_type_name(t->type))) < 0 ||
      tobj_py_set(d, "sharpness", tobj_py_float((double)t->sharpness)) < 0 ||
      tobj_py_set(d, "brightness", tobj_py_float((double)t->brightness)) < 0 ||
      tobj_py_set(d, "contrast", tobj_py_float((double)t->contrast)) < 0 ||
      tobj_py_set(d, "origin_offset", TOBJ_PY_FN(vec3)(t->origin_offset)) < 0 ||
      tobj_py_set(d, "scale", TOBJ_PY_FN(vec3)(t->scale)) < 0 ||
      tobj_py_set(d, "turbulence", TOBJ_PY_FN(vec3)(t->turbulence)) < 0 ||
      tobj_py_set(d, "texture_resolution", tobj_py_int(t->texture_resolution)) < 0 ||
      tobj_py_set(d, "clamp", tobj_py_bool(t->clamp)) < 0 ||
      tobj_py_set(d, "blendu", tobj_py_bool(t->blendu)) < 0 ||
      tobj_py_set(d, "blendv", tobj_py_bool(t->blendv)) < 0 ||
      tobj_py_set(d, "imfchan",
                  t->imfchan ? PyUnicode_FromStringAndSize(&t->imfchan, 1)
                             : PyUnicode_FromString("")) < 0 ||
      tobj_py_set(d, "bump_multiplier",
                  tobj_py_float((double)t->bump_multiplier)) < 0 ||
      tobj_py_set(d, "colorspace", PyUnicode_FromString(t->colorspace ? t->colorspace : "")) < 0) {
    Py_DECREF(d);
    return NULL;
  }
  return d;
}

typedef struct TOBJ_PY_FN(tex_slot) {
  const char *name;
  size_t texname_off;
  size_t texopt_off;
} TOBJ_PY_FN(tex_slot_t);

static const TOBJ_PY_FN(tex_slot_t) TOBJ_PY_FN(tex_slots)[] = {
    {"ambient", offsetof(TOBJ_PY_FN(material_t), ambient_texname),
     offsetof(TOBJ_PY_FN(material_t), ambient_texopt)},
    {"diffuse", offsetof(TOBJ_PY_FN(material_t), diffuse_texname),
     offsetof(TOBJ_PY_FN(material_t), diffuse_texopt)},
    {"specular", offsetof(TOBJ_PY_FN(material_t), specular_texname),
     offsetof(TOBJ_PY_FN(material_t), specular_texopt)},
    {"specular_highlight",
     offsetof(TOBJ_PY_FN(material_t), specular_highlight_texname),
     offsetof(TOBJ_PY_FN(material_t), specular_highlight_texopt)},
    {"bump", offsetof(TOBJ_PY_FN(material_t), bump_texname),
     offsetof(TOBJ_PY_FN(material_t), bump_texopt)},
    {"displacement", offsetof(TOBJ_PY_FN(material_t), displacement_texname),
     offsetof(TOBJ_PY_FN(material_t), displacement_texopt)},
    {"alpha", offsetof(TOBJ_PY_FN(material_t), alpha_texname),
     offsetof(TOBJ_PY_FN(material_t), alpha_texopt)},
    {"reflection", offsetof(TOBJ_PY_FN(material_t), reflection_texname),
     offsetof(TOBJ_PY_FN(material_t), reflection_texopt)},
    {"roughness", offsetof(TOBJ_PY_FN(material_t), roughness_texname),
     offsetof(TOBJ_PY_FN(material_t), roughness_texopt)},
    {"metallic", offsetof(TOBJ_PY_FN(material_t), metallic_texname),
     offsetof(TOBJ_PY_FN(material_t), metallic_texopt)},
    {"sheen", offsetof(TOBJ_PY_FN(material_t), sheen_texname),
     offsetof(TOBJ_PY_FN(material_t), sheen_texopt)},
    {"emissive", offsetof(TOBJ_PY_FN(material_t), emissive_texname),
     offsetof(TOBJ_PY_FN(material_t), emissive_texopt)},
    {"normal", offsetof(TOBJ_PY_FN(material_t), normal_texname),
     offsetof(TOBJ_PY_FN(material_t), normal_texopt)},
};

static PyObject *TOBJ_PY_FN(build_material)(const TOBJ_PY_FN(material_t) *m) {
  PyObject *d = PyDict_New();
  PyObject *texopts = NULL;
  size_t i;

  if (!d) return NULL;
  if (tobj_py_set(d, "name", PyUnicode_FromString(m->name ? m->name : "")) < 0 ||
      tobj_py_set(d, "ambient", TOBJ_PY_FN(vec3)(m->ambient)) < 0 ||
      tobj_py_set(d, "diffuse", TOBJ_PY_FN(vec3)(m->diffuse)) < 0 ||
      tobj_py_set(d, "specular", TOBJ_PY_FN(vec3)(m->specular)) < 0 ||
      tobj_py_set(d, "transmittance", TOBJ_PY_FN(vec3)(m->transmittance)) < 0 ||
      tobj_py_set(d, "emission", TOBJ_PY_FN(vec3)(m->emission)) < 0 ||
      tobj_py_set(d, "shininess", tobj_py_float((double)m->shininess)) < 0 ||
      tobj_py_set(d, "ior", tobj_py_float((double)m->ior)) < 0 ||
      tobj_py_set(d, "dissolve", tobj_py_float((double)m->dissolve)) < 0 ||
      tobj_py_set(d, "illum", tobj_py_int(m->illum)) < 0 ||
      tobj_py_set(d, "roughness", tobj_py_float((double)m->roughness)) < 0 ||
      tobj_py_set(d, "metallic", tobj_py_float((double)m->metallic)) < 0 ||
      tobj_py_set(d, "sheen", tobj_py_float((double)m->sheen)) < 0 ||
      tobj_py_set(d, "clearcoat_thickness",
                  tobj_py_float((double)m->clearcoat_thickness)) < 0 ||
      tobj_py_set(d, "clearcoat_roughness",
                  tobj_py_float((double)m->clearcoat_roughness)) < 0 ||
      tobj_py_set(d, "anisotropy", tobj_py_float((double)m->anisotropy)) < 0 ||
      tobj_py_set(d, "anisotropy_rotation",
                  tobj_py_float((double)m->anisotropy_rotation)) < 0 ||
      tobj_py_set(d, "mtlx_lines",
                  tobj_py_str_list(m->mtlx_lines, m->num_mtlx_lines)) < 0)
    goto fail;

  texopts = PyDict_New();
  if (!texopts) goto fail;
  for (i = 0; i < sizeof(TOBJ_PY_FN(tex_slots)) /
                          sizeof(TOBJ_PY_FN(tex_slots)[0]);
       i++) {
    const TOBJ_PY_FN(tex_slot_t) *slot = &TOBJ_PY_FN(tex_slots)[i];
    const char *texname =
        *(const char *const *)((const char *)m + slot->texname_off);
    PyObject *opt = TOBJ_PY_FN(build_texopt)(
        (const TOBJ_PY_FN(texopt_t) *)((const char *)m + slot->texopt_off));
    char key[64];
    if (!opt) goto fail;
    if (PyDict_SetItemString(texopts, slot->name, opt) < 0) {
      Py_DECREF(opt);
      goto fail;
    }
    Py_DECREF(opt);
    snprintf(key, sizeof key, "%s_texname", slot->name);
    if (tobj_py_set(d, key,
                    PyUnicode_FromString(texname ? texname : "")) < 0)
      goto fail;
  }
  if (tobj_py_set(d, "texopt", texopts) < 0) {
    texopts = NULL;
    goto fail;
  }
  texopts = NULL;

  {
    PyObject *unknown = PyDict_New();
    if (!unknown) goto fail;
    for (i = 0; i < m->num_unknown_params; i++) {
      PyObject *value =
          PyUnicode_FromString(m->unknown_params[i].value
                                   ? m->unknown_params[i].value
                                   : "");
      if (!value) {
        Py_DECREF(unknown);
        goto fail;
      }
      if (PyDict_SetItemString(unknown,
                               m->unknown_params[i].key ? m->unknown_params[i].key
                                                        : "",
                               value) < 0) {
        Py_DECREF(value);
        Py_DECREF(unknown);
        goto fail;
      }
      Py_DECREF(value);
    }
    if (tobj_py_set(d, "unknown_params", unknown) < 0) goto fail;
  }
  return d;

fail:
  Py_XDECREF(texopts);
  Py_DECREF(d);
  return NULL;
}

/* ------------------------------------------------------------------------- */
/* Geometry                                                                  */
/* ------------------------------------------------------------------------- */

static int TOBJ_PY_FN(flatten_skin)(TOBJ_PY_FN(scene_owner_t) *o) {
  const TOBJ_PY_FN(attrib_t) *a = &o->scene.attrib;
  size_t n = a->num_skin_weights, total = 0, i, at = 0;
  long long max_joint = -1;

  o->max_joint_id = -1;
  if (n == 0) return 0;
  for (i = 0; i < n; i++) total += a->skin_weights[i].num_weights;
  o->skin_vertex_ids = (uint32_t *)malloc(n * sizeof(uint32_t));
  o->skin_offsets = (uint64_t *)malloc((n + 1) * sizeof(uint64_t));
  o->skin_joint_ids = total ? (int32_t *)malloc(total * sizeof(int32_t)) : NULL;
  o->skin_weights =
      total ? (TOBJ_REAL *)malloc(total * sizeof(TOBJ_REAL)) : NULL;
  if (!o->skin_vertex_ids || !o->skin_offsets || (total && !o->skin_joint_ids) ||
      (total && !o->skin_weights)) {
    PyErr_NoMemory();
    return -1;
  }
  for (i = 0; i < n; i++) {
    const TOBJ_PY_CAT(tobj_skin_weight, TOBJ_SUF) *sw = &a->skin_weights[i];
    size_t k;
    o->skin_vertex_ids[i] = (uint32_t)sw->vertex_id;
    o->skin_offsets[i] = (uint64_t)at;
    for (k = 0; k < sw->num_weights; k++) {
      o->skin_joint_ids[at] = sw->weights[k].joint_id;
      o->skin_weights[at] = sw->weights[k].weight;
      if (sw->weights[k].joint_id > max_joint)
        max_joint = sw->weights[k].joint_id;
      at++;
    }
  }
  o->skin_offsets[n] = (uint64_t)at;
  o->num_skin = n;
  o->max_joint_id = max_joint;
  return 0;
}

static PyObject *TOBJ_PY_FN(build_tag)(PyObject *buffer_type,
                                       PyObject *cap,
                                       const TOBJ_PY_FN(tag_t) *t) {
  PyObject *d = PyDict_New();
  if (!d) return NULL;
  if (tobj_py_set(d, "name", PyUnicode_FromString(t->name ? t->name : "")) < 0 ||
      tobj_py_set(d, "int_values",
                  tobj_py_mv(buffer_type, cap, t->int_values, t->num_int_values,
                             sizeof(int), "i")) < 0 ||
      tobj_py_set(d, "float_values",
                  TOBJ_PY_FN(real_mv)(buffer_type, cap, t->float_values,
                                      t->num_float_values)) < 0 ||
      tobj_py_set(d, "string_values",
                  tobj_py_str_list(t->string_values,
                                   t->num_string_values)) < 0) {
    Py_DECREF(d);
    return NULL;
  }
  return d;
}

static PyObject *TOBJ_PY_FN(build_mesh)(PyObject *buffer_type,
                                        PyObject *cap,
                                        const TOBJ_PY_FN(mesh_t) *m) {
  PyObject *d = PyDict_New();
  PyObject *tags = NULL;
  size_t i;

  if (!d) return NULL;
  if (tobj_py_set(d, "indices",
                  tobj_py_mv(buffer_type, cap, m->indices, m->num_indices * 3,
                             sizeof(int), "i")) < 0 ||
      tobj_py_set(d, "num_indices", PyLong_FromSize_t(m->num_indices)) < 0 ||
      tobj_py_set(d, "num_faces", PyLong_FromSize_t(m->num_faces)) < 0 ||
      tobj_py_set(d, "num_face_vertices",
                  tobj_py_mv(buffer_type, cap, m->num_face_vertices, m->num_faces,
                             sizeof(unsigned int), "I")) < 0 ||
      tobj_py_set(d, "material_ids",
                  tobj_py_mv(buffer_type, cap, m->material_ids, m->num_faces, sizeof(int),
                             "i")) < 0 ||
      tobj_py_set(d, "smoothing_group_ids",
                  tobj_py_mv(buffer_type, cap, m->smoothing_group_ids, m->num_faces,
                             sizeof(unsigned int), "I")) < 0 ||
      tobj_py_set(d, "tag_lines",
                  tobj_py_str_list(m->tag_lines, m->num_tag_lines)) < 0)
    goto fail;

  tags = PyList_New(0);
  if (!tags) goto fail;
  for (i = 0; i < m->num_tags; i++) {
    PyObject *tag = TOBJ_PY_FN(build_tag)(buffer_type, cap, &m->tags[i]);
    if (!tag || PyList_Append(tags, tag) < 0) {
      Py_XDECREF(tag);
      goto fail;
    }
    Py_DECREF(tag);
  }
  if (tobj_py_set(d, "tags", tags) < 0) {
    tags = NULL;
    goto fail;
  }
  return d;

fail:
  Py_XDECREF(tags);
  Py_DECREF(d);
  return NULL;
}

static PyObject *TOBJ_PY_FN(build_shape)(PyObject *buffer_type,
                                         PyObject *cap,
                                         const TOBJ_PY_FN(shape_t) *s) {
  PyObject *d = PyDict_New();
  PyObject *mesh = NULL, *lines = NULL, *points = NULL;

  if (!d) return NULL;
  if (tobj_py_set(d, "name", PyUnicode_FromString(s->name ? s->name : "")) < 0)
    goto fail;
  mesh = TOBJ_PY_FN(build_mesh)(buffer_type, cap, &s->mesh);
  if (!mesh || tobj_py_set(d, "mesh", mesh) < 0) goto fail;
  mesh = NULL;

  lines = PyDict_New();
  if (!lines) goto fail;
  if (tobj_py_set(lines, "indices",
                  tobj_py_mv(buffer_type, cap, s->lines.indices, s->lines.num_indices * 3,
                             sizeof(int), "i")) < 0 ||
      tobj_py_set(lines, "num_line_vertices",
                  tobj_py_mv(buffer_type, cap, s->lines.num_line_vertices,
                             s->lines.num_lines, sizeof(int), "i")) < 0 ||
      tobj_py_set(lines, "num_lines",
                  PyLong_FromSize_t(s->lines.num_lines)) < 0 ||
      tobj_py_set(d, "lines", lines) < 0)
    goto fail;
  lines = NULL;

  points = PyDict_New();
  if (!points) goto fail;
  if (tobj_py_set(points, "indices",
                  tobj_py_mv(buffer_type, cap, s->points.indices, s->points.num_indices * 3,
                             sizeof(int), "i")) < 0 ||
      tobj_py_set(d, "points", points) < 0)
    goto fail;
  points = NULL;

  /* Free-form records are retained by the loader but not evaluated; expose a
   * summary so parse_freeform=True has an observable effect. */
  if (s->freeform) {
    const TOBJ_PY_CAT(tobj_freeform, TOBJ_SUF) *ff = s->freeform;
    PyObject *summary = PyDict_New();
    if (!summary) goto fail;
    if (tobj_py_set(summary, "param_vert_components",
                    tobj_py_int(ff->vp.components)) < 0 ||
        tobj_py_set(summary, "num_param_verts",
                    PyLong_FromSize_t(ff->vp.uvw.count)) < 0 ||
        tobj_py_set(summary, "num_curves",
                    PyLong_FromSize_t(ff->num_curves)) < 0 ||
        tobj_py_set(summary, "num_curves2",
                    PyLong_FromSize_t(ff->num_curves2)) < 0 ||
        tobj_py_set(summary, "num_surfaces",
                    PyLong_FromSize_t(ff->num_surfaces)) < 0 ||
        tobj_py_set(d, "freeform", summary) < 0)
      goto fail;
  } else if (tobj_py_set(d, "freeform", Py_NewRef(Py_None)) < 0) {
    goto fail;
  }
  return d;

fail:
  Py_XDECREF(mesh);
  Py_XDECREF(lines);
  Py_XDECREF(points);
  Py_DECREF(d);
  return NULL;
}

static PyObject *TOBJ_PY_FN(build_attrib)(PyObject *buffer_type,
                                          PyObject *cap,
                                          TOBJ_PY_FN(scene_owner_t) *o) {
  const TOBJ_PY_FN(attrib_t) *a = &o->scene.attrib;
  PyObject *d = PyDict_New();
  PyObject *skin = NULL;

  if (!d) return NULL;
  if (tobj_py_set(d, "vertices", TOBJ_PY_FN(real_mv)(buffer_type, cap, a->vertices.ptr,
                                                     a->vertices.count)) < 0 ||
      tobj_py_set(d, "vertex_weights",
                  TOBJ_PY_FN(real_mv)(buffer_type, cap, a->vertex_weights.ptr,
                                      a->vertex_weights.count)) < 0 ||
      tobj_py_set(d, "normals", TOBJ_PY_FN(real_mv)(buffer_type, cap, a->normals.ptr,
                                                    a->normals.count)) < 0 ||
      tobj_py_set(d, "texcoords", TOBJ_PY_FN(real_mv)(buffer_type, cap, a->texcoords.ptr,
                                                      a->texcoords.count)) < 0 ||
      tobj_py_set(d, "texcoord_ws", TOBJ_PY_FN(real_mv)(buffer_type, cap,
                                                        a->texcoord_ws.ptr,
                                                        a->texcoord_ws.count)) < 0 ||
      tobj_py_set(d, "colors", TOBJ_PY_FN(real_mv)(buffer_type, cap, a->colors.ptr,
                                                   a->colors.count)) < 0 ||
      tobj_py_set(d, "skel_lines",
                  tobj_py_str_list(a->skel_lines, a->num_skel_lines)) < 0)
    goto fail;

  if (o->skin_offsets) {
    skin = PyDict_New();
    if (!skin) goto fail;
    if (tobj_py_set(skin, "vertex_ids",
                    tobj_py_mv(buffer_type, cap, o->skin_vertex_ids, o->num_skin,
                               sizeof(uint32_t), "I")) < 0 ||
        tobj_py_set(skin, "offsets",
                    tobj_py_mv(buffer_type, cap, o->skin_offsets, o->num_skin + 1,
                               sizeof(uint64_t), "Q")) < 0 ||
        tobj_py_set(skin, "joint_ids",
                    tobj_py_mv(buffer_type, cap, o->skin_joint_ids, o->skin_offsets[o->num_skin],
                               sizeof(int32_t), "i")) < 0 ||
        tobj_py_set(skin, "weights",
                    TOBJ_PY_FN(real_mv)(buffer_type, cap, o->skin_weights,
                                        o->skin_offsets[o->num_skin])) < 0 ||
        tobj_py_set(skin, "max_joint_id",
                    tobj_py_int(o->max_joint_id)) < 0)
      goto fail;
    if (tobj_py_set(d, "skin_weights", skin) < 0) {
      skin = NULL;
      goto fail;
    }
    skin = NULL;
  } else if (tobj_py_set(d, "skin_weights", Py_NewRef(Py_None)) < 0) {
    goto fail;
  }
  return d;

fail:
  Py_XDECREF(skin);
  Py_DECREF(d);
  return NULL;
}

static PyObject *TOBJ_PY_FN(build_result)(PyObject *buffer_type,
                                          PyObject *cap,
                                          TOBJ_PY_FN(scene_owner_t) *o,
                                          PyObject *warnings,
                                          PyObject *errors) {
  PyObject *out = PyDict_New();
  PyObject *names = NULL;
  size_t i;

  if (!out) goto fail;
  if (tobj_py_set(out, "warnings", warnings) < 0) {
    warnings = NULL;
    goto fail;
  }
  warnings = NULL;
  if (tobj_py_set(out, "errors", errors) < 0) {
    errors = NULL;
    goto fail;
  }
  errors = NULL;
  if (tobj_py_set(out, "capsule", Py_NewRef(cap)) < 0 ||
      tobj_py_set(out, "attrib", TOBJ_PY_FN(build_attrib)(buffer_type, cap, o)) < 0 ||
      tobj_py_set(out, "num_materials",
                  PyLong_FromSize_t(o->scene.num_materials)) < 0)
    goto fail;

  names = PyList_New((Py_ssize_t)o->scene.num_shapes);
  if (!names) goto fail;
  for (i = 0; i < o->scene.num_shapes; i++) {
    const char *n = o->scene.shapes[i].name;
    PyObject *name = PyUnicode_FromString(n ? n : "");
    if (!name) goto fail;
    PyList_SetItem(names, (Py_ssize_t)i, name);
  }
  if (tobj_py_set(out, "shape_names", names) < 0) {
    names = NULL;
    goto fail;
  }
  return out;

fail:
  Py_XDECREF(warnings);
  Py_XDECREF(errors);
  Py_XDECREF(names);
  Py_XDECREF(out);
  return NULL;
}

static PyObject *TOBJ_PY_FN(scene_index_arg)(PyObject *module, PyObject *args,
                                             const char *fmt,
                                             TOBJ_PY_FN(scene_owner_t) **out,
                                             Py_ssize_t *index) {
  PyObject *cap;
  (void)module;
  if (!PyArg_ParseTuple(args, fmt, &cap, index)) return NULL;
  *out = TOBJ_PY_FN(scene_from_capsule)(cap);
  return *out ? cap : NULL;
}

static PyObject *TOBJ_PY_FN(shape)(PyObject *module, PyObject *args) {
  TOBJ_PY_FN(scene_owner_t) *o;
  Py_ssize_t i;
  PyObject *buffer_type, *res;
  PyObject *cap =
      TOBJ_PY_FN(scene_index_arg)(module, args, "On:shape", &o, &i);
  if (!cap) return NULL;
  if (i < 0 || (size_t)i >= o->scene.num_shapes) {
    PyErr_SetString(PyExc_IndexError, "shape index out of range");
    return NULL;
  }
  buffer_type = PyObject_GetAttrString(module, "_Buffer");
  if (!buffer_type) return NULL;
  res = TOBJ_PY_FN(build_shape)(buffer_type, cap, &o->scene.shapes[i]);
  Py_DECREF(buffer_type);
  return res;
}

static PyObject *TOBJ_PY_FN(material)(PyObject *module, PyObject *args) {
  TOBJ_PY_FN(scene_owner_t) *o;
  Py_ssize_t i;
  PyObject *cap =
      TOBJ_PY_FN(scene_index_arg)(module, args, "On:material", &o, &i);
  if (!cap) return NULL;
  if (i < 0 || (size_t)i >= o->scene.num_materials) {
    PyErr_SetString(PyExc_IndexError, "material index out of range");
    return NULL;
  }
  return TOBJ_PY_FN(build_material)(&o->scene.materials[i]);
}

/* All shapes' faces concatenated into one set of arrays. */
typedef struct TOBJ_PY_FN(merged) {
  tobj_index *indices;
  unsigned int *arity;
  int *material_ids;
  unsigned int *smoothing_ids;
  uint64_t *shape_face_offsets;
} TOBJ_PY_FN(merged_t);

static void TOBJ_PY_FN(merged_free)(TOBJ_PY_FN(merged_t) *m) {
  if (!m) return;
  free(m->indices);
  free(m->arity);
  free(m->material_ids);
  free(m->smoothing_ids);
  free(m->shape_face_offsets);
  free(m);
}

static void TOBJ_PY_FN(merged_destroy)(PyObject *capsule) {
  TOBJ_PY_FN(merged_free)(
      (TOBJ_PY_FN(merged_t) *)PyCapsule_GetPointer(capsule, NULL));
}

static PyObject *TOBJ_PY_FN(merged)(PyObject *module, PyObject *args) {
  PyObject *cap, *buffer_type = NULL, *owner = NULL, *out = NULL;
  TOBJ_PY_FN(scene_owner_t) *o;
  TOBJ_PY_FN(merged_t) *m = NULL;
  size_t ns, nc = 0, nf = 0, s_i;

  if (!PyArg_ParseTuple(args, "O:merged", &cap)) return NULL;
  o = TOBJ_PY_FN(scene_from_capsule)(cap);
  if (!o) return NULL;
  ns = o->scene.num_shapes;
  for (s_i = 0; s_i < ns; s_i++) {
    nc += o->scene.shapes[s_i].mesh.num_indices;
    nf += o->scene.shapes[s_i].mesh.num_faces;
  }
  m = (TOBJ_PY_FN(merged_t) *)calloc(1, sizeof *m);
  if (!m) return PyErr_NoMemory();
  m->indices = (tobj_index *)malloc((nc ? nc : 1) * sizeof(tobj_index));
  m->arity = (unsigned int *)malloc((nf ? nf : 1) * sizeof(unsigned int));
  m->material_ids = (int *)malloc((nf ? nf : 1) * sizeof(int));
  m->smoothing_ids = (unsigned int *)malloc((nf ? nf : 1) * sizeof(unsigned int));
  m->shape_face_offsets = (uint64_t *)malloc((ns + 1) * sizeof(uint64_t));
  if (!m->indices || !m->arity || !m->material_ids || !m->smoothing_ids ||
      !m->shape_face_offsets) {
    TOBJ_PY_FN(merged_free)(m);
    return PyErr_NoMemory();
  }

  Py_BEGIN_ALLOW_THREADS
  {
    size_t ci = 0, fi = 0;
    for (s_i = 0; s_i < ns; s_i++) {
      const TOBJ_PY_FN(mesh_t) *mesh = &o->scene.shapes[s_i].mesh;
      m->shape_face_offsets[s_i] = fi;
      if (mesh->num_indices)
        memcpy(m->indices + ci, mesh->indices,
               mesh->num_indices * sizeof(tobj_index));
      if (mesh->num_faces) {
        memcpy(m->arity + fi, mesh->num_face_vertices,
               mesh->num_faces * sizeof(unsigned int));
        memcpy(m->material_ids + fi, mesh->material_ids,
               mesh->num_faces * sizeof(int));
        memcpy(m->smoothing_ids + fi, mesh->smoothing_group_ids,
               mesh->num_faces * sizeof(unsigned int));
      }
      ci += mesh->num_indices;
      fi += mesh->num_faces;
    }
    m->shape_face_offsets[ns] = fi;
  }
  Py_END_ALLOW_THREADS

  owner = PyCapsule_New(m, NULL, TOBJ_PY_FN(merged_destroy));
  if (!owner) {
    TOBJ_PY_FN(merged_free)(m);
    return NULL;
  }
  buffer_type = PyObject_GetAttrString(module, "_Buffer");
  out = buffer_type ? PyDict_New() : NULL;
  if (!out ||
      tobj_py_set(out, "indices",
                  tobj_py_mv(buffer_type, owner, m->indices, nc * 3,
                             sizeof(int), "i")) < 0 ||
      tobj_py_set(out, "num_face_vertices",
                  tobj_py_mv(buffer_type, owner, m->arity, nf,
                             sizeof(unsigned int), "I")) < 0 ||
      tobj_py_set(out, "material_ids",
                  tobj_py_mv(buffer_type, owner, m->material_ids, nf,
                             sizeof(int), "i")) < 0 ||
      tobj_py_set(out, "smoothing_group_ids",
                  tobj_py_mv(buffer_type, owner, m->smoothing_ids, nf,
                             sizeof(unsigned int), "I")) < 0 ||
      tobj_py_set(out, "shape_face_offsets",
                  tobj_py_mv(buffer_type, owner, m->shape_face_offsets,
                             ns + 1, sizeof(uint64_t), "Q")) < 0)
    Py_CLEAR(out);
  Py_XDECREF(buffer_type);
  Py_DECREF(owner);
  return out;
}

/* ------------------------------------------------------------------------- */
/* Loading                                                                   */
/* ------------------------------------------------------------------------- */

static void TOBJ_PY_FN(fill_config)(tobj_load_config *cfg,
                                    const TOBJ_PY_FN(load_opts_t) *opts) {
  *cfg = tobj_default_config();
  cfg->triangulate = opts->triangulate != 0;
  cfg->store_vertex_colors = opts->vertex_color != 0;
  cfg->vertex_color_fallback = opts->vertex_color_fallback != 0;
  cfg->parse_freeform = opts->parse_freeform != 0;
  cfg->num_threads = opts->num_threads;
  cfg->max_vertices = (size_t)opts->max_vertices;
  cfg->max_indices = (size_t)opts->max_indices;
  cfg->max_faces = (size_t)opts->max_faces;
  cfg->max_face_arity = (size_t)opts->max_face_arity;
  cfg->max_materials = (size_t)opts->max_materials;
  cfg->max_shapes = (size_t)opts->max_shapes;
  cfg->max_line_bytes = (size_t)opts->max_line_bytes;
  cfg->max_input_bytes = (size_t)opts->max_input_bytes;
}

#define TOBJ_PY_DEFAULT_OPTIONS                                                 \
  {1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}

/* Takes ownership of `owner` on every path. */
static PyObject *TOBJ_PY_FN(finish_load)(PyObject *module,
                                         TOBJ_PY_FN(scene_owner_t) *owner,
                                         const tobj_diag *diag) {
  PyObject *capsule, *buffer_type, *warnings, *errors, *result = NULL;

  if (TOBJ_PY_FN(flatten_skin)(owner) < 0) {
    TOBJ_PY_FN(scene_owner_free)(owner);
    return NULL;
  }
  capsule = PyCapsule_New(owner, TOBJ_PY_CAPSULE,
                          TOBJ_PY_FN(scene_owner_destroy));
  if (!capsule) {
    TOBJ_PY_FN(scene_owner_free)(owner);
    return NULL;
  }
  buffer_type = PyObject_GetAttrString(module, "_Buffer");
  warnings = tobj_py_message_list(diag->warn, diag->warn_len);
  errors = tobj_py_message_list(diag->err, diag->err_len);
  if (buffer_type && warnings && errors) {
    result = TOBJ_PY_FN(build_result)(buffer_type, capsule, owner, warnings,
                                      errors);
  } else {
    Py_XDECREF(warnings);
    Py_XDECREF(errors);
  }
  Py_XDECREF(buffer_type);
  Py_DECREF(capsule);
  return result;
}

static PyObject *TOBJ_PY_FN(load_from_memory)(PyObject *module, PyObject *args,
                                              PyObject *kwds) {
  static char *kwlist[] = {"data",
                           "mtl",
                           "triangulate",
                           "vertex_color",
                           "vertex_color_fallback",
                           "parse_freeform",
                           "num_threads",
                           "max_vertices",
                           "max_indices",
                           "max_faces",
                           "max_face_arity",
                           "max_materials",
                           "max_shapes",
                           "max_line_bytes",
                           "max_input_bytes",
                           NULL};
  PyObject *data_obj, *mtl_obj = Py_None;
  TOBJ_PY_FN(load_opts_t) opts = TOBJ_PY_DEFAULT_OPTIONS;
  Py_buffer view;
  tobj_py_mtl_table table;
  tobj_diag diag;
  tobj_load_config cfg;
  tobj_result r;
  TOBJ_PY_FN(scene_owner_t) *owner = NULL;
  PyObject *result = NULL;
  char *input = NULL;
  size_t input_len = 0;

  if (!PyArg_ParseTupleAndKeywords(
          args, kwds, "O|OppppiKKKKKKKK:load_from_memory_f", kwlist, &data_obj,
          &mtl_obj, &opts.triangulate, &opts.vertex_color,
          &opts.vertex_color_fallback, &opts.parse_freeform, &opts.num_threads,
          &opts.max_vertices, &opts.max_indices, &opts.max_faces,
          &opts.max_face_arity, &opts.max_materials, &opts.max_shapes,
          &opts.max_line_bytes, &opts.max_input_bytes))
    return NULL;

  if (PyObject_GetBuffer(data_obj, &view, PyBUF_CONTIG_RO) < 0) return NULL;
  memset(&table, 0, sizeof table);
  memset(&diag, 0, sizeof diag);
  if (tobj_py_mtl_table_build(mtl_obj, &table) < 0) {
    PyBuffer_Release(&view);
    return NULL;
  }
  input = (char *)view.buf;
  input_len = (size_t)view.len;

  owner = (TOBJ_PY_FN(scene_owner_t) *)calloc(1, sizeof *owner);
  if (!owner) {
    PyErr_NoMemory();
    goto done;
  }
  TOBJ_PY_FN(fill_config)(&cfg, &opts);
  if (table.count) {
    cfg.mtl_resolver = tobj_py_mtl_resolver;
    cfg.mtl_resolver_user_data = &table;
  }

  Py_BEGIN_ALLOW_THREADS
  r = TOBJ_PY_CAT(tobj_load_obj_from_memory, TOBJ_SUF)(
      &owner->scene, (const uint8_t *)input, input_len, &cfg, &diag);
  Py_END_ALLOW_THREADS

  if (r != TOBJ_OK) {
    tobj_py_raise_load(module, r, &diag, NULL);
    goto done;
  }
  result = TOBJ_PY_FN(finish_load)(module, owner, &diag);
  owner = NULL;

done:
  TOBJ_PY_FN(scene_owner_free)(owner);
  tobj_diag_free(&diag, NULL);
  tobj_py_mtl_table_clear(&table);
  PyBuffer_Release(&view);
  return result;
}

static PyObject *TOBJ_PY_FN(load_from_file)(PyObject *module, PyObject *args,
                                            PyObject *kwds) {
  static char *kwlist[] = {"path",
                           "triangulate",
                           "vertex_color",
                           "vertex_color_fallback",
                           "parse_freeform",
                           "num_threads",
                           "max_vertices",
                           "max_indices",
                           "max_faces",
                           "max_face_arity",
                           "max_materials",
                           "max_shapes",
                           "max_line_bytes",
                           "max_input_bytes",
                           NULL};
  PyObject *path_obj = NULL;
  TOBJ_PY_FN(load_opts_t) opts = TOBJ_PY_DEFAULT_OPTIONS;
  tobj_diag diag;
  tobj_load_config cfg;
  tobj_result r;
  TOBJ_PY_FN(scene_owner_t) *owner = NULL;
  PyObject *result = NULL;
  const char *path = NULL;

  if (!PyArg_ParseTupleAndKeywords(
          args, kwds, "O&|ppppiKKKKKKKK:load_from_file_f", kwlist,
          PyUnicode_FSConverter, &path_obj, &opts.triangulate,
          &opts.vertex_color, &opts.vertex_color_fallback,
          &opts.parse_freeform, &opts.num_threads, &opts.max_vertices,
          &opts.max_indices, &opts.max_faces, &opts.max_face_arity,
          &opts.max_materials, &opts.max_shapes, &opts.max_line_bytes,
          &opts.max_input_bytes))
    return NULL;
  memset(&diag, 0, sizeof diag);
  path = PyBytes_AsString(path_obj);
  if (!path) goto done;

  owner = (TOBJ_PY_FN(scene_owner_t) *)calloc(1, sizeof *owner);
  if (!owner) {
    PyErr_NoMemory();
    goto done;
  }
  TOBJ_PY_FN(fill_config)(&cfg, &opts);

#ifdef TOBJ_ENABLE_FILE_IO
  Py_BEGIN_ALLOW_THREADS
  r = TOBJ_PY_CAT(tobj_load_obj_from_file, TOBJ_SUF)(&owner->scene, path, &cfg,
                                                     &diag);
  Py_END_ALLOW_THREADS
#else
  PyErr_SetString(PyExc_NotImplementedError,
                  "this build has no file I/O support");
  goto done;
#endif

  if (r != TOBJ_OK) {
    tobj_py_raise_load(module, r, &diag, path);
    goto done;
  }
  result = TOBJ_PY_FN(finish_load)(module, owner, &diag);
  owner = NULL;

done:
  TOBJ_PY_FN(scene_owner_free)(owner);
  tobj_diag_free(&diag, NULL);
  Py_XDECREF(path_obj);
  return result;
}

static PyObject *TOBJ_PY_FN(parse_mtl)(PyObject *module, PyObject *args) {
  PyObject *data_obj, *result = NULL;
  Py_buffer view;
  tobj_diag diag;
  tobj_load_config cfg;
  TOBJ_PY_CAT(tobj_material_list, TOBJ_SUF) list;
  tobj_result r;
  size_t i;

  (void)module;
  if (!PyArg_ParseTuple(args, "O:parse_mtl_f", &data_obj)) return NULL;
  if (PyObject_GetBuffer(data_obj, &view, PyBUF_CONTIG_RO) < 0) return NULL;
  memset(&diag, 0, sizeof diag);
  memset(&list, 0, sizeof list);
  cfg = tobj_default_config();

  Py_BEGIN_ALLOW_THREADS
  r = TOBJ_PY_CAT(tobj_parse_mtl_from_memory, TOBJ_SUF)(
      &list, (const uint8_t *)view.buf, (size_t)view.len, &cfg, &diag);
  Py_END_ALLOW_THREADS

  if (r != TOBJ_OK) {
    tobj_py_raise_load(module, r, &diag, NULL);
    goto done;
  }
  result = PyList_New(0);
  if (!result) goto done;
  for (i = 0; i < list.count; i++) {
    PyObject *material = TOBJ_PY_FN(build_material)(&list.items[i]);
    if (!material || PyList_Append(result, material) < 0) {
      Py_XDECREF(material);
      Py_CLEAR(result);
      goto done;
    }
    Py_DECREF(material);
  }

done:
  TOBJ_PY_CAT(tobj_material_list_free, TOBJ_SUF)(&list);
  tobj_diag_free(&diag, NULL);
  PyBuffer_Release(&view);
  return result;
}
