#include "tobj_phys.h"
/* The shared bignum code has helpers this reader does not call. */
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-function"
#endif
#include "tobj_read_real.inc"
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif

#ifdef TOBJ_NO_LIBC
#error "tobj_phys requires a hosted libc"
#endif

#include <math.h>
#include <stdlib.h>
#include <string.h>

#define ABSENT SIZE_MAX
#define MAX_BYTES (64u * 1024u * 1024u)
#define MAX_LINE 4096u
#define MAX_RECORDS 100000u

static const char *const keywords[] = {
  "phys_gravity", "phys_body", "phys_mass", "phys_material", "phys_collider",
  "phys_joint", "phys_limit", "phys_joint_dynamics", "phys_drive",
  "phys_mimic", "phys_filter", "phys_pair"
};

static int blank(unsigned char c) {
  return c == ' ' || c == '\t';
}

static tobj_result error_at(tobj_phys_error *err, tobj_result status,
                            const char *source, size_t line, const char *msg) {
  if (err) {
    size_t n = source ? strlen(source) : 0;
    if (n >= sizeof err->source) n = sizeof err->source - 1;
    if (n) memcpy(err->source, source, n);
    err->source[n] = 0;
    err->line = line;
    err->message = msg;
  }
  return status;
}

static int ident(const char *s) {
  if (!((*s >= 'A' && *s <= 'Z') || (*s >= 'a' && *s <= 'z') || *s == '_'))
    return 0;
  for (; *s; ++s)
    if (!( (*s >= 'A' && *s <= 'Z') || (*s >= 'a' && *s <= 'z') ||
           (*s >= '0' && *s <= '9') || *s == '_' || *s == '.' || *s == '-'))
      return 0;
  return 1;
}

static int ref_ok(const char *s) { return !strcmp(s, "-") || ident(s); }

static int path_ok(const char *s) {
  if (!*s || *s == '/' || !strcmp(s, "-")) return 0;
  const char *start = s;
  for (;; ++s) {
    if (*s == '\\' || *s == ':' || (unsigned char)*s >= 127 ||
        (*s && (unsigned char)*s <= 32)) return 0;
    if (*s == '/' || !*s) {
      if (s == start || (s - start == 2 && start[0] == '.' && start[1] == '.'))
        return 0;
      if (!*s) return 1;
      start = s + 1;
    }
  }
}

static int relevant(const char *s, size_t n) {
  size_t i=0;
  while (i<n && blank((unsigned char)s[i])) ++i;
  if (n-i<5 || memcmp(s+i,"phys",4)) return 0;
  if (s[i+4]=='_') return 1;
  return n-i>=7 && !memcmp(s+i+4,"lib",3) &&
      (n-i==7 || blank((unsigned char)s[i+7]) || s[i+7]=='\r' || s[i+7]=='#');
}

static int number(const char *s, double *out) {
  const char *p = s;
  int neg = *p == '-';
  if (*p == '+' || *p == '-') ++p;
  size_t len = strlen(p), end = 0;
  uint64_t bits;
  if (tobj_parse_real_bits((const uint8_t *)p, 0, len, neg, &end, &bits) != 1 ||
      end != len)
    return 0;
  if (!(bits << 1)) bits = 0;
  memcpy(out, &bits, sizeof bits);
  return isfinite(*out);
}

static int nums(tobj_phys_record *r, char *const *tokens,
                unsigned offset, unsigned count, unsigned optional) {
  for (unsigned i = 0; i < count; ++i) {
    unsigned bit = 1u << (offset + i);
    if ((optional & (1u << i)) && !strcmp(tokens[i], "-")) continue;
    if (!number(tokens[i], &r->values[offset + i])) return 0;
    r->present |= bit;
  }
  return 1;
}

static int quat(const double *q) {
  double norm = 0;
  for (int i = 0; i < 4; ++i) norm += q[i] * q[i];
  return fabs(norm - 1) <= 1e-6;
}

static int mode_is(const char *mode, const char *a, const char *b) {
  return !strcmp(mode, a) || !strcmp(mode, b);
}

static int parse_record(tobj_phys_record *r, char **t, size_t n) {
  double *v = r->values;
  switch (r->kind) {
    case TOBJ_PHYS_GRAVITY:
      return n == 3 && nums(r, t, 0, 3, 0);
    case TOBJ_PHYS_FILTER:
      return n == 1 && mode_is(r->mode = t[0], "all", "listed");
    default: break;
  }
  if (!n || !ident(t[0])) return 0;
  r->id = t[0];
  switch (r->kind) {
    case TOBJ_PHYS_BODY:
      return n == 9 && (mode_is(r->mode = t[1], "static", "kinematic") ||
          !strcmp(t[1], "dynamic")) && nums(r, t+2, 0, 7, 0) && quat(v+3);
    case TOBJ_PHYS_MASS: {
      if (n != 11 || !nums(r, t+1, 0, 10, 0) || v[0] <= 0) return 0;
      double scale = fmax(v[4], fmax(v[5], v[6]));
      if (scale <= 0) return 0;
      /* Half the trace minus inertia is the second-moment tensor. */
      double a = (v[5]/scale + v[6]/scale - v[4]/scale) / 2;
      double b = (v[4]/scale + v[6]/scale - v[5]/scale) / 2;
      double c = (v[4]/scale + v[5]/scale - v[6]/scale) / 2;
      double x = -v[7]/scale, y = -v[8]/scale, z = -v[9]/scale;
      const double tol = 1e-10;
      return v[4] > 0 && v[5] > 0 && v[6] > 0 &&
          a >= -tol && b >= -tol && c >= -tol &&
          a*b-x*x >= -tol && a*c-y*y >= -tol && b*c-z*z >= -tol &&
          a*b*c+2*x*y*z-a*z*z-b*y*y-c*x*x >= -tol;
    }
    case TOBJ_PHYS_MATERIAL:
      return n == 4 && nums(r,t+1,0,3,0) &&
          v[0] >= 0 && v[1] >= 0 && v[2] >= 0 && v[2] <= 1;
    case TOBJ_PHYS_COLLIDER: {
      if (n < 4) return 0;
      r->names[0] = t[1]; r->names[1] = t[2]; r->mode = t[3];
      if (!ref_ok(t[1]) || !ref_ok(t[2])) return 0;
      if (mode_is(t[3], "triangle", "hull")) {
        if (n != 6) return 0;
        r->names[2] = t[4]; r->names[3] = t[5];
        return (path_ok(t[4]) || !strcmp(t[4], "-")) && ident(t[5]);
      }
      unsigned dimensions;
      if (!strcmp(t[3], "box")) dimensions = 3;
      else if (mode_is(t[3], "cylinder", "capsule")) dimensions = 2;
      else if (!strcmp(t[3], "sphere")) dimensions = 1;
      else if (!strcmp(t[3], "plane")) dimensions = 0;
      else return 0;
      if (n != 11 + dimensions || !nums(r,t+4,0,7+dimensions,0) ||
          !quat(v+3)) return 0;
      for (unsigned i = 0; i < dimensions; ++i)
        if (v[7+i] <= 0) return 0;
      return 1;
    }
    case TOBJ_PHYS_JOINT:
      if (n != 18) return 0;
      r->names[0] = t[1]; r->names[1] = t[2]; r->mode = t[3];
      return ref_ok(t[1]) && ref_ok(t[2]) &&
          (mode_is(t[3], "fixed", "free") ||
          mode_is(t[3], "revolute", "prismatic") ||
          mode_is(t[3], "spherical", "distance")) &&
          nums(r,t+4,0,14,0) && quat(v+3) && quat(v+10);
    case TOBJ_PHYS_LIMIT:
      return n == 5 && nums(r,t+1,0,4,15) &&
          ((r->present & 3) != 3 || v[0] <= v[1]) && v[2] >= 0 && v[3] >= 0;
    case TOBJ_PHYS_JOINT_DYNAMICS:
      return n == 5 && nums(r,t+1,0,4,0) && v[0]>=0 && v[1]>=0 && v[2]>=0;
    case TOBJ_PHYS_DRIVE:
      return n == 10 && ident(r->names[0] = t[1]) &&
          nums(r,t+2,0,8,240) && v[2]>=0 && v[3]>=0 &&
          ((r->present & 48) != 48 || v[4]<=v[5]) &&
          ((r->present & 192) != 192 || v[6]<=v[7]);
    case TOBJ_PHYS_MIMIC:
      return n == 4 && ident(r->names[0] = t[1]) && nums(r,t+2,0,2,0);
    case TOBJ_PHYS_PAIR:
      return n == 3 && ident(r->names[0] = t[1]) && strcmp(t[0],t[1]) &&
          mode_is(r->mode = t[2], "allow", "exclude");
    default: return 0;
  }
}

static int record_cmp(const void *aa, const void *bb) {
  const tobj_phys_record *a = aa, *b = bb;
  if (a->kind != b->kind) return (int)a->kind - (int)b->kind;
  if (!a->id || !b->id) return 0;
  int by_id = strcmp(a->id,b->id);
  return by_id || a->kind != TOBJ_PHYS_PAIR ? by_id :
      strcmp(a->names[0],b->names[0]);
}

static size_t lookup(tobj_phys_record *r, size_t n, tobj_phys_kind kind,
                     const char *id) {
  tobj_phys_record key = {0};
  key.kind = kind;
  key.id = id;
  tobj_phys_record *hit = bsearch(&key,r,n,sizeof *r,record_cmp);
  return hit ? (size_t)(hit-r) : ABSENT;
}

static int scalar(const tobj_phys_record *r) {
  return mode_is(r->mode,"revolute","prismatic");
}

static int reference(tobj_phys_record *r, size_t n, tobj_phys_record *p,
                     unsigned slot, tobj_phys_kind kind, const char *id,
                     int optional) {
  if (optional && !strcmp(id,"-")) return 1;
  p->refs[slot] = lookup(r,n,kind,id);
  return p->refs[slot] != ABSENT;
}

static const char *const DUPLICATE="duplicate physics record";
static const char *const MISSING="missing or invalid physics reference";
static const char *const JOINT_TYPE="record does not apply to this joint type";
static const char *const CYCLE="cyclic mimic relationship";

static const char *validate(tobj_phys_scene *s, tobj_phys_record *r, size_t *line) {
  size_t n = s->count;
  qsort(r,n,sizeof *r,record_cmp);
  for (size_t i=0; i<n; ++i) {
    tobj_phys_record *p = r+i;
    *line = p->line;
    if (i && !record_cmp(r+i-1,p)) return DUPLICATE;
    switch (p->kind) {
      case TOBJ_PHYS_BODY:
        if (!strcmp(p->mode,"dynamic") &&
            lookup(r,n,TOBJ_PHYS_MASS,p->id)==ABSENT) return MISSING;
        break;
      case TOBJ_PHYS_MASS:
        if (!reference(r,n,p,0,TOBJ_PHYS_BODY,p->id,0)) return MISSING;
        break;
      case TOBJ_PHYS_COLLIDER:
        if (!reference(r,n,p,0,TOBJ_PHYS_BODY,p->names[0],1) ||
            !reference(r,n,p,1,TOBJ_PHYS_MATERIAL,p->names[1],1)) return MISSING;
        if ((!strcmp(p->mode,"plane") && p->refs[0]!=ABSENT &&
             !strcmp(r[p->refs[0]].mode,"dynamic")) ||
            (p->names[2] && !strcmp(p->names[2],"-") && !s->host)) return MISSING;
        break;
      case TOBJ_PHYS_JOINT:
        if (!reference(r,n,p,0,TOBJ_PHYS_BODY,p->names[0],1) ||
            !reference(r,n,p,1,TOBJ_PHYS_BODY,p->names[1],1) ||
            p->refs[0]==p->refs[1]) return MISSING;
        break;
      case TOBJ_PHYS_LIMIT:
      case TOBJ_PHYS_JOINT_DYNAMICS:
      case TOBJ_PHYS_MIMIC:
      case TOBJ_PHYS_DRIVE: {
        const char *joint = p->kind==TOBJ_PHYS_DRIVE ? p->names[0] : p->id;
        if (!reference(r,n,p,0,TOBJ_PHYS_JOINT,joint,0)) return MISSING;
        const tobj_phys_record *j = r+p->refs[0];
        if (!scalar(j) &&
            (p->kind!=TOBJ_PHYS_LIMIT || strcmp(j->mode,"distance") ||
             (p->present & 12) || p->values[0]<0 || p->values[1]<0))
          return JOINT_TYPE;
        if (p->kind==TOBJ_PHYS_MIMIC) {
          if (!reference(r,n,p,1,TOBJ_PHYS_JOINT,p->names[0],0)) return MISSING;
          if (strcmp(j->mode,r[p->refs[1]].mode)) return JOINT_TYPE;
        }
        break;
      }
      case TOBJ_PHYS_PAIR:
        if (!reference(r,n,p,0,TOBJ_PHYS_COLLIDER,p->id,0) ||
            !reference(r,n,p,1,TOBJ_PHYS_COLLIDER,p->names[0],0)) return MISSING;
        break;
      default: break;
    }
  }
  /* Traverse the mimic graph once, using its spare reference slot as color. */
  for (size_t i=0; i<n; ++i) {
    if (r[i].kind!=TOBJ_PHYS_MIMIC || r[i].refs[2]==0) continue;
    size_t j=i;
    while (j!=ABSENT && r[j].refs[2]==ABSENT) {
      r[j].refs[2]=1;
      j=lookup(r,n,TOBJ_PHYS_MIMIC,r[j].names[0]);
    }
    if (j!=ABSENT && r[j].refs[2]==1) { *line=r[j].line; return CYCLE; }
    j=i;
    while (j!=ABSENT && r[j].refs[2]==1) {
      r[j].refs[2]=0;
      j=lookup(r,n,TOBJ_PHYS_MIMIC,r[j].names[0]);
    }
  }
  for (size_t i=0; i<n; ++i)
    if (r[i].kind==TOBJ_PHYS_MIMIC) r[i].refs[2]=ABSENT;
  return NULL;
}

static tobj_result parse_document(tobj_phys_scene *out, const void *bytes,
    size_t len, const char *source, const char *host, int obj,
    const tobj_phys_config *cfg, tobj_phys_error *err) {
  if (!out) return TOBJ_ERR_INVALID_ARG;
  memset(out,0,sizeof *out);
  if (err) memset(err,0,sizeof *err);
  if (!source) source="";
  if (!bytes && len)
    return error_at(err,TOBJ_ERR_INVALID_ARG,source,0,"null input with nonzero length");
  const char *data = bytes ? bytes : "";
  size_t max_bytes=cfg && cfg->max_bytes ? cfg->max_bytes : MAX_BYTES;
  size_t max_line=cfg && cfg->max_line ? cfg->max_line : MAX_LINE;
  size_t max_records=cfg && cfg->max_records ? cfg->max_records : MAX_RECORDS;
  if (!obj && len>max_bytes)
    return error_at(err,TOBJ_ERR_LIMIT_EXCEEDED,source,0,"input limit exceeded");
  /* In an OBJ only physics lines are copied and limited; geometry is skipped. */
  size_t capacity=0, text_len=0;
  for (size_t i=0; i<len;) {
    size_t start=i;
    while (i<len && data[i]!='\n') ++i;
    if (!obj || relevant(data+start,i-start)) {
      ++capacity;
      text_len+=i-start+1;
    }
    if (i<len) ++i;
  }
  if (obj && !capacity) return TOBJ_OK;
  if (obj && text_len>max_bytes)
    return error_at(err,TOBJ_ERR_LIMIT_EXCEEDED,source,0,"input limit exceeded");
  /* Bound allocations independently of runs of comments or blank records. */
  if (capacity>max_records) capacity=max_records;
  tobj_allocator a=cfg ? cfg->allocator : (tobj_allocator){0};
  if (!a.alloc && !a.free) a=tobj_default_allocator();
  if (!a.alloc || !a.free)
    return error_at(err,TOBJ_ERR_INVALID_ARG,source,0,"incomplete allocator");
  size_t source_len=strlen(source)+1, host_len=host ? strlen(host)+1 : 0;
  if (source_len>SIZE_MAX-host_len || text_len>=SIZE_MAX-source_len-host_len ||
      capacity>(SIZE_MAX-source_len-host_len-text_len-1)/sizeof(tobj_phys_record))
    return error_at(err,TOBJ_ERR_OVERFLOW,source,0,"size overflow");
  size_t size=capacity*sizeof(tobj_phys_record)+text_len+1+source_len+host_len;
  if (a.max_alloc_size && size>a.max_alloc_size)
    return error_at(err,TOBJ_ERR_LIMIT_EXCEEDED,source,0,"allocation limit exceeded");
  tobj_phys_record *r=a.alloc(a.user_data,size,_Alignof(tobj_phys_record));
  if (!r) return error_at(err,TOBJ_ERR_ALLOC,source,0,"allocation failed");
  char *text=(char *)(r+capacity);
  char *source_copy=text+text_len+1;
  memcpy(source_copy,source,source_len);
  char *host_copy=host ? source_copy+source_len : NULL;
  if (host) memcpy(host_copy,host,host_len);
  tobj_phys_scene s={r,0,source_copy,host_copy,a,r,size};
  size_t line=0, library_line=0, used=0;
  int version=0;
  char *library=NULL;
  tobj_result status=TOBJ_ERR_PARSE;
  const char *message="invalid physics record";
  for (size_t pos=0; pos<len;) {
    size_t end=pos;
    while (end<len && data[end]!='\n') ++end;
    ++line;
    size_t start=pos;
    pos=end+(end<len);
    if (obj && !relevant(data+start,end-start)) continue;
    if (end-start>max_line) {
      status=TOBJ_ERR_LIMIT_EXCEEDED; message="line limit exceeded"; goto fail;
    }
    if (memchr(data+start,0,end-start)) { message="embedded NUL"; goto fail; }
    char *p=text+used;
    memcpy(p,data+start,end-start);
    used+=end-start+1;
    p[end-start]=0;
    if (end>start && p[end-start-1]=='\r') p[end-start-1]=0;
    char *comment=strchr(p,'#');
    if (comment) *comment=0;
    while (blank(*p)) ++p;
    if (!*p) continue;
    char *keyword=p;
    while (*p && !blank(*p)) ++p;
    if (*p) *p++=0;
    int is_library=!strcmp(keyword,"physlib");
    char *tokens[18];
    size_t count=0;
    while (*p) {
      while (blank(*p)) ++p;
      if (!*p) break;
      if (count==sizeof tokens/sizeof *tokens) goto fail;
      tokens[count++]=p;
      while (*p && !blank(*p)) ++p;
      if (*p) *p++=0;
    }
    if (is_library) {
      if (!obj || library || version || count!=1 || !path_ok(tokens[0])) goto fail;
      library=tokens[0]; library_line=line;
      continue;
    }
    if (!strcmp(keyword,"phys_version")) {
      if (version || library || count!=1) goto fail;
      if (strcmp(tokens[0],"1")) {
        status=TOBJ_ERR_UNSUPPORTED; message="unsupported physics version"; goto fail;
      }
      version=1;
      continue;
    }
    if (!version) { message="expected phys_version 1"; goto fail; }
    size_t kind=0;
    while (kind<sizeof keywords/sizeof *keywords && strcmp(keyword,keywords[kind]))
      ++kind;
    if (kind==sizeof keywords/sizeof *keywords) {
      status=TOBJ_ERR_UNSUPPORTED; message="unknown physics keyword"; goto fail;
    }
    if (s.count==capacity) {
      status=TOBJ_ERR_LIMIT_EXCEEDED; message="record limit exceeded"; goto fail;
    }
    tobj_phys_record *record=r+s.count;
    memset(record,0,sizeof *record);
    record->kind=(tobj_phys_kind)kind;
    record->line=line;
    for (unsigned i=0;i<3;++i) record->refs[i]=ABSENT;
    if (!parse_record(record,tokens,count)) goto fail;
    if (record->kind==TOBJ_PHYS_PAIR && strcmp(record->id,record->names[0])>0) {
      const char *tmp=record->id;
      record->id=record->names[0]; record->names[0]=tmp;
    }
    ++s.count;
  }
  if (library) {
    tobj_mtl_source input={0};
    status=cfg && cfg->resolve ? cfg->resolve(cfg->user_data,source,library,&input)
                              : TOBJ_ERR_NOT_FOUND;
    if (status==TOBJ_OK && !input.data && input.len) {
      if (input.release) input.release(input.release_ud,input.data,input.len);
      status=TOBJ_ERR_INVALID_ARG;
    }
    if (status!=TOBJ_OK) {
      line=library_line; message="cannot resolve physics library"; goto fail;
    }
    /* Rebase relative mesh references to this library's directory. */
    const char *slash=strrchr(source,'/');
    size_t prefix=slash ? (size_t)(slash-source)+1 : 0;
    size_t name_len=strlen(library)+1;
    char *name=NULL;
    if (prefix<=SIZE_MAX-name_len &&
        (!a.max_alloc_size || prefix+name_len<=a.max_alloc_size))
      name=a.alloc(a.user_data,prefix+name_len,1);
    if (name) {
      memcpy(name,source,prefix);
      memcpy(name+prefix,library,name_len);
      status=parse_document(out,input.data,input.len,name,source,0,cfg,err);
      a.free(a.user_data,name,prefix+name_len);
    } else status=error_at(err,TOBJ_ERR_ALLOC,source,library_line,"allocation failed");
    if (input.release) input.release(input.release_ud,input.data,input.len);
    tobj_phys_free(&s);
    return status;
  }
  if (!version) {
    if (!obj) { message="missing physics version"; goto fail; }
    tobj_phys_free(&s);
    return TOBJ_OK;
  }
  if ((message=validate(&s,r,&line))) goto fail;
  *out=s;
  return TOBJ_OK;
fail:
  tobj_phys_free(&s);
  return error_at(err,status,source,line,message);
}

tobj_result tobj_phys_parse(tobj_phys_scene *out,const void *bytes,size_t len,
    const char *source,const tobj_phys_config *cfg,tobj_phys_error *err) {
  return parse_document(out,bytes,len,source,NULL,0,cfg,err);
}

tobj_result tobj_phys_parse_obj(tobj_phys_scene *out,const void *bytes,size_t len,
    const char *source,const tobj_phys_config *cfg,tobj_phys_error *err) {
  return parse_document(out,bytes,len,source,source ? source : "",1,cfg,err);
}

void tobj_phys_free(tobj_phys_scene *s) {
  if (!s) return;
  if (s->storage) s->allocator.free(s->allocator.user_data,s->storage,s->storage_size);
  memset(s,0,sizeof *s);
}

typedef struct { char *buf; size_t cap, len; } phys_writer;
static void append(phys_writer *w, const char *s, size_t n) {
  if (w->buf && w->len<w->cap) {
    size_t available=w->cap-w->len;
    memcpy(w->buf+w->len,s,n<available?n:available);
  }
  w->len=n>SIZE_MAX-w->len ? SIZE_MAX : w->len+n;
}
static void token(phys_writer *w, const char *s) {
  append(w," ",1); append(w,s,strlen(s));
}

size_t tobj_phys_write(const tobj_phys_scene *s,char *buf,size_t cap) {
  if (buf && cap) buf[0]=0;
  if (!s || !s->storage) return 0;
  phys_writer w={buf,cap,0};
  append(&w,"phys_version 1\n",15);
  for (size_t i=0;i<s->count;++i) {
    const tobj_phys_record *r=s->records+i;
    const char *keyword=keywords[r->kind];
    append(&w,keyword,strlen(keyword));
    if (r->id) token(&w,r->id);
    if (r->names[0]) token(&w,r->names[0]);
    if (r->names[1]) token(&w,r->names[1]);
    if (r->mode) token(&w,r->mode);
    if (r->names[2]) token(&w,r->names[2]);
    if (r->names[3]) token(&w,r->names[3]);
    unsigned count=0;
    switch (r->kind) {
      case TOBJ_PHYS_LIMIT: count=4; break;
      case TOBJ_PHYS_DRIVE: count=8; break;
      default:
        for (unsigned j=0;j<14;++j) if (r->present & (1u<<j)) count=j+1;
    }
    for (unsigned j=0;j<count;++j) {
      if (!(r->present & (1u<<j))) { token(&w,"-"); continue; }
      uint64_t bits;
      memcpy(&bits,&r->values[j],sizeof bits);
      char tmp[48];
      size_t n=tobj_fmt_real_bits(tmp,sizeof tmp,bits);
      append(&w," ",1); append(&w,tmp,n);
    }
    append(&w,"\n",1);
  }
  if (buf && cap) buf[w.len<cap ? w.len : cap-1]=0;
  return w.len;
}

static int mesh_object(const char *data,size_t len,const char *name) {
  size_t hits=0, name_len=strlen(name);
  int active=0, faces=0;
  for (size_t i=0;i<len;) {
    size_t start=i;
    while (i<len && data[i]!='\n') ++i;
    size_t end=i;
    if (i<len) ++i;
    while (start<end && blank(data[start])) ++start;
    if (end-start<2 || !blank(data[start+1])) continue;
    if (data[start]=='f' && active) faces=1;
    if (data[start]!='o') continue;
    start+=2;
    while (start<end && blank(data[start])) ++start;
    const char *comment=memchr(data+start,'#',end-start);
    if (comment) end=(size_t)(comment-data);
    while (end>start && (blank(data[end-1]) || data[end-1]=='\r')) --end;
    active=end-start==name_len && !memcmp(data+start,name,name_len);
    if (active) ++hits;
  }
  return hits==1 && faces;
}

static int asset_cmp(const void *aa, const void *bb) {
  const tobj_phys_record *a=*(const tobj_phys_record *const *)aa;
  const tobj_phys_record *b=*(const tobj_phys_record *const *)bb;
  int c=strcmp(a->names[2],b->names[2]);
  return c ? c : (a->line>b->line)-(a->line<b->line);
}

/* Each distinct asset is resolved and loaded once, then every collider that
 * names it is checked against its object list. */
tobj_result tobj_phys_validate_meshes(const tobj_phys_scene *s,
    const void *host_obj,size_t host_len,const tobj_phys_config *cfg,
    tobj_phys_error *err) {
  if (!s) return TOBJ_ERR_INVALID_ARG;
  if (err) memset(err,0,sizeof *err);
  size_t count=0;
  for (size_t i=0;i<s->count;++i)
    count+=s->records[i].kind==TOBJ_PHYS_COLLIDER && s->records[i].names[2];
  if (!count) return TOBJ_OK;
  tobj_allocator a=s->allocator;
  size_t bytes=count*sizeof(const tobj_phys_record *);
  if (count>SIZE_MAX/sizeof(const tobj_phys_record *) ||
      (a.max_alloc_size && bytes>a.max_alloc_size))
    return error_at(err,TOBJ_ERR_LIMIT_EXCEEDED,s->source,0,"allocation limit exceeded");
  const tobj_phys_record **order=a.alloc(a.user_data,bytes,_Alignof(const tobj_phys_record *));
  if (!order) return error_at(err,TOBJ_ERR_ALLOC,s->source,0,"allocation failed");
  count=0;
  for (size_t i=0;i<s->count;++i)
    if (s->records[i].kind==TOBJ_PHYS_COLLIDER && s->records[i].names[2])
      order[count++]=s->records+i;
  qsort(order,count,sizeof *order,asset_cmp);
  tobj_result status=TOBJ_OK;
  const char *message=NULL;
  size_t line=0;
  for (size_t i=0;i<count && status==TOBJ_OK;) {
    const char *asset=order[i]->names[2];
    size_t group=i;
    while (group<count && !strcmp(order[group]->names[2],asset)) ++group;
    tobj_mtl_source input={0};
    line=order[i]->line;
    if (!strcmp(asset,"-")) { input.data=host_obj; input.len=host_len; }
    else status=cfg && cfg->resolve ?
        cfg->resolve(cfg->user_data,s->source,asset,&input) : TOBJ_ERR_NOT_FOUND;
    if (status!=TOBJ_OK) { message="cannot resolve collision mesh"; break; }
    message="invalid collision mesh object";
    if (!input.data) status=TOBJ_ERR_PARSE;
    else {
      tobj_scene_d geometry={0};
      tobj_load_config config=tobj_default_config();
      if (cfg && (cfg->allocator.alloc || cfg->allocator.free))
        config.allocator=cfg->allocator;
      status=tobj_load_obj_from_memory_d(&geometry,input.data,input.len,&config,NULL);
      tobj_scene_free_d(&geometry);
    }
    for (; i<group && status==TOBJ_OK; ++i) {
      line=order[i]->line;
      if (!mesh_object((const char *)input.data,input.len,order[i]->names[3]))
        status=TOBJ_ERR_PARSE;
    }
    if (input.release) input.release(input.release_ud,input.data,input.len);
    i=group;
  }
  a.free(a.user_data,order,bytes);
  return status==TOBJ_OK ? TOBJ_OK : error_at(err,status,s->source,line,message);
}
