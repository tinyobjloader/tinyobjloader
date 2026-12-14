#include "../src/tobj_phys.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void release(void *user, const uint8_t *data, size_t len) {
  (void)len;
  if (user) ++*(int *)user;
  free((void *)data);
}

static tobj_result resolve(void *user, const char *base, const char *relative,
                           tobj_mtl_source *out) {
  char path[4096];
  const char *slash = strrchr(base, '/');
  size_t prefix = slash ? (size_t)(slash-base)+1 : 0;
  if (prefix+strlen(relative)>=sizeof path) return TOBJ_ERR_LIMIT_EXCEEDED;
  memcpy(path,base,prefix);
  strcpy(path+prefix,relative);
  FILE *f=fopen(path,"rb");
  if (!f) return TOBJ_ERR_NOT_FOUND;
  if (fseek(f,0,SEEK_END)) { fclose(f); return TOBJ_ERR_IO; }
  long n=ftell(f);
  if (n<0 || fseek(f,0,SEEK_SET)) { fclose(f); return TOBJ_ERR_IO; }
  uint8_t *data=malloc((size_t)n+1);
  if (!data) { fclose(f); return TOBJ_ERR_ALLOC; }
  if (fread(data,1,(size_t)n,f)!=(size_t)n) {
    free(data); fclose(f); return TOBJ_ERR_IO;
  }
  fclose(f);
  *out=(tobj_mtl_source){data,(size_t)n,release,user};
  return TOBJ_OK;
}

static int check_file(const char *path, int dump, int meshes) {
  tobj_mtl_source bytes={0};
  tobj_phys_scene scene={0};
  tobj_phys_error error={0};
  tobj_phys_config config={0};
  config.resolve=resolve;
  if (resolve(NULL,"",path,&bytes)) return 1;
  int obj=strlen(path)>=4 && !strcmp(path+strlen(path)-4,".obj");
  tobj_result result=obj ?
      tobj_phys_parse_obj(&scene,bytes.data,bytes.len,path,&config,&error) :
      tobj_phys_parse(&scene,bytes.data,bytes.len,path,&config,&error);
  if (!result && meshes) result=tobj_phys_validate_meshes(&scene,obj ? bytes.data : NULL,
                                               obj ? bytes.len : 0,&config,&error);
  if (result) fprintf(stderr,"%s:%zu: %s\n",error.source,error.line,
                      error.message ? error.message : "physics check failed");
  if (!result && dump) {
    size_t n=tobj_phys_write(&scene,NULL,0);
    char *canonical=malloc(n+1);
    if (!canonical) result=TOBJ_ERR_ALLOC;
    else {
      tobj_phys_write(&scene,canonical,n+1);
      fwrite(canonical,1,n,stdout);
      free(canonical);
    }
  }
  tobj_phys_free(&scene);
  bytes.release(bytes.release_ud,bytes.data,bytes.len);
  return result!=TOBJ_OK;
}

static void *fail_alloc(void *user, size_t size, size_t align) {
  (void)user; (void)size; (void)align;
  return NULL;
}

static void unused_free(void *user, void *ptr, size_t size) {
  (void)user; (void)ptr; (void)size;
  assert(0);
}

int main(int argc,char **argv) {
  if (argc==2) return check_file(argv[1],0,1);
  if (argc==3 && !strcmp(argv[1],"--dump")) return check_file(argv[2],1,1);
  /* Parse and print canonical form without resolving mesh assets. */
  if (argc==3 && !strcmp(argv[1],"--parse")) return check_file(argv[2],1,0);
  static const char doc[]=
    "phys_version 1\r\n"
    "phys_joint hinge - arm revolute 0 0 0 1 0 0 0 0 0 0 1 0 0 0\n"
    "phys_limit hinge - 1 - 4\n"
    "phys_body arm dynamic 0 0 0 1 0 0 0\n"
    "phys_mass arm 1 0 0 0 1 1 1 0 0 0\n"
    "phys_gravity 0 0 -9.81 # SI\n"
    "phys_material m 1. .5 0e0\n";
  tobj_phys_scene one={0}, two={0};
  tobj_phys_error err={0};
  assert(tobj_phys_parse(&one,doc,sizeof doc-1,"test.phys",NULL,&err)==TOBJ_OK);
  size_t n=tobj_phys_write(&one,NULL,0);
  char *canonical=malloc(n+1), *again=malloc(n+1);
  assert(canonical && again);
  assert(tobj_phys_write(&one,canonical,n+1)==n);
  assert(tobj_phys_parse(&two,canonical,n,"test.phys",NULL,&err)==TOBJ_OK);
  assert(tobj_phys_write(&two,again,n+1)==n);
  assert(!strcmp(canonical,again));
  free(canonical);
  free(again);
  tobj_phys_free(&one);
  tobj_phys_free(&two);

  static const char obj[]=
     "phys_version 1\nphys_collider floor - - triangle - ground\n"
     "o ground\nv 0 0 0\nv 1 0 0\nv 0 1 0\ng subgroup\nf 1 2 3\n";
  assert(tobj_phys_parse_obj(&one,obj,sizeof obj-1,"mesh.obj",NULL,&err)==TOBJ_OK);
  assert(tobj_phys_validate_meshes(&one,obj,sizeof obj-1,NULL,&err)==TOBJ_OK);
  assert(tobj_phys_validate_meshes(&one,NULL,0,NULL,&err)!=TOBJ_OK);
  tobj_phys_free(&one);
  static const char *const invalid[]={
    "phys_version 2\n", "phys_version 1\nphys_gravity 0 nan 1\n",
    "phys_version 1\nphys_mass missing 1 0 0 0 1 1 1 0 0 0\n",
    "phys_version 1\nphys_gravity 0 0 0\nphys_gravity 1 0 0\n",
    "physlib a.phys\nphys_version 1\n", "phys_version 1\nphys_unknown 0\n",
    "phys_version 1\nphys_body a dynamic 0 0 0 1 0 0 0\n",
  };
  for (size_t i=0;i<sizeof invalid/sizeof *invalid;++i) {
    assert(tobj_phys_parse_obj(&one,invalid[i],strlen(invalid[i]),"bad.obj",NULL,&err));
    assert(!one.storage && err.line>0);
  }
  tobj_phys_config limited={0};
  limited.max_records=1;
  assert(tobj_phys_parse(&one,doc,sizeof doc-1,"test.phys",&limited,&err)==
         TOBJ_ERR_LIMIT_EXCEEDED);
  assert(!one.storage);
  limited.max_records=0;
  limited.allocator.alloc=fail_alloc;
  limited.allocator.free=unused_free;
  assert(tobj_phys_parse(&one,doc,sizeof doc-1,"test.phys",&limited,&err)==TOBJ_ERR_ALLOC);
  assert(err.message && !strcmp(err.message,"allocation failed"));
  limited.allocator.free=NULL;
  assert(tobj_phys_parse(&one,doc,sizeof doc-1,"test.phys",&limited,&err)==TOBJ_ERR_INVALID_ARG);
  assert(err.message);
  assert(tobj_phys_parse(&one,NULL,1,"test.phys",NULL,&err)==TOBJ_ERR_INVALID_ARG && err.message);
  assert(!one.storage);
  assert(check_file("phys/linked.obj",0,1)==0);

  /* Physics limits do not apply to geometry lines of the hosting OBJ. */
  size_t big=8000;
  char *wide=malloc(big+64);
  assert(wide);
  strcpy(wide,"phys_version 1\nf");
  size_t w=strlen(wide);
  while (w<big) { wide[w++]=' '; wide[w++]='1'; }
  memcpy(wide+w,"\nphys_gravity 0 0 -1\n",22);
  w+=21;
  assert(tobj_phys_parse_obj(&one,wide,w,"wide.obj",NULL,&err)==TOBJ_OK);
  assert(one.count==1);
  tobj_phys_free(&one);
  wide[16]=0;
  assert(tobj_phys_parse_obj(&one,wide,w,"wide.obj",NULL,&err)==TOBJ_OK);
  tobj_phys_free(&one);
  free(wide);

  static const char every[]=
    "phys_version 1\n"
    "phys_filter listed\n"
    "phys_material rubber 0.9 0.75 0.5\n"
    "phys_body base static 0 0 0 1 0 0 0\n"
    "phys_body a dynamic 0 0 1 1 0 0 0\n"
    "phys_body b kinematic 0 0 2 0.5 0.5 0.5 0.5\n"
    "phys_mass a 2.5 0 0 0.1 1 2 2.5 0 0 0\n"
    "phys_collider c_box a rubber box 0 0 0 1 0 0 0 1 2 3\n"
    "phys_collider c_cap b - capsule 0 0 0 1 0 0 0 0.25 1\n"
    "phys_collider c_cyl b - cylinder 0 0 0 1 0 0 0 0.25 1e-3\n"
    "phys_collider c_ground base - plane 0 0 0 1 0 0 0\n"
    "phys_joint j1 base a revolute 0 0 0 1 0 0 0 0 0 0 1 0 0 0\n"
    "phys_joint j2 a b revolute 0 0 0 1 0 0 0 0 0 0 1 0 0 0\n"
    "phys_joint rope - b distance 0 0 0 1 0 0 0 0 0 0 1 0 0 0\n"
    "phys_joint ball a - spherical 0 0 0 1 0 0 0 0 0 0 1 0 0 0\n"
    "phys_limit rope 0 2 - -\n"
    "phys_limit j1 -1.5 1.5 10 -\n"
    "phys_joint_dynamics j1 0.1 0 0 0\n"
    "phys_drive d1 j1 1 0 100 10 -1 1 - -\n"
    "phys_mimic j2 j1 -1 0.5\n"
    "phys_pair c_cap c_box allow\n"
    "phys_pair c_ground c_cyl exclude\n";
  assert(tobj_phys_parse(&one,every,sizeof every-1,"every.phys",NULL,&err)==TOBJ_OK);
  n=tobj_phys_write(&one,NULL,0);
  canonical=malloc(n+1);
  assert(canonical && tobj_phys_write(&one,canonical,n+1)==n);
  assert(strstr(canonical,"phys_pair c_box c_cap allow\n"));
  assert(strstr(canonical,"phys_drive d1 j1 1 0 100 10 -1 1 - -\n"));
  assert(strstr(canonical,"phys_collider c_cyl b - cylinder 0 0 0 1 0 0 0 0.25 0.001\n"));
  assert(tobj_phys_parse(&two,canonical,n,"every.phys",NULL,&err)==TOBJ_OK);
  assert(two.count==one.count);
  for (size_t i=0;i<one.count;++i)
    if (one.records[i].kind==TOBJ_PHYS_MIMIC)
      assert(one.records[one.records[i].refs[1]].kind==TOBJ_PHYS_JOINT &&
             !strcmp(one.records[one.records[i].refs[1]].id,"j1"));
  char small[8];
  memset(small,'x',sizeof small);
  assert(tobj_phys_write(&one,small,sizeof small)==n && small[7]==0);
  tobj_phys_scene empty={0};
  small[0]='x';
  assert(tobj_phys_write(&empty,small,sizeof small)==0 && small[0]==0);
  free(canonical);
  tobj_phys_free(&one);
  tobj_phys_free(&two);

  static const struct { const char *doc, *message; } rejected[]={
    {"phys_version 1\nphys_collider c - - sphere 0 0 0 1 0 0 0 1\n"
     "phys_collider c - - sphere 0 0 0 1 0 0 0 1\n","duplicate physics record"},
    {"phys_version 1\nphys_body a static 0 0 0 1 0 0 0\n"
     "phys_joint j a - revolute 0 0 0 1 0 0 0 0 0 0 1 0 0 0\n"
     "phys_mimic j j 1 0\n","cyclic mimic relationship"},
    {"phys_version 1\nphys_body a static 0 0 0 1 0 0 0\n"
     "phys_joint j a - fixed 0 0 0 1 0 0 0 0 0 0 1 0 0 0\n"
     "phys_limit j 0 1 - -\n","record does not apply to this joint type"},
    {"phys_version 1\nphys_collider c ghost - sphere 0 0 0 1 0 0 0 1\n",
     "missing or invalid physics reference"},
    {"phys_version 1\nphys_body a static 0 0 0 1 0 0 1\n",NULL},
    {"phys_version 1\nphys_body a dynamic 0 0 0 1 0 0 0\n"
     "phys_mass a 1 0 0 0 1 1 3 0 0 0\n",NULL},
    {"phys_version 1\nphys_collider c bad/name - sphere 0 0 0 1 0 0 0 1\n",NULL},
    {"phys_version 1\nphys_gravity 0 0 1e400\n",NULL},
    {"phys_version 1\nphys_gravity 0 0 1e\n",NULL},
    {"phys_version 1\nphys_gravity 0 0 .\n",NULL},
    {"phys_version 1\nphys_collider c - - triangle ../x.obj o\n",NULL},
  };
  for (size_t i=0;i<sizeof rejected/sizeof *rejected;++i) {
    assert(tobj_phys_parse(&one,rejected[i].doc,strlen(rejected[i].doc),"bad.phys",
                           NULL,&err)!=TOBJ_OK);
    assert(!one.storage);
    if (rejected[i].message) assert(!strcmp(err.message,rejected[i].message));
  }
  return 0;
}
