#include "../tobj_phys.h"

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

static int check_file(const char *path, int dump) {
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
  if (!result) result=tobj_phys_validate_meshes(&scene,obj ? bytes.data : NULL,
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
  if (argc==2) return check_file(argv[1],0);
  if (argc==3 && !strcmp(argv[1],"--dump")) return check_file(argv[2],1);
  static const char doc[]=
    "phys_version 1\r\n"
    "phys_joint hinge - arm revolute 0 0 0 1 0 0 0 0 0 0 1 0 0 0\n"
    "phys_limit hinge - 1 - 4\n"
    "phys_body arm dynamic 0 0 0 1 0 0 0\n"
    "phys_mass arm 1 0 0 0 1 1 1 0 0 0\n"
    "phys_gravity 0 0 -9.81 # SI\n";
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
  assert(!one.storage);
  assert(check_file("phys/linked.obj",0)==0);
  return 0;
}
