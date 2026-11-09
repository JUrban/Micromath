#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "theorem-dump.h"

static void check(bool ok, const char *what) {
  if (!ok) { fprintf(stderr,"Metadata index: %s\n",what); exit(EXIT_FAILURE); }
}
static char *copy(const char *s) {
  char *p=malloc(strlen(s)+1); check(p!=NULL,"string allocation"); strcpy(p,s); return p;
}
static void verify(const TheoremMetadata *m, size_t n) {
  char key[80]; uint64_t value; SymbolSyntax syntax;
  for (size_t i=n;i--;) {
    snprintf(key,sizeof(key),"library.item.%zu",i);
    check(theorem_metadata_symbol_id(m,key,&value) && value==X,"symbol zero lookup");
    check(theorem_metadata_theorem_id(m,key,&value) && value==1,"theorem lookup");
    check(theorem_metadata_symbol(m,key,&value) && value==i+2,"display lookup");
    check(theorem_metadata_name_exists(m,key),"display collision lookup");
    const char *name=theorem_metadata_name(m,i+2);
    check(name && !strcmp(name,key),"name by symbol");
    check(theorem_metadata_property(m,key,&value) && value==i,"property lookup");
    check(theorem_metadata_syntax(m,i+2,&syntax) && syntax.arity==2 && !syntax.bind_mask,"syntax lookup");
  }
  check(!theorem_metadata_symbol_id(m,"absent",&value) &&
        !theorem_metadata_name_exists(m,"absent") &&
        !theorem_metadata_theorem_id(m,"absent",&value) &&
        !theorem_metadata_symbol(m,"absent",&value) &&
        !theorem_metadata_property(m,"absent",&value) &&
        !theorem_metadata_name(m,UINT64_MAX) &&
        !theorem_metadata_syntax(m,UINT64_MAX,&syntax),"missing entries");
}
static FILE *snapshot(const TheoremMetadata *m) {
  FILE *f=tmpfile(); check(f && dump_theorem_snapshot_metadata(f,m),"snapshot"); rewind(f); return f;
}
int main(int argc, char **argv) {
  size_t n=argc>1 ? strtoul(argv[1],NULL,10) : 20000;
  check(n>0 && n<1000000 && init() && rule_refl(X,1),"fixture");
  TheoremMetadata m={0}; char key[80]; uint64_t value;
  clock_t start=clock();
  for (size_t i=0;i<n;++i) {
    snprintf(key,sizeof(key),"library.item.%zu",i);
    check(theorem_metadata_add_symbol_id(&m,key,X) &&
          theorem_metadata_add_theorem_id(&m,key,1) &&
          theorem_metadata_add_name(&m,i+2,key) &&
          theorem_metadata_add_property(&m,key,i) &&
          theorem_metadata_add_syntax(&m,i+2,2,0) &&
          theorem_metadata_add_infix(&m,i+2," + "),"append metadata");
  }
  clock_t added=clock();
  verify(&m,n); verify(&m,n);
  clock_t found=clock();
  check(!theorem_metadata_add_symbol_id(&m,"library.item.0",Y) &&
        !theorem_metadata_add_theorem_id(&m,"library.item.0",0) &&
        !theorem_metadata_add_property(&m,"library.item.0",1) &&
        !theorem_metadata_add_name(&m,n+2,"library.item.0") &&
        !theorem_metadata_add_name(&m,2,"different") &&
        !theorem_metadata_add_syntax(&m,2,1,0) &&
        theorem_metadata_add_infix(&m,2," + ") &&
        !theorem_metadata_add_infix(&m,2," - "),"duplicates and idempotent infix");
  FILE *before=snapshot(&m);
  theorem_metadata_unindex(&m);
  FILE *after=snapshot(&m);
  int a,b;
  do { a=fgetc(before); b=fgetc(after); check(a==b,"indexes never change snapshot bytes"); } while(a!=EOF);
  fclose(after); rewind(before);
  free_theorem_metadata(&m);
  check(load_theorem_snapshot(before,&m),"load indexed metadata"); fclose(before);
  verify(&m,n);
  /* Bulk append after indexes are populated, as in the SAT/SMT exporters
   * and checkpoint writer. Then return to the regular add APIs. */
  PrintName *names=malloc((m.name_count+1)*sizeof(*names)); check(names!=NULL,"bulk allocation");
  memcpy(names,m.names,m.name_count*sizeof(*names)); free(m.names); m.names=names;
  m.names[m.name_count++]=(PrintName){UINT64_MAX,copy("bulk")};
  check(theorem_metadata_symbol(&m,"bulk",&value) && value==UINT64_MAX &&
        theorem_metadata_add_name(&m,n+3,"afterBulk"),"lookup after moving/appending array");
  m.theorem_ids=realloc(m.theorem_ids,(m.theorem_id_count+1)*sizeof(*m.theorem_ids));
  check(m.theorem_ids!=NULL,"bulk theorem allocation");
  m.theorem_ids[m.theorem_id_count++]=(TheoremIdentifier){copy("bulk.theorem"),0};
  check(theorem_metadata_theorem_id(&m,"bulk.theorem",&value) && value==0 &&
        theorem_metadata_add_theorem_id(&m,"afterBulk",1),"bulk theorem and slot zero");
  check(theorem_metadata_add_name(&m,n+4,"toEdit"),"edit fixture");
  theorem_metadata_unindex(&m);
  free((void *)m.names[m.name_count-1].name); m.names[m.name_count-1].name=copy("edited");
  check(theorem_metadata_index(&m) && theorem_metadata_symbol(&m,"edited",&value) &&
        !theorem_metadata_symbol(&m,"toEdit",&value),"explicit invalidation");
  free_theorem_metadata(&m);
  check(!m.lookup,"free indexes");
  /* Untrusted names may be ambiguous. Keep role resolution independent and
   * detect duplicates appended after a successful lookup. */
  PrintName duplicates[]={{X,"same"},{Y,"same"},{X,"true"}};
  m=(TheoremMetadata){.names=duplicates,.name_count=1};
  check(theorem_metadata_symbol(&m,"same",&value) && value==X,"borrowed read-only view");
  check(theorem_metadata_index(&m) && theorem_metadata_symbol(&m,"same",&value),"indexed view");
  m.name_count=3;
  check(!theorem_metadata_symbol(&m,"same",&value) && !theorem_metadata_symbol(&m,"true",&value),"ambiguous and reserved names");
  check(theorem_metadata_name_exists(&m,"same") && theorem_metadata_name_exists(&m,"true"),"ambiguous names still collide");
  m.roles.truth=2;
  check(theorem_metadata_symbol(&m,"true",&value) && value==2,"role precedence");
  theorem_metadata_unindex(&m); /* Borrowed arrays must not be freed. */
  printf("Metadata indexes: %zu entries/table; add %.3fs, two lookup passes %.3fs; round trip and mutation checks passed.\n",
         n,(double)(added-start)/CLOCKS_PER_SEC,(double)(found-added)/CLOCKS_PER_SEC);
  return 0;
}
