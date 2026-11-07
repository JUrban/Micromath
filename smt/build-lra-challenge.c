#include "cli-file.h"
#include "lra-encoding.h"
#include <stdlib.h>
#include <string.h>
#ifdef MICROMATH_LIA
#define LABEL "LIA"
#define PROGRAM "smt/build-lia-challenge"
#define LOGIC "QF_LIA"
#define lra_encoding_begin lia_encoding_begin
#else
#define LABEL "LRA"
#define PROGRAM "smt/build-lra-challenge"
#define LOGIC "QF_LRA"
#endif
static void die(const char *message) { fprintf(stderr,LABEL " challenge: %s\n",message);exit(EXIT_FAILURE); }
static FILE *open_file(const char *path,const char *mode) { FILE *f=!strcmp(path,"-")?(mode[0]=='r'?stdin:stdout):cli_fopen(path,mode);if (!f) exit(EXIT_FAILURE);return f; }
static void close_file(FILE *f) { if (f!=stdin && f!=stdout && fclose(f)) die("close error"); }
static void usage(FILE *f) { fputs("Usage: " PROGRAM " THEORY.umd INPUT.smt2 CHALLENGE.umd [--cnf PROBLEM.cnf]\n"
  "Translate a nonincremental " LOGIC " problem. Finitary axioms suffice.\n"
  "Inputs may use - (only one at a time); either output may use - (not both).\n"
  "The challenge stores source assertions and source-variable mappings;\n"
  "SAT clauses are reconstructed by the prover, never stored as axioms.\n",f); }
int main(int argc,char **argv) {
  if (argc==2 && (!strcmp(argv[1],"-h") || !strcmp(argv[1],"--help"))) { usage(stdout);return 0; }
  if (argc!=4 && !(argc==6 && !strcmp(argv[4],"--cnf"))) { usage(stderr);return EXIT_FAILURE; }
  if (!strcmp(argv[1],"-") && !strcmp(argv[2],"-")) die("both inputs cannot use stdin");
  if (argc==6 && !strcmp(argv[3],argv[5])) die("outputs must differ");
  TheoremMetadata metadata={0};FILE *in=open_file(argv[1],"rb");
  definitions_require(load_theorem_snapshot(in,&metadata),"load theory");
  definitions_require(fgetc(in)==EOF && !ferror(in),"end of theory");close_file(in);
  DefinitionState *state=definitions_begin(&metadata,NULL);lra_encoding_begin(state,&metadata);
  in=open_file(argv[2],"r");lra_encoding_build(in,argv[2]);close_file(in);
  FILE *out=open_file(argv[3],"wb");definitions_require(dump_theorem_snapshot_metadata(out,&metadata) && !fflush(out),"write challenge");close_file(out);
  if (argc==6) { out=open_file(argv[5],"w");lra_write_cnf(out);close_file(out); }
  if (argc==6) {
    size_t global=0;for (size_t i=0;i<lra_clause_count();++i) global+=lra_clause(i).global;
    fprintf(stderr,LABEL " challenge: %zu variables, %zu Boolean atoms, %zu global clause obligations, %zu assertion clauses\n",lra_variable_count(),lra_boolean_count(),global,lra_clause_count()-global);
  } else fprintf(stderr,LABEL " challenge: %zu source variables\n",lra_variable_count());
  lra_encoding_end();definitions_end(state);free_theorem_metadata(&metadata);return 0;
}
