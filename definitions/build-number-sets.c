#include <stdlib.h>
#include <string.h>
#include "cli-file.h"
#include "number-sets.h"

static void usage(FILE *out) {
  fputs("Usage: definitions/build-number-sets THEORY.umd OUTPUT.umd\n"
        "Append omega, integers, and rationals, selected from univ(0).\n"
        "Requires at least one universe (positive finite count, w, or V).\n"
        "Builds definitions only; either file may be - for stdin/stdout.\n",out);
}
int main(int argc,char **argv) {
  if(argc==2 && (!strcmp(argv[1],"-h") || !strcmp(argv[1],"--help"))){usage(stdout);return 0;}
  if(argc!=3){usage(stderr);return EXIT_FAILURE;}
  FILE *in=!strcmp(argv[1],"-")?stdin:cli_fopen(argv[1],"rb");
  if(!in)return EXIT_FAILURE;
  TheoremMetadata metadata={0};
  definitions_require(load_theorem_snapshot(in,&metadata),"load theory snapshot");
  definitions_require(fgetc(in)==EOF && !ferror(in),"end of theory snapshot");
  if(in!=stdin)definitions_require(!fclose(in),"close input");
  DefinitionState *s=definitions_begin(&metadata,NULL);
  require_natural_set(s);require_integer_set(s);require_rational_set(s);
  FILE *out=!strcmp(argv[2],"-")?stdout:cli_fopen(argv[2],"wb");
  if(!out)return EXIT_FAILURE;
  definitions_require(dump_theorem_snapshot_metadata(out,&metadata) && !fflush(out),"write number sets snapshot");
  if(out!=stdout)definitions_require(!fclose(out),"close output");
  definitions_end(s);free_theorem_metadata(&metadata);return 0;
}
