#include "encoding.h"
#include "cli-file.h"
#include <stdlib.h>
#include <string.h>

static void require(bool ok, const char *message) {
  if (!ok) { fprintf(stderr,"TPTP challenge: %s\n",message); exit(EXIT_FAILURE); }
}
static void usage(FILE *out) {
  fputs("Usage: tptp/build-challenge [--include DIR] AXIOMS.umd INPUT.p CHALLENGE.umd\n"
        "Encode untyped CNF/FOF using only definitions above the quantifier fragment.\n"
        "Include paths are relative to their file, then DIR (default: $TPTP or tptp/examples).\n"
        "Any path may be -; at most one input may use stdin.\n",out);
}
int main(int argc, char **argv) {
  const char *root=getenv("TPTP"), *paths[3]; size_t count=0;
  if (!root) root="tptp/examples";
  for (int i=1;i<argc;++i) {
    if (!strcmp(argv[i],"-h") || !strcmp(argv[i],"--help")) { usage(stdout); return 0; }
    if (!strcmp(argv[i],"--include")) {
      if (++i==argc) { usage(stderr); return EXIT_FAILURE; } root=argv[i];
    } else {
      if (count==3 || (argv[i][0]=='-' && argv[i][1])) { usage(stderr); return EXIT_FAILURE; }
      paths[count++]=argv[i];
    }
  }
  if (count!=3) { usage(stderr); return EXIT_FAILURE; }
  require(strcmp(paths[0],"-") || strcmp(paths[1],"-"),"the two inputs cannot both use stdin");
  FILE *in=!strcmp(paths[0],"-") ? stdin : cli_fopen(paths[0],"rb");
  if (!in) return EXIT_FAILURE;
  TheoremMetadata metadata={0};
  require(load_theorem_snapshot(in,&metadata),"invalid or unreadable axiom/theory dump");
  require(fgetc(in)==EOF && !ferror(in),"trailing or unreadable axiom data");
  if (in!=stdin) require(!fclose(in),"close axiom dump");
  in=!strcmp(paths[1],"-") ? stdin : cli_fopen(paths[1],"rb");
  if (!in) return EXIT_FAILURE;
  TpProblem problem=tptp_read(in,paths[1],root);
  if (in!=stdin) require(!fclose(in),"close problem input");
  tptp_encode(&problem,&metadata);
  FILE *out=!strcmp(paths[2],"-") ? stdout : cli_fopen(paths[2],"wb");
  if (!out) return EXIT_FAILURE;
  require(dump_theorem_snapshot_metadata(out,&metadata) && !fflush(out),"write challenge dump");
  if (out!=stdout) require(!fclose(out),"close challenge output");
  tptp_free(&problem); free_theorem_metadata(&metadata); return 0;
}
