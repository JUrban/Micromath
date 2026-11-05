#include <stdlib.h>
#include <string.h>
#include "cli-file.h"
#include "challenge-cli.h"

static void usage(FILE *out,const char *program,const char *topic) {
  fprintf(out,"Usage: %s NAME THEORY.umd CHALLENGE.umd\n"
        "       %s --list\n"
        "Append a selected %s statement using only definitions.\n"
        "The finitary axiom fragment suffices; either path may be -.\n",program,program,topic);
}
int definition_challenge_main(int argc,char **argv,const char *topic,
  const DefinitionChallenge *(*catalog)(size_t *)) {
  if (argc==2 && (!strcmp(argv[1],"--help") || !strcmp(argv[1],"-h"))) { usage(stdout,argv[0],topic); return 0; }
  if (argc==2 && !strcmp(argv[1],"--list")) {
    size_t count; const DefinitionChallenge *list=catalog(&count);
    for (size_t i=0;i<count;++i) printf("%-26s %s\n",list[i].name,list[i].description);
    return 0;
  }
  if (argc!=4) { usage(stderr,argv[0],topic); return EXIT_FAILURE; }
  size_t count; const DefinitionChallenge *list=catalog(&count),*challenge=NULL;
  for (size_t i=0;i<count;++i) if (!strcmp(argv[1],list[i].name)) challenge=list+i;
  if (!challenge) { fprintf(stderr,"Unknown %s challenge '%s'; use --list\n",topic,argv[1]); return EXIT_FAILURE; }
  FILE *in=!strcmp(argv[2],"-") ? stdin : cli_fopen(argv[2],"rb");
  if (!in) return EXIT_FAILURE;
  TheoremMetadata metadata={0};
  definitions_require(load_theorem_snapshot(in,&metadata),"load theory snapshot");
  definitions_require(fgetc(in)==EOF && !ferror(in),"end of theory snapshot");
  if (in!=stdin) definitions_require(!fclose(in),"close input");
  DefinitionState *s=definitions_begin(&metadata,NULL);
  Symbol symbol=definition_require(s,&challenge->recipe);
  /* A theory can contain other challenges. Select the requested role while
   * preserving all definitions and stable identifiers already in the dump. */
  metadata.roles.challenge=0;
  definition_challenge(s,symbol);
  FILE *out=!strcmp(argv[3],"-") ? stdout : cli_fopen(argv[3],"wb");
  if (!out) return EXIT_FAILURE;
  definitions_require(dump_theorem_snapshot_metadata(out,&metadata) && !fflush(out),"write challenge snapshot");
  if (out!=stdout) definitions_require(!fclose(out),"close output");
  definitions_end(s); free_theorem_metadata(&metadata); return 0;
}
