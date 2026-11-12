#include <stdlib.h>
#include <string.h>
#include "cli-file.h"
#include "challenge-cli.h"

static void usage(FILE *out,const char *program,const char *topic) {
  fprintf(out,"Usage: %s NAME|--all THEORY.umd CHALLENGE.umd\n"
        "       %s --list\n"
        "Append a selected %s statement using only definitions.\n"
        "--all exports named statements without selecting a checker challenge.\n"
        "Use a theory containing the axioms required by NAME; either path may be -.\n",program,program,topic);
}
int definition_challenge_main_presented(int argc,char **argv,const char *topic,
  const DefinitionChallenge *(*catalog)(size_t *), void (*present)(TheoremMetadata *)) {
  if (argc==2 && (!strcmp(argv[1],"--help") || !strcmp(argv[1],"-h"))) { usage(stdout,argv[0],topic); return 0; }
  if (argc==2 && !strcmp(argv[1],"--list")) {
    size_t count; const DefinitionChallenge *list=catalog(&count);
    for (size_t i=0;i<count;++i) printf("%-26s %s\n",list[i].name,list[i].description);
    return 0;
  }
  if (argc!=4) { usage(stderr,argv[0],topic); return EXIT_FAILURE; }
  size_t count; const DefinitionChallenge *list=catalog(&count),*challenge=NULL;
  for (size_t i=0;i<count;++i) if (!strcmp(argv[1],list[i].name)) challenge=list+i;
  bool all=!strcmp(argv[1],"--all");
  if (!challenge && !all) { fprintf(stderr,"Unknown %s challenge '%s'; use --list\n",topic,argv[1]); return EXIT_FAILURE; }
  FILE *in=!strcmp(argv[2],"-") ? stdin : cli_fopen(argv[2],"rb");
  if (!in) return EXIT_FAILURE;
  TheoremMetadata metadata={0};
  definitions_require(load_theorem_snapshot(in,&metadata),"load theory snapshot");
  definitions_require(fgetc(in)==EOF && !ferror(in),"end of theory snapshot");
  if (in!=stdin) definitions_require(!fclose(in),"close input");
  DefinitionState *s=definitions_begin(&metadata,NULL);
  metadata.roles.challenge=0;
  if (all) {
    for(size_t i=0;i<count;++i) {
      Symbol symbol=definition_require(s,&list[i].recipe);
      if (!theorem_metadata_name(&metadata,symbol)) {
        size_t size=strlen(list[i].name)+11;
        char *name=malloc(size);
        definitions_require(name!=NULL,"challenge name allocation");
        snprintf(name,size,"challenge_%s",list[i].name);
        for(char *p=name;*p;++p) if(*p=='-') *p='_';
        definitions_require(theorem_metadata_add_name(&metadata,symbol,name),"catalog challenge name");
        free(name);
      }
    }
  } else {
    Symbol symbol=definition_require(s,&challenge->recipe);
    definition_challenge(s,symbol);
  }
  if(present) present(&metadata);
  FILE *out=!strcmp(argv[3],"-") ? stdout : cli_fopen(argv[3],"wb");
  if (!out) return EXIT_FAILURE;
  definitions_require(dump_theorem_snapshot_metadata(out,&metadata) && !fflush(out),"write challenge snapshot");
  if (out!=stdout) definitions_require(!fclose(out),"close output");
  definitions_end(s); free_theorem_metadata(&metadata); return 0;
}

int definition_challenge_main(int argc,char **argv,const char *topic,
  const DefinitionChallenge *(*catalog)(size_t *)) {
  return definition_challenge_main_presented(argc,argv,topic,catalog,NULL);
}
