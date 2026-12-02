#include <stdlib.h>
#include <string.h>
#include "four-color.h"
#include "definitions/arithmetic-notation.h"
#include "definitions/challenge-cli.h"

static void present(TheoremMetadata *metadata) {
  definition_typed_arithmetic_notation(metadata);
  Symbol apply, distance;
  if(theorem_metadata_symbol_id(metadata,"definition.graphApply.v1",&apply)) {
    theorem_metadata_unindex(metadata);
    size_t keep=0;
    for(size_t i=0;i<metadata->infix_count;++i) {
      PrintInfix entry=metadata->infix[i];
      if(entry.symbol==apply) free((void *)entry.text);
      else metadata->infix[keep++]=entry;
    }
    metadata->infix_count=keep;
    definitions_require(theorem_metadata_add_infix(metadata,apply," @ "),"graph application notation");
  }

  /* The metric's identifier is unchanged so existing theory dumps can be
   * used as inputs. Update its old display name when present. */
  if(theorem_metadata_symbol_id(metadata,"definition.topology.cpxDistance.v1",&distance) &&
      !theorem_metadata_name_exists(metadata,"cpxMaxDist")) {
    for(size_t i=0;i<metadata->name_count;++i) {
      PrintName *entry=metadata->names+i;
      if(entry->symbol!=distance || strcmp(entry->name,"cpxDistance")) continue;
      char *name=malloc(sizeof("cpxMaxDist"));
      definitions_require(name!=NULL,"max distance display name");
      memcpy(name,"cpxMaxDist",sizeof("cpxMaxDist"));
      theorem_metadata_unindex(metadata);
      free((void *)entry->name);
      entry->name=name;
      break;
    }
  }
}

int main(int argc,char **argv) {
  if (argc==3 && !strcmp(argv[1],"--audit-topological")) {
    FILE *input = !strcmp(argv[2],"-") ? stdin : fopen(argv[2],"rb");
    bool ok = four_color_audit_one_universe_challenge(input, four_color_challenge("four-color"));
    if (input && input!=stdin && fclose(input)) ok=false;
    if (!ok) {
      fputs("Expected the definitions-only public four-color challenge from ordinary one-universe axioms\n",stderr);
      return 1;
    }
    puts("Ordinary one-universe axioms and public four-color challenge inventory verified");
    return 0;
  }
  return definition_challenge_main_presented(argc,argv,"four-color",four_color_challenges,present);
}
