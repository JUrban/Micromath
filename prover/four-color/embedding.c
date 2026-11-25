#include "internal.h"
#include "definitions/four-color/embedding.h"
#include <string.h>

/* Extract an exact folded consumer predicate. The last field is the tail,
 * so it needs no final conjunction elimination. No graph facts are assumed. */
static Theorem field(Symbol predicate,unsigned index,unsigned count) {
  Theorem p=fol_rewrite(logic_assume(predicate),opened(predicate,X,Y));
  for(unsigned i=0;i<index;++i)p=logic_and_right(p);
  return index+1==count?p:logic_and_left(p);
}

Theorem four_color_embedding_theorem(DefinitionState*s,const char*name) {
  if(!strncmp(name,"embedding-patch-",16)) {
    unsigned index=!strcmp(name,"embedding-patch-geometry")?0:
      !strcmp(name,"embedding-patch-arities")?1:2;
    return field(require_map_embeddable(s),index,3);
  }
  if(!strncmp(name,"embedding-pre-",14)) {
    const char *names[]={"typed","faces","arities","cover","connected"};
    for(unsigned i=0;i<5;++i)if(!strcmp(name+14,names[i]))
      return field(require_map_preembedding(s),i,5);
  }
  theory_require(!strcmp(name,"embedding-occurs-patch")||
    !strcmp(name,"embedding-occurs-pre"),"unknown embedding proof");
  return field(require_map_configuration_occurs(s),
    !strcmp(name,"embedding-occurs-patch")?0:1,2);
}
