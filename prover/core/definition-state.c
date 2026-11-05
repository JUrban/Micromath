#include "prover/core/definition-state.h"
#include "prover/core/theory.h"
#include "definitions.h"

static Symbol term(void *data, Symbol f, Symbol x, Symbol y, bool fresh) {
  (void)data;
  if (!fresh) return get_thm(theory_define(f,x,y))->out;
  Theorem t=theory_reserve(1);
  Symbol s=new_node_def(f,x,y,t); theory_require(s!=0,"fresh library definition");
  theory_import_node(s,NULL,t); return s;
}
static Theorem definition(void *data, Symbol s) {
  (void)data;
  if (s>=theory_symbol_count()) return NO_DEFINITION;
  Theorem t=theory_node(s).definition; return t ? t : NO_DEFINITION;
}
static void hold(void *data, Symbol s) {
  (void)data; theory_retain(theory_node(s).definition);
}
static void drop(void *data, Symbol s) {
  (void)data; theory_release(theory_node(s).definition);
}
DefinitionState *prover_definitions_begin(TheoremMetadata *metadata) {
  const DefinitionBackend backend={term,definition,hold,drop,NULL};
  return definitions_begin(metadata,&backend);
}
