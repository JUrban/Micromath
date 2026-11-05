#include <inttypes.h>
#include <string.h>
#include "prover/core/library.h"
#include "prover/core/definition-state.h"
#include "definitions/auxiliary.h"
#include "axiom-declarations.h"
#include "axioms.h"
#include "prover/core/lemma-store.h"
#include "prover/core/theory.h"

static DefinitionState *state;
static TheoremMetadata local, *metadata;
static Symbol known[LIB_COUNT];
static bool requested[LIB_COUNT];
static size_t indexed;
static const char *keys[]={"bool.Xor","bool.Iff","context.Keep","set.Select","set.Intersect2"};
static Symbol (*const constructors[])(DefinitionState *)={require_xor,require_iff,require_ctx_keep,require_select,require_intersection};
/* Other definition states may append to the same metadata. Observe those
 * additions without constructing anything or repeatedly scanning old keys. */
static void sync_names(void) {
  while (metadata && indexed<metadata->symbol_id_count) {
    TheoremIdentifier id=metadata->symbol_ids[indexed++];
    for (unsigned i=0;i<LIB_COUNT;++i) if (!strcmp(id.key,keys[i])) known[i]=id.value;
  }
}
void prover_library_attach(TheoremMetadata *m) {
  theory_require(!metadata && !state,"one definition library per prover state");
  metadata=m;
  sync_names();
}
bool prover_library_syntax(Symbol symbol,SymbolSyntax *syntax) {
  return metadata && theorem_metadata_syntax(metadata,symbol,syntax);
}
static Symbol require(LibrarySymbol which) {
  if (!state) {
    if (!metadata) {
      size_t count; const AxiomIdentifier *ids=axiom_identifiers(&count);
      for (size_t i=0;i<count;++i) if (!ids[i].theorem)
        theory_require(theorem_metadata_add_symbol_id(&local,ids[i].key,ids[i].value),"foundation identifiers");
      prover_library_attach(&local);
    }
    state=prover_definitions_begin(metadata);
  }
  if (!requested[which]) {
    known[which]=constructors[which](state);
    requested[which]=true;
    sync_names();
  }
  return known[which];
}
Symbol prover_xor(void) { return require(LIB_XOR); }
Symbol prover_iff(void) { return require(LIB_IFF); }
Symbol prover_select(void) { return require(LIB_SELECT); }
Symbol prover_intersection(void) { return require(LIB_INTERSECTION); }
Symbol prover_ctx_keep(void) {
  Symbol s=require(LIB_KEEP);
  if (!theory_node(s).unary) {
    char key[96]; snprintf(key,sizeof(key),"lemma.unary.v1/%" PRIu64,s);
    ThmBody expected={s,s,X,X};
    Theorem law=lemma_store_lookup(key,&expected);
    if (!law) {
      Theorem first=theory_node(context.Bvar0).constant, second=theory_node(context.Lift).unary;
      theory_require(first && second,"context metadata precedes ctxKeep use");
      Theorem def=theory_node(s).definition;
      law=theory_reserve(1);
      theory_require(rule_substitute2(def,first,second,def,law),"ctxKeep unary law");
      lemma_store_publish(key,law);
    }
    theory_unary(s,law);
  }
  return s;
}
bool prover_library_matches(Symbol s, LibrarySymbol which) {
  sync_names(); return s>Y && s==known[which];
}
bool prover_library_constructor(Symbol s) {
  sync_names();
  if (s<=Y) return false;
  for (unsigned i=0;i<LIB_COUNT;++i) if (s==known[i]) return true;
  return false;
}
