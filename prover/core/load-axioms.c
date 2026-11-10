#include <stdlib.h>
#include <string.h>
#include "prover/core/load-axioms.h"
#include "axiom-declarations.h"
#include "definitions.h"
#include "prover/core/theory.h"
#include "prover/core/lemma-store.h"
#include "prover/core/library.h"
#include "prover/core/state.h"

static TheoremMetadata *metadata;
static unsigned char *foundation;
static Symbol foundation_last;
static size_t symbol_count;

static void fail(const char *key, const char *reason) {
  fprintf(stderr,"Axiom lookup: %s: %s\n",key ? key : "definition",reason);
  exit(EXIT_FAILURE);
}
static Symbol mark(Symbol s) {
  theory_require(s<symbol_count,"foundation symbol range");
  foundation[s]=1;
  if (s>foundation_last) foundation_last=s;
  return s;
}
static Symbol named(const char *key) {
  Symbol s;
  if (!theorem_metadata_symbol_id(metadata,key,&s) || s<=Y || s>=symbol_count)
    fail(key,"missing symbol identifier; rebuild the axiom dump");
  return mark(s);
}
static Symbol definition(const char *key, Symbol f, Symbol x, Symbol y) {
  Symbol trivial=f==X ? x : f==Y ? y : x==X && y==Y ? f : UINT64_MAX;
  if (key) {
    Symbol s=named(key);
    if (s==trivial) return s;
    Theorem t=theory_node(s).definition;
    if (t) {
      ThmBody h=*get_thm(t);
      if (h.f==f && h.x==x && h.y==y) return s;
    }
    fail(key,"definition does not match its expected body");
  }
  if (trivial!=UINT64_MAX) return mark(trivial);
  Theorem t=theory_lookup_definition(f,x,y);
  if (!t) fail(NULL,"required axiom subterm is missing");
  return mark(get_thm(t)->out);
}
static Theorem assumption(const char *key, Symbol out, Symbol f, Symbol x, Symbol y) {
  Theorem t;
  if (!theorem_metadata_theorem_id(metadata,key,&t) || t>=get_thm_used_space())
    fail(key,"missing theorem identifier; rebuild the axiom dump");
  ThmBody h=*get_thm(t);
  if (h.out!=out || h.f!=f || h.x!=x || h.y!=y)
    fail(key,"theorem does not match its expected statement");
  mark(out); mark(f); mark(x); mark(y);
  return t;
}

static const AxiomLookup lookup={named,definition,assumption};

void prover_load_axioms(TheoremMetadata *m, AxiomFragment fragment) {
  theory_require(!metadata && fragment<=AXIOMS_FINITARY,"initial axiom lookup");
  metadata=m;
  Symbol last=get_last_const(); Theorem count=get_thm_used_space();
  theory_require(last<SIZE_MAX && count>1,"loaded foundation");
  symbol_count=(size_t)last+1;
  foundation=calloc(symbol_count,1);
  Theorem *defs=calloc(symbol_count,sizeof(*defs));
  const char **names=calloc(symbol_count,sizeof(*names));
  theory_require(foundation && defs && names,"foundation indexes");
  for (size_t s=0;s<symbol_count;++s) defs[s]=NO_DEFINITION;
  for (Theorem t=0;t<count;++t) {
    ThmBody h=*get_thm(t);
    if (h.out<=last && definition_candidate(h) && defs[h.out]==NO_DEFINITION) defs[h.out]=t;
  }
  theory_require(theorem_metadata_restore_definitions(m,defs,symbol_count),"saved definition handles");
  for (size_t i=0;i<m->name_count;++i) if (m->names[i].symbol<=last)
    names[m->names[i].symbol]=m->names[i].name;
  theory_import_begin(count);
  /* Locate zero first so both members of a constant pair map consistently,
   * regardless of identifier order. */
  for (size_t i=0;i<m->theorem_id_count;++i)
    if (!m->theorem_ids[i].value) { theory_import_theorem(0); break; }
  /* Metadata stores explicit external handles, including zero. */
  for (size_t i=0;i<m->theorem_id_count;++i)
    m->theorem_ids[i].value=theory_import_theorem(m->theorem_ids[i].value);
  for (Symbol s=2;s<=last;++s)
    theory_import_node(s,names[s],theory_import_theorem(defs[s]));
  free(defs); free(names);
  for (size_t i=0;i<m->theorem_id_count;++i) if (m->theorem_ids[i].value)
    theory_retain(m->theorem_ids[i].value);
  theory_import_reclaim_empty();
  prover_state_restore_metadata(m);
  boolean=(BoolAxioms){0}; context=(ContextAxioms){0}; conditional=(IteAxioms){0};
  equality_axioms=(EqualityAxioms){0}; quantifiers=(QuantifierAxioms){0}; sets=(SetAxioms){0};
  universes=(UniverseAxioms){0};
  mark(X); mark(Y);
  axiom_declarations_lookup(&lookup);
  axioms_declare_fragment(fragment);
  axiom_declarations_lookup(NULL);
  if (context.id_no_y && context.id_no_x==context.id_no_y+1) context.id_constant=context.id_no_y;
  theory_require(boolean.True==m->roles.truth && boolean.False==m->roles.falsity,
                 "Boolean identifiers agree with semantic roles");
  lemma_store_begin(m,false);
  prover_library_attach(m);
}
bool prover_foundation_symbol(Symbol s) { return s<symbol_count && foundation[s]; }
Symbol prover_foundation_last(void) { return foundation_last; }

void prover_load_universes(const char *spec) {
  theory_require(metadata && sets.Iunion && !universes.RawUniv,"universe lookup follows finitary lookup");
  axiom_declarations_lookup(&lookup);
  axioms_declare_universes(spec);
  axiom_declarations_lookup(NULL);
}
