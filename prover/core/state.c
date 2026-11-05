#include <inttypes.h>
#include <string.h>
#include <stdlib.h>
#include "prover/core/state.h"
#include "definitions.h"
#include "prover/core/theory.h"

static const char unary_prefix[]="state.unary.v1/";
static const char constant_prefix[]="state.constant.v1/";

/* Normalization is a proved equality, independent of presentation arity. */
static bool key_symbol(const char *key, const char *prefix, Symbol *symbol) {
  size_t n=strlen(prefix);
  if (strncmp(key,prefix,n)) return false;
  const char *p=key+n; Symbol s=0;
  theory_require(*p>='1' && *p<='9',"state normalization symbol key");
  for (;*p;++p) {
    theory_require(*p>='0' && *p<='9' && s<=(UINT64_MAX-(*p-'0'))/10,"state normalization symbol key");
    s=10*s+(*p-'0');
  }
  theory_require(s>Y && s<theory_symbol_count(),"state normalization symbol range");
  *symbol=s; return true;
}
void prover_state_restore_metadata(const TheoremMetadata *m) {
  for (size_t i=0;i<m->theorem_id_count;++i) {
    TheoremIdentifier id=m->theorem_ids[i]; Symbol s;
    if (key_symbol(id.key,unary_prefix,&s)) theory_unary(s,id.value);
    else if (key_symbol(id.key,constant_prefix,&s)) theory_constant(s,id.value);
  }
}
/* The save pass indexes existing state keys once and preallocates the table,
 * avoiding quadratic repeated string lookup as a theory grows. */
static bool remember(TheoremMetadata *m, const char *prefix, Symbol s, Theorem t, Theorem old) {
  char key[80]; snprintf(key,sizeof(key),"%s%" PRIu64,prefix,s);
  if (old) {
    theory_require(theory_is_reserved(old) && !memcmp(get_thm(old),get_thm(t),sizeof(ThmBody)),
                   "saved normalization law changed");
    return false;
  }
  char *copy=malloc(strlen(key)+1);
  theory_require(copy!=NULL,"state identifier allocation");
  strcpy(copy,key);
  m->theorem_ids[m->theorem_id_count++]=(TheoremIdentifier){copy,theory_retain(t)};
  return true;
}
bool prover_state_load(FILE *in, TheoremMetadata *m, AxiomFragment fragment) {
  if (!in || !load_theorem_snapshot(in,m)) return false;
  if (fgetc(in)!=EOF || ferror(in)) { free_theorem_metadata(m); return false; }
  prover_load_axioms(m,fragment);
  return true;
}
bool prover_state_save(FILE *out, TheoremMetadata *m, ProverStateStats *stats) {
  theory_snapshot_boundary();
  if (!out || !m) return false;
  /* Metadata must never preserve a handle whose slot has already been freed. */
  for (size_t i=0;i<m->theorem_id_count;++i)
    theory_require(m->theorem_ids[i].value==0 || theory_is_reserved(m->theorem_ids[i].value),
                   "named theorem must be retained before saving");
  size_t symbols=theory_symbol_count();
  theory_require(symbols<=SIZE_MAX/3/sizeof(Theorem),"state index capacity");
  Theorem *known=calloc(3*symbols,sizeof(*known));
  theory_require(known!=NULL,"state index allocation");
  const char *prefixes[]={"state.definition.v1/",unary_prefix,constant_prefix};
  for (size_t i=0;i<m->theorem_id_count;++i) {
    TheoremIdentifier id=m->theorem_ids[i];
    for (unsigned k=0;k<3;++k) {
      Symbol s;
      if (!key_symbol(id.key,prefixes[k],&s)) continue;
      theory_require(id.value && !known[k*symbols+s],"unique state identifier");
      known[k*symbols+s]=id.value;
      break;
    }
  }
  size_t additional=0;
  for (Symbol s=2;s<symbols;++s) {
    TheoryNode n=theory_node(s);
    additional+=(n.definition && !known[s]) + (n.unary && !known[symbols+s]) +
                (n.constant && !known[2*symbols+s]);
  }
  theory_require(m->theorem_id_count<=SIZE_MAX/sizeof(TheoremIdentifier) &&
                 additional<=SIZE_MAX/sizeof(TheoremIdentifier)-m->theorem_id_count,"state metadata capacity");
  if (additional) {
    TheoremIdentifier *ids=realloc(m->theorem_ids,(m->theorem_id_count+additional)*sizeof(*ids));
    theory_require(ids!=NULL,"state metadata allocation"); m->theorem_ids=ids;
  }
  for (Symbol s=2;s<theory_symbol_count();++s) {
    TheoryNode node=theory_node(s);
    if (node.definition) {
      ThmBody h=*get_thm(node.definition);
      theory_require(theory_is_reserved(node.definition) && h.out==s && definition_candidate(h),"saved definition statement");
      remember(m,prefixes[0],s,node.definition,known[s]);
    }
    if (node.unary) {
      theory_unary(s,node.unary); /* validate before making it persistent */
      remember(m,unary_prefix,s,node.unary,known[symbols+s]);
    }
    if (node.constant) {
      theory_constant(s,node.constant);
      /* The current constant API uses two consecutive laws. Both survive. */
      if (remember(m,constant_prefix,s,node.constant,known[2*symbols+s])) theory_retain(node.constant+1);
    }
  }
  free(known);
  prover_state_restore_metadata(m);
  uint64_t cleared=theory_clear_unused();
  Theorem used=get_thm_used_space(), last_named=0;
  for (size_t i=0;i<m->theorem_id_count;++i)
    if (m->theorem_ids[i].value>last_named) last_named=m->theorem_ids[i].value;
  if (m->theorem_id_count && last_named>=used) theory_snapshot_anchor(last_named);
  if (stats) *stats=(ProverStateStats){cleared,get_thm_used_space(),theory_reserved_count()};
  return dump_theorem_snapshot_metadata(out,m) && fflush(out)==0;
}
