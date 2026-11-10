#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include "prover/core/state.h"
#include "prover/core/setup.h"
#include "prover/core/lemma-store.h"
#include "prover/core/definition-state.h"
#include "prover/logic/bool.h"
#include "prover/core/record.h"

static bool building;
static Symbol unary_body(DefinitionState *s) {
  return definition_fresh(s,definition_symbol(s,"bool.And"),X,X);
}
static Symbol constant_body(DefinitionState *s) {
  Symbol pair=definition_symbol(s,"bool.Pair"), t=definition_symbol(s,"bool.True"), f=definition_symbol(s,"bool.False");
  return definition_term(s,pair,t,f);
}
static Symbol get_unary(DefinitionState *s) {
  static const DefinitionRecipe r={"test.state.unary","testUnary",1,0,unary_body,NULL};
  return definition_require(s,&r);
}
static Symbol get_constant(DefinitionState *s) {
  static const DefinitionRecipe r={"test.state.constant","testConstant",0,0,constant_body,NULL};
  return definition_require(s,&r);
}
static Theorem derive(void *data) {
  (void)data; theory_require(building,"saved lemma must bypass its constructor");
  return bool_or_commutative(X,Y);
}
int main(int argc, char **argv) {
  if (argc!=5) return 1;
  if (!strcmp(argv[1],"replay")) {
    TheoremMetadata metadata={0}; ThmBody h;
    FILE *in=fopen(argv[2],"rb"), *proof=fopen(argv[3],"rb");
    if (!in || !proof || !load_theorem_snapshot(in,&metadata) || !proof_stream_replay(proof,&h)) return 1;
    printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",h.out,h.f,h.x,h.y);
    fclose(in); fclose(proof); free_theorem_metadata(&metadata); return 0;
  }
  building=!strcmp(argv[1],"save");
  TheoremMetadata m={0}; FILE *in=fopen(argv[2],"rb");
  FILE *import_trace=tmpfile();
  theory_require(import_trace && record_proof_begin_raw(import_trace),"measure state loading");
  theory_require(in && prover_state_load(in,&m,AXIOMS_BOOL) && !fclose(in),"load state fixture");
  uint64_t import_steps=record_proof_input_steps();
  theory_require(import_steps==0 || import_steps==4 || import_steps==8,
                 "state loading only copies theorem zero when necessary");
  theory_require(record_proof_end() && !fclose(import_trace),"end import measurement");
  Theorem loaded_slots=get_thm_used_space();
  lemma_store_begin(&m,true);
  DefinitionState *defs=prover_definitions_begin(&m);
  FILE *proof=fopen(argv[4],"wb");
  theory_require(proof && record_proof_begin_raw(proof),"record continued development");
  uint64_t startup_steps=record_proof_input_steps();
  ScratchMark frame=theory_scratch_mark();
  axioms_prove_bool_metadata();
  Theorem early=building ? theory_reserve(1) : 0;
  Symbol u=get_unary(defs), c=get_constant(defs);
  ThmBody original=*get_thm(theory_node(u).definition);
  theory_require(original.out==u && original.f==boolean.And && original.x==X && original.y==X,
                 "restore the chosen definition, not an earlier derived equation");
  if (building) {
    Theorem d=theory_node(u).definition, p=theory_scratch_reserve(1), law=theory_reserve(1);
    /* p = X(X,X), needed rather than the usual reflexivity's (X,Y). */
    theory_require(rule_proj1(X,X,p),"unary projection");
    theory_require(rule_substitute2(d,p,p,d,law),"custom unary law");
    theory_unary(u,law);
    axioms_derive_constant(c,boolean.true_constant,boolean.false_constant);
    theory_require(early<d,"alternate equation precedes original definition");
    Theorem identity=bool_and_idempotent(X);
    Theorem alternate=proof_trans(proof_equation(d),identity);
    axioms_copy_theorem(alternate,early);
    ThmBody h=*get_thm(early);
    theory_require(h.out==u && h.f==X && h.x==X && h.y==Y,"alternate qualifying equation");
  } else {
    theory_require(theory_node(u).unary && theory_node(c).constant,"custom normalization restored");
    theory_require(record_proof_input_steps()==startup_steps,"loaded setup and definitions do no proof work");
  }
  Symbol reverse=term(boolean.Or,Y,X);
  ThmBody expected={boolean.Or,reverse,X,Y};
  Theorem fact=lemma_require("test.state.or_commutative",expected,derive,NULL);
  if (!building) theory_require(record_proof_input_steps()==startup_steps,"saved named theorem does no proof work");
  Theorem instance=proof_app(u,boolean.And,boolean.Not);
  theory_require(get_thm(instance)->out==unary(u,boolean.And),"restored unary normalization used");
  instance=proof_app(c,boolean.And,boolean.Not);
  theory_require(get_thm(instance)->out==c,"restored constant normalization used");
  theory_require(!memcmp(get_thm(fact),&expected,sizeof(expected)),"named fact survives continuation");

  if (!strcmp(argv[1],"recording")) {
    FILE *out=tmpfile(); prover_state_save(out,&m,NULL);
    theory_require(false,"save during recording must fail");
  }
  /* Last proof fact is a nontrivial instance, replayed independently below. */
  Theorem last=proof_instantiate(fact,boolean.Not,boolean.And);
  ThmBody last_body=*get_thm(last);
  theory_require(record_proof_end() && !fclose(proof),"finish continued proof");
  theory_scratch_reset(frame);
  if (!strcmp(argv[1],"scratch")) {
    theory_scratch_reserve(1);
    FILE *out=tmpfile(); prover_state_save(out,&m,NULL);
    theory_require(false,"save with scratch must fail");
  }

  if (building) {
    /* Keep a fact after a temporary block, leaving an interior free range. */
    ScratchMark mark=theory_scratch_mark();
    Theorem hole=theory_scratch_reserve(64), held=theory_reserve(1);
    for (unsigned i=0;i<64;++i) theory_require(rule_refl(Y,hole+i),"interior scratch");
    theory_require(rule_refl(boolean.True,held),"retained unnamed fact");
    theory_scratch_reset(mark);
    theory_require(theorem_metadata_add_property(&m,"test.hole",hole),"remember interior hole");
    /* Put a named dummy at the end of a reserved block; a temporary fact
     * beyond it permits naming it before the kernel trims the tail. */
    Theorem block=theory_reserve(1024), dummy=block+1023;
    mark=theory_scratch_mark();
    Theorem tail=theory_scratch_reserve(4096);
    for (unsigned i=0;i<4096;++i) theory_require(rule_refl(Y,tail+i),"trailing scratch");
    theory_require(theorem_metadata_add_theorem_id(&m,"test.state.dummy",dummy),"named dummy fact");
    theory_scratch_reset(mark);
  } else {
    Theorem dummy; uint64_t hole;
    theory_require(theorem_metadata_theorem_id(&m,"test.state.dummy",&dummy) && theory_is_reserved(dummy),"named dummy remains reserved");
    theory_require(theorem_metadata_property(&m,"test.hole",&hole),"saved hole metadata");
    /* Occupy many holes, then release them: neither importing nor reusing a
     * low slot may make a new fact permanently reserved. */
    Theorem borrowed[64]; size_t prior=theory_reserved_count(); bool reused=false;
    for (unsigned i=0;i<64;++i) {
      ScratchMark mark=theory_scratch_mark();
      Theorem t=theory_scratch_reserve(1);
      theory_require(rule_refl(Y,t),"reused slot fact");
      borrowed[i]=theory_retain(t); reused|=t<loaded_slots;
      theory_scratch_reset(mark);
    }
    theory_require(reused,"reuse a saved interior hole");
    for (unsigned i=0;i<64;++i) theory_release(borrowed[i]);
    theory_require(theory_reserved_count()==prior,"reused imported holes are releasable");
  }
  FILE *out=fopen(argv[3],"wb"); ProverStateStats stats;
  theory_require(out && prover_state_save(out,&m,&stats) && !fclose(out),"save theory fixture");
  for (Theorem t=1;t<stats.slots;++t) if (!theory_is_reserved(t)) {
    ThmBody h=*get_thm(t); theory_require(!(h.out|h.f|h.x|h.y),"unused state slots are cleared");
  }
  printf("%s: cleared %" PRIu64 ", retained %zu, slots %" PRIu64 ", last %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
         argv[1],stats.cleared,stats.retained,stats.slots,last_body.out,last_body.f,last_body.x,last_body.y);
  definitions_end(defs); lemma_store_end(); free_theorem_metadata(&m);
  return 0;
}
