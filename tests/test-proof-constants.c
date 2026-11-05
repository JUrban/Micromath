#include "prover/core/setup.h"
#include <stdio.h>
#include <string.h>
#include "prover/logic/ctx.h"
#include "prover/core/cache.h"
#include "prover/core/constants.h"
#include "prover/core/record.h"

static unsigned checks;
static void same(Theorem t, ThmBody expected) {
  theory_require(t && !memcmp(get_thm(t),&expected,sizeof(expected)),"constant substitution result");
  ++checks;
}

static void application_shortcuts(Symbol a, Symbol b) {
  Symbol values[][2]={{a,a},{a,b},{X,X},{Y,Y},{X,Y},{a,X}};
  unsigned constant_cost[]={4,6,0,0,1,2};
  for (unsigned i=0;i<6;++i) {
    ScratchMark mark=theory_scratch_mark();
    Symbol x=values[i][0], y=values[i][1];
    for (Symbol f=X;f<=Y;++f) {
      uint64_t start=record_proof_input_steps();
      same(proof_substitute(f,x,y),(ThmBody){f==X ? x : y,f,x,y});
      theory_require(record_proof_input_steps()-start<=1,"projection substitution is one primitive step");
    }
    Symbol constants[]={boolean.True,boolean.False};
    for (unsigned j=0;j<2;++j) {
      Symbol c=constants[j];
      uint64_t start=record_proof_input_steps();
      same(proof_substitute(c,x,y),(ThmBody){c,c,x,y});
      theory_require(record_proof_input_steps()-start==constant_cost[i],
        "constant substitution takes its existing diagonal/projection shortcut");
    }
    theory_scratch_reset(mark);
  }
}

int main(void) {
  theory_require(init(),"initialize kernel");
  axioms_init();
  Symbol f=theory_opaque("f"), g=theory_opaque("g"), a=theory_opaque("a"), b=theory_opaque("b");
  Symbol deep=boolean.False;
  for (unsigned i=0;i<32;++i) deep=term(i%2 ? f : g,deep,context.Id);
  Symbol left=term(f,boolean.True,context.Id), right=term(g,context.Tail,boolean.False);
  Symbol both=term(f,left,right), variable=term(f,a,context.Id);
  /* Raw definitions which the ordinary normalizer changes. The constant
   * optimization must not replace their normal forms by their own names. */
  Symbol raw_unary=get_thm(theory_define(boolean.Not,boolean.True,boolean.False))->out;
  Symbol raw_head=get_thm(theory_define(boolean.True,boolean.False,context.Id))->out;
  Symbol pair=term(boolean.Pair,boolean.True,boolean.False);
  Symbol raw_pair=get_thm(theory_define(boolean.P0,pair,pair))->out;
  Symbol q=term(boolean.And,boolean.Not,boolean.Not);
  Theorem q_unary=theory_keep(proof_substitute(q,X,X));
  Symbol changes=get_thm(theory_define(q,boolean.True,boolean.False))->out;
  Theorem later_constant=theory_reserve(2);
  /* No current scratch allocation is needed beyond this point. */
  theory_scratch_reset(0);
  FILE *snapshot=tmpfile(), *trace=tmpfile();
  theory_require(snapshot && trace && dump_theorems(snapshot),"constant test snapshot");
  theory_require(record_proof_begin_raw(trace),"constant test recording");
  application_shortcuts(a,b);
  Symbol terms[]={deep,left,right,both,variable,raw_unary,raw_head,raw_pair,changes};
  Symbol args[][2]={{X,X},{Y,Y},{X,Y},{a,b},{a,a},{a,X},{Y,b}};
  ThmBody expected[9][7];
  for (unsigned i=0;i<9;++i) for (unsigned j=0;j<7;++j) {
    ScratchMark mark=theory_scratch_mark();
    expected[i][j]=*get_thm(proof_substitute(terms[i],args[j][0],args[j][1]));
    theory_scratch_reset(mark);
  }
  size_t reserved=theory_reserved_count();
  uint64_t epoch=theory_metadata_epoch();
  proof_cache_begin(8);
  application_shortcuts(a,b);
  ScratchMark outer=theory_scratch_mark();
  proof_constants_begin(1); /* force collisions between parent and children */
  ScratchMark caller=theory_scratch_mark();
  /* A change before the classifier has allocated its index is also valid. */
  theory_unary(boolean.Not,theory_node(boolean.Not).unary);
  for (unsigned i=0;i<9;++i) for (unsigned j=0;j<7;++j) {
    ScratchMark mark=theory_scratch_mark();
    same(proof_substitute(terms[i],args[j][0],args[j][1]),expected[i][j]);
    theory_scratch_reset(mark);
  }
  uint64_t steps=record_proof_input_steps();
  size_t symbols=theory_symbol_count();
  theory_require(!proof_constant_substitute(a,a,b) && !proof_constant_substitute(X,a,b) &&
    !proof_constant_substitute(variable,a,b) && !proof_constant_substitute(raw_unary,a,b) &&
    !proof_constant_substitute(raw_head,a,b) && !proof_constant_substitute(raw_pair,a,b),
    "unknown objects and noncanonical definitions are not accelerated");
  theory_require(record_proof_input_steps()==steps && theory_symbol_count()==symbols,
                 "negative recognition generates no kernel calls or symbols");

  Theorem retained=proof_substitute(deep,a,b);
  same(retained,expected[0][3]);
  uint64_t builds=proof_constants_stats().builds;
  steps=record_proof_input_steps();
  same(proof_substitute(deep,b,a),(ThmBody){deep,deep,b,a});
  theory_require(proof_constants_stats().builds==builds && record_proof_input_steps()-steps<=6,
                 "a new substitution reuses the same constant laws");
  same(proof_substitute(both,a,b),expected[3][3]);
  same(retained,expected[0][3]); /* cache eviction cannot overwrite the result */
  theory_scratch_reset(caller);
  same(proof_substitute(both,a,b),expected[3][3]);
  theory_require(theory_reserved_count()==reserved && theory_metadata_epoch()==epoch+1,
                 "inference changes neither reservations nor normalization metadata");

  /* A previously eligible term becomes noncanonical when its head is
   * registered unary. Stale positive recognition must not be reused. */
  same(proof_substitute(changes,a,b),expected[8][3]);
  theory_unary(q,q_unary);
  theory_require(!proof_constant_substitute(changes,a,b),"invalidate positive recognition");
  Symbol normalized=term(q,boolean.True,boolean.True);
  same(proof_substitute(changes,a,b),(ThmBody){normalized,changes,a,b});

  /* Conversely, an explicitly registered constant supersedes a previously
   * rejected normal form. Derive its laws, without any axiom admission. */
  Theorem definition=theory_node(raw_unary).definition;
  for (unsigned i=0;i<2;++i)
    theory_require(rule_substitute2(definition,theory_node(boolean.True).constant+i,
      theory_node(boolean.False).constant+i,definition,later_constant+i),"derive explicit constant laws");
  theory_constant(raw_unary,later_constant);
  same(proof_constant_substitute(raw_unary,a,b),(ThmBody){raw_unary,raw_unary,a,b});
  proof_constants_end();
  theory_require(theory_scratch_mark()==outer,"constant scope releases scratch");
  theory_require(!proof_constant_substitute(both,a,b),"constant optimization disabled after scope");
  proof_constants_begin(2);
  same(proof_constant_substitute(both,a,b),expected[3][3]);
  theory_require(proof_constants_stats().builds>0,"new scope rebuilds its laws");
  proof_constants_end(); proof_cache_end();
  theory_require(theory_scratch_mark()==0,"all scratch released");
  ThmBody final=*get_thm(proof_refl(a));
  theory_require(record_proof_end(),"constant test trace completion");
  rewind(snapshot); rewind(trace);
  ThmBody replayed;
  theory_require(load_theorems(snapshot) && proof_stream_replay(trace,&replayed) &&
                 !memcmp(&final,&replayed,sizeof(final)),"constant proofs independently replay");
  fclose(snapshot); fclose(trace);
  printf("Passed %u compound-constant, normal-form, lifetime, invalidation and replay checks.\n",checks);
  return 0;
}
