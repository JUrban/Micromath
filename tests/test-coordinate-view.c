#include "prover/topology/internal.h"
#include "prover/topology/coordinate-view.h"
#include "prover/core/state.h"
#include "prover/core/definition-state.h"
#include "prover/core/record.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include <stdio.h>

static unsigned checks;
static void claim(Theorem t,Symbol guard,Symbol expected) {
  ThmBody h=*get_thm(t);
  theory_require(h.out==boolean.True && h.f==boolean.Impl && h.x==guard,"view guard");
  Theorem same=fol_equal(h.y,expected);
  theory_require(get_thm(same)->out==h.y && get_thm(same)->f==expected,"view field meaning");
  ++checks;
}
#define REUSED(expression, previous) do { \
  uint64_t calls=record_proof_input_steps();ScratchMark scratch=theory_scratch_mark(); \
  theory_require((expression)==(previous) && record_proof_input_steps()==calls && \
    theory_scratch_mark()==scratch,"view cached field performs no kernel or scratch work"); \
  ++checks; \
} while(0)
int main(int argc,char **argv) {
  theory_require(argc==2 || argc==3,"coordinate-view fixture arguments");
  TheoremMetadata metadata={0};FILE *input=fopen(argv[1],"rb");
  theory_require(input && prover_state_load(input,&metadata,AXIOMS_FINITARY) && !fclose(input),"load coordinate-view axioms");
  topology_state=prover_definitions_begin(&metadata);
  lemma_store_begin(&metadata,true);proof_cache_begin(4096);proof_recipes_begin_standard(256,true);
  FILE *trace=tmpfile();theory_require(trace && record_proof_begin_raw(trace),"record view test");
  axioms_prove_metadata();
  require_real_theorem(topology_state,real_challenge("real-normalize-valid"));
  ScratchMark mark=theory_scratch_mark();
  Symbol next=require_next_coordinate(topology_state),span=X,H=Y,lo=boolean.P0,hi=boolean.P1;
  Symbol proposition=term(next,span,H);
  Theorem fact=logic_assume(proposition);
  NextCoordinateView v=topology_next_coordinate_view(span,H,fact);
  if(argc==3){
    theory_require(!strcmp(argv[2],"wrong-operand"),"negative test option");
    v.coordinates=boolean.False;
    topology_next_member(&v,COORDINATE_LOWER);
    return 0;
  }
  for(unsigned i=0;i<2;++i){
    CoordinateEndpoint side=i?COORDINATE_UPPER:COORDINATE_LOWER;Symbol value=i?hi:lo;
    Theorem real=topology_next_real(&v,side),member=topology_next_member(&v,side);
    claim(real,proposition,unary(require_real(topology_state),value));
    claim(member,proposition,set_in(value,H));
    REUSED(topology_next_real(&v,side),real);REUSED(topology_next_member(&v,side),member);
  }
  Theorem strict=topology_next_strict(&v),absent=topology_next_no_intermediate(&v);
  Symbol lt=require_real_less(topology_state);
  claim(strict,proposition,term(lt,lo,hi));
  Symbol body=unary(boolean.Not,term(boolean.And,term(lt,ctx_lift(lo),context.Bvar0),term(lt,context.Bvar0,ctx_lift(hi))));
  claim(absent,proposition,quant_all_implies(set_in(context.Bvar0,ctx_lift(H)),body));
  REUSED(topology_next_strict(&v),strict);REUSED(topology_next_no_intermediate(&v),absent);

  Symbol q=X,cw=require_coordinate_walk(topology_state),guard=term(cw,q,H);
  CoordinateWalkView walk=topology_coordinate_walk_view(q,H,logic_assume(guard));
  Theorem natural=topology_coordinate_walk_natural(&walk);
  claim(natural,guard,unary(require_natural(topology_state),walk.length));
  REUSED(topology_coordinate_walk_natural(&walk),natural);
  Theorem first=topology_coordinate_walk_start_value(&walk),last=topology_coordinate_walk_end_value(&walk);
  Symbol apply=require_graph_apply(topology_state);
  claim(first,guard,eq_value(term(apply,walk.graph,boolean.False),unary(require_walk_start(topology_state),q)));
  claim(last,guard,eq_value(term(apply,walk.graph,walk.length),unary(require_walk_end(topology_state),q)));
  REUSED(topology_coordinate_walk_start_value(&walk),first);REUSED(topology_coordinate_walk_end_value(&walk),last);
  Theorem all=topology_coordinate_walk_adjacencies(&walk);
  REUSED(topology_coordinate_walk_adjacencies(&walk),all);
  Symbol member=set_in(Y,walk.length),under=term(boolean.And,guard,member);
  Theorem at=topology_coordinate_walk_adjacent(&walk,Y,logic_and_right(logic_assume(under)));
  Symbol endpoints=term(boolean.Pair,term(apply,walk.graph,Y),term(apply,walk.graph,unary(require_natural_successor(topology_state),Y)));
  claim(at,under,term(next,endpoints,H));
  theory_scratch_reset(mark);theory_require(record_proof_end() && !fclose(trace),"finish view test recording");
  proof_recipes_end();proof_cache_end();lemma_store_end();definitions_end(topology_state);
  free_theorem_metadata(&metadata);
  printf("Coordinate views: %u checks, field meanings, zero-work reuse and strengthened guards passed\n",checks);
  return 0;
}
