#include "internal.h"
#include "scalar-count.h"
#include "local-bound.h"
#include "structure.h"
#include "semantic-bound.h"
static Symbol pattern_count(DefinitionState*s){
 Operations o=operations(s);Symbol len=require_list_length(s);
 Symbol count=four_color_local_bound_require(s,LB_FIT_COUNT);
 return E(A(count,U(len,R(X)),PAIR(R(X),R(Y))));
}
GET(require_local_pattern_count,"localPatternCount",2,pattern_count)
/* All counts are natural; a pattern can contribute at most one per occurrence.
 * Preserve multiplicities, including equal boxes in different table entries. */
static Symbol pattern_miss_count(DefinitionState*s){
 Symbol len=require_list_length(s),count=require_local_pattern_count(s);
 Symbol sub=four_color_structure_require(s,SC_SUB);
 return E(A(sub,U(len,R(X)),A(count,R(X),R(Y))));
}
GET(require_local_pattern_miss_count,"localPatternMissCount",2,pattern_miss_count)
/* Pointwise comparison, so a certified subtable can be reused at every
 * state and observation. This compares counts, not sets: repeats matter. */
static Symbol pattern_count_below(DefinitionState*s){
 Operations o=operations(s);Symbol count=require_local_pattern_count(s);
 Symbol up=require_pattern_count_upper(s);
 return E(AI(ONE,A(up,A(count,L(R(X)),B),A(count,L(R(Y)),B))));
}
GET(require_local_pattern_count_below,"localPatternCountBelow",2,pattern_count_below)
/* X=(targets,sources). This is one nonnegative sum across all branches. */
static Symbol mixed_pattern_count(DefinitionState*s){
 Operations o=operations(s);Symbol add=four_color_structure_require(s,SC_ADD);
 Symbol count=require_local_pattern_count(s),miss=require_local_pattern_miss_count(s);
 return E(A(add,A(count,P0(R(X)),R(Y)),A(miss,P1(R(X)),R(Y))));
}
GET(require_local_mixed_pattern_count,"localMixedPatternCount",2,mixed_pattern_count)
static Symbol mixed_count_upper(DefinitionState*s){
 Operations o=operations(s);Symbol allows=require_local_state_allows(s);
 Symbol count=require_local_mixed_pattern_count(s),up=require_pattern_count_upper(s);
 return E(AI(A(allows,L(R(X)),B),A(up,A(count,L(P0(R(Y))),B),L(P1(R(Y))))));
}
GET(require_local_mixed_count_upper,"localMixedCountUpper",2,mixed_count_upper)
static Symbol mixed_pattern_witness(DefinitionState*s){
 Operations o=operations(s);Symbol allows=require_local_state_allows(s);
 Symbol count=require_local_mixed_pattern_count(s),up=require_pattern_count_upper(s);
 return E(CHOOSE(AND(A(allows,L(R(X)),B),NOT(A(up,A(count,L(P0(R(Y))),B),L(P1(R(Y))))))));
}
GET(require_local_mixed_pattern_witness,"localMixedPatternWitness",2,mixed_pattern_witness)
/* If the unconditional bound holds at this counterexample witness, it holds
 * everywhere. Keep the binder in the mathematical interface, not in every
 * generated sum. This does not assume a finite observation universe. */
static Symbol pattern_witness(DefinitionState*s){
 Operations o=operations(s);Symbol count=require_local_pattern_count(s),up=require_pattern_count_upper(s);
 return E(CHOOSE(NOT(A(up,A(count,L(R(X)),B),L(R(Y))))));
}
GET(require_local_pattern_witness,"localPatternWitness",2,pattern_witness)
/* X=(two boxes), Y=a proposed common separating coordinate. */
static Symbol pattern_apart(DefinitionState*s){
 Operations o=operations(s);Symbol len=require_list_length(s),nat=require_to_nat(s);
 Symbol at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT);
 Symbol apart=four_color_parts_require(s,PT_DISJOINT);
 return E(AND(A(lt,U(nat,R(Y)),U(len,P0(R(X)))),
  AND(A(lt,U(nat,R(Y)),U(len,P1(R(X)))),
   A(apart,A(at,P0(R(X)),R(Y)),A(at,P1(R(X)),R(Y))))));
}
GET(require_local_pattern_apart,"localPatternApart",2,pattern_apart)
static Symbol guarded_pattern_witness(DefinitionState*s){
 Operations o=operations(s);Symbol count=require_local_pattern_count(s),up=require_pattern_count_upper(s);
 Symbol allows=require_local_state_allows(s);
 return E(CHOOSE(AND(A(allows,L(R(X)),B),NOT(A(up,A(count,L(P0(R(Y))),B),L(P1(R(Y))))))));
}
GET(require_local_guarded_pattern_witness,"localGuardedPatternWitness",2,guarded_pattern_witness)
/* X=state, Y=(target,excluded index). Each index and containment is checked;
 * these are small witness predicates, not an implicit search over exclusions. */
static Symbol pattern_excluded(DefinitionState*s){
 Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT);
 Symbol len=require_list_length(s),nat=require_to_nat(s);
 Symbol sub=four_color_local_bound_require(s,LB_SUB),meet=four_color_local_bound_require(s,LB_MEET);
 const DefinitionExpr *excluded=A(at,P1(R(X)),P1(R(Y)));
 return E(AND(A(lt,U(nat,P1(R(Y))),U(len,P1(R(X)))),
  AND(NOT(A(lt,U(len,P0(R(X))),U(len,excluded))),
   A(sub,A(meet,P0(R(X)),P0(R(Y))),excluded))));
}
GET(require_local_pattern_excluded,"localPatternExcluded",2,pattern_excluded)
static Symbol pattern_listed(DefinitionState*s){
 Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT);
 Symbol len=require_list_length(s),nat=require_to_nat(s);
 return E(AND(A(lt,U(nat,P1(R(Y))),U(len,P1(R(X)))),EQ(A(at,P1(R(X)),P1(R(Y))),P0(R(Y)))));
}
GET(require_local_pattern_listed,"localPatternListed",2,pattern_listed)
static Symbol state_empty_at(DefinitionState*s){
 Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT);
 Symbol len=require_list_length(s),nat=require_to_nat(s),empty=four_color_parts_require(s,PT_EMPTY);
 return E(AND(A(lt,U(nat,R(Y)),U(len,P0(R(X)))),U(empty,A(at,P0(R(X)),R(Y)))));
}
GET(require_local_state_empty_at,"localStateEmptyAt",2,state_empty_at)
static Symbol state_excluded_at(DefinitionState*s){
 Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT);
 Symbol len=require_list_length(s),nat=require_to_nat(s),sub=four_color_local_bound_require(s,LB_SUB);
 const DefinitionExpr *excluded=A(at,P1(R(X)),R(Y));
 return E(AND(A(lt,U(nat,R(Y)),U(len,P1(R(X)))),
  AND(NOT(A(lt,U(len,P0(R(X))),U(len,excluded))),A(sub,P0(R(X)),excluded))));
}
GET(require_local_state_excluded_at,"localStateExcludedAt",2,state_excluded_at)
