#include "internal.h"
#include "semantic-bound.h"
#include "local-bound.h"
#include "structure.h"

static Symbol state_allows(DefinitionState*s){
 Operations o=operations(s);
 Symbol len=require_list_length(s),fit=four_color_parts_require(s,PT_FIT);
 Symbol count=four_color_local_bound_require(s,LB_FIT_COUNT);
 const DefinitionExpr *box=P0(R(X)),*excluded=P1(R(X));
 return E(AND(EQ(U(len,R(Y)),U(len,box)),
   AND(A(fit,box,R(Y)),EQ(A(count,U(len,excluded),PAIR(excluded,R(Y))),ZERO))));
}
GET(require_local_state_allows,"localStateAllows",2,state_allows)
static Symbol state_refines(DefinitionState*s){
 Operations o=operations(s);Symbol allows=require_local_state_allows(s);
 return E(AI(A(allows,L(R(Y)),B),A(allows,L(R(X)),B)));
}
GET(require_local_state_refines,"localStateRefines",2,state_refines)
static Symbol exclusions_cover(DefinitionState*s){
 Operations o=operations(s);Symbol len=require_list_length(s),at=four_color_structure_require(s,SC_AT);
 Symbol count=four_color_structure_require(s,SC_COUNT);
 return E(AI(IN(B,L(U(len,R(Y)))),
  NOT(EQ(A(count,L(U(len,R(X))),PAIR(L(R(X)),A(at,L(R(Y)),B))),ZERO))));
}
GET(require_local_exclusions_cover,"localExclusionsCover",2,exclusions_cover)
/* Read a padded slice directly onto a list tail. Padding is the unconstrained
 * degree interval (0,0). This is ordinary list construction, not a checker. */
static Symbol box_splice(DefinitionState*s){
 Operations o=operations(s);Symbol graph=require_function_graph(s),cat=require_list_concat(s),norm=require_to_nat(s);
 Symbol at=four_color_parts_require(s,PT_AT),add=require_integer_add(s);
 const DefinitionExpr *index=A(add,L(U(norm,P0(P1(R(Y))))),B);
 return E(A(cat,A(graph,U(norm,R(X)),A(at,L(P0(R(Y))),index)),P1(P1(R(Y)))));
}
Symbol require_local_box_splice(DefinitionState*s){
 static const DefinitionRecipe recipe={"definition.fourcolor.finite.localBoxSplice.v2","localBoxSplice",2,0,box_splice,NULL};
 return definition_require(s,&recipe);
}
/* Mapping with an explicit tail lets a constructor proof fuse concatenations
 * without indexing each row or subsequently reassociating the result. */
static Symbol table_onto(DefinitionState*s){
 Operations o=operations(s);Symbol table=four_color_local_bound_require(s,LB_TABLE),cat=require_list_concat(s);
 return E(A(cat,A(table,R(X),P0(R(Y))),P1(R(Y))));
}
GET(require_local_table_onto,"localTableOnto",2,table_onto)
static Symbol range_box(DefinitionState*s){
 Operations o=operations(s);Symbol rec=require_natural_recursion(s),cons=require_list_cons(s);
 return E(A(rec,PAIR(A(cons,R(Y),ZERO),R(X)),A(cons,PAIR(ZERO,ZERO),P1(B))));
}
GET(require_local_range_box,"localRangeBox",2,range_box)
/* Keep an interval consequence folded while a symbolic box is refined. */
static Symbol range_within(DefinitionState*s){
 Operations o=operations(s);Symbol read=four_color_parts_require(s,PT_AT),sub=four_color_parts_require(s,PT_SUBSET);
 return E(A(sub,A(read,R(X),P0(R(Y))),P1(R(Y))));
}
GET(require_local_range_within,"localRangeWithin",2,range_within)
static Symbol table_within(DefinitionState*s){
 Operations o=operations(s);Symbol rec=require_natural_recursion(s),len=require_list_length(s);
 Symbol at=four_color_structure_require(s,SC_AT),within=require_local_range_within(s);
 return E(A(rec,PAIR(ONE,U(len,R(X))),AND(P1(B),A(within,A(at,L(R(X)),P0(B)),L(R(Y))))));
}
GET(require_local_table_within,"localTableWithin",2,table_within)
static Symbol subset_offset(DefinitionState*s){
 Operations o=operations(s);Symbol fold=require_natural_and_fold(s),len=require_list_length(s),norm=require_to_nat(s);
 Symbol at=four_color_structure_require(s,SC_AT),read=four_color_parts_require(s,PT_AT);
 Symbol add=four_color_structure_require(s,SC_ADD),sub=four_color_parts_require(s,PT_SUBSET);
 const DefinitionExpr*test=A(sub,A(read,L(P0(R(X))),A(add,L(U(norm,P1(R(X)))),B)),A(at,L(R(Y)),B));
 return E(A(fold,U(len,R(Y)),test));
}
Symbol require_local_subset_offset(DefinitionState *s){
 static const DefinitionRecipe recipe={"definition.fourcolor.finite.localSubsetOffset.v2",
  "localSubsetOffset",2,0,subset_offset,NULL};
 return definition_require(s,&recipe);
}
static Symbol universal_prefix(DefinitionState*s){
 Operations o=operations(s);Symbol graph=require_function_graph(s),cat=require_list_concat(s),norm=require_to_nat(s);
 return E(A(cat,A(graph,U(norm,R(X)),PAIR(ZERO,ZERO)),R(Y)));
}
Symbol require_local_universal_prefix(DefinitionState *s){
 static const DefinitionRecipe recipe={"definition.fourcolor.finite.localUniversalPrefix.v2",
  "localUniversalPrefix",2,0,universal_prefix,NULL};
 return definition_require(s,&recipe);
}
static Symbol charge_instance(DefinitionState*s){
 Operations o=operations(s);
 Symbol len=require_list_length(s),nat=require_to_nat(s);
 Symbol count=four_color_local_bound_require(s,LB_FIT_COUNT);
 Symbol add=four_color_structure_require(s,SC_ADD),lt=four_color_structure_require(s,SC_LT);
 Symbol allows=require_local_state_allows(s);
 const DefinitionExpr *node=P0(R(Y)),*obs=P1(R(Y));
 const DefinitionExpr *state=P0(node),*limits=P1(node);
 const DefinitionExpr *targets=P0(R(X)),*sources=P1(R(X));
 const DefinitionExpr *upper=A(add,A(count,U(len,targets),PAIR(targets,obs)),U(nat,P1(limits)));
 const DefinitionExpr *lower=A(add,A(count,U(len,sources),PAIR(sources,obs)),U(nat,P0(limits)));
 return E(IMP(A(allows,state,obs),NOT(A(lt,lower,upper))));
}
GET(require_local_charge_instance,"localChargeInstance",2,charge_instance)

static Symbol charge_bound(DefinitionState*s){
 Operations o=operations(s);Symbol instance=require_local_charge_instance(s);
 return E(AI(ONE,A(instance,L(R(X)),PAIR(L(R(Y)),B))));
}
GET(require_local_charge_bound,"localChargeBound",2,charge_bound)
static Symbol data_bound(DefinitionState*s){
 Operations o=operations(s);Symbol bound=require_local_charge_bound(s);
 Symbol targets=four_color_local_bound_require(s,LB_TARGETS),sources=four_color_local_bound_require(s,LB_SOURCES);
 return E(A(bound,PAIR(U(targets,R(X)),U(sources,R(X))),R(Y)));
}
GET(require_local_data_bound,"localDataBound",2,data_bound)

static Symbol count_bound(DefinitionState*s,bool upper,bool witness){
 Operations o=operations(s);Symbol allows=require_local_state_allows(s);
 Symbol len=require_list_length(s),nat=require_to_nat(s);
 Symbol count=four_color_local_bound_require(s,LB_FIT_COUNT);
 Symbol lt=four_color_structure_require(s,SC_LT);
 const DefinitionExpr *boxes=L(P0(R(Y))),*n=L(U(nat,P1(R(Y))));
 const DefinitionExpr *value=A(count,U(len,boxes),PAIR(boxes,B));
 const DefinitionExpr *bad=upper?A(lt,n,value):A(lt,value,n);
 const DefinitionExpr *allowed=A(allows,L(R(X)),B),*bound=NOT(bad);
 return witness?E(CHOOSE(AND(allowed,NOT(bound)))):E(AI(allowed,bound));
}
static Symbol count_upper(DefinitionState*s){return count_bound(s,true,false);}
static Symbol count_lower(DefinitionState*s){return count_bound(s,false,false);}
GET(require_local_count_upper,"localCountUpper",2,count_upper)
GET(require_local_count_lower,"localCountLower",2,count_lower)
static Symbol guarded_pattern_witness(DefinitionState *s){return count_bound(s,true,true);}
Symbol require_local_guarded_pattern_witness(DefinitionState *s){
  static const DefinitionRecipe recipe={"definition.fourcolor.finite.localGuardedPatternWitness.v2",
    "localGuardedPatternWitness",2,0,guarded_pattern_witness,NULL};
  return definition_require(s,&recipe);
}
static Symbol count_equivalent(DefinitionState*s){
 Operations o=operations(s);Symbol allows=require_local_state_allows(s),len=require_list_length(s);
 Symbol count=four_color_local_bound_require(s,LB_FIT_COUNT);
 const DefinitionExpr *left=L(P0(R(Y))),*right=L(P1(R(Y)));
 return E(AI(A(allows,L(R(X)),B),
  EQ(A(count,U(len,left),PAIR(left,B)),A(count,U(len,right),PAIR(right,B)))));
}
GET(require_local_count_equivalent,"localCountEquivalent",2,count_equivalent)
static Symbol box_cover(DefinitionState*s){
 Operations o=operations(s);Symbol len=require_list_length(s),fit=four_color_parts_require(s,PT_FIT);
 const DefinitionExpr *parent=L(R(X)),*yes=L(P0(R(Y))),*no=L(P1(R(Y)));
 return E(AND(EQ(U(len,R(X)),U(len,P0(R(Y)))),AND(EQ(U(len,R(X)),U(len,P1(R(Y)))),
  AI(AND(EQ(U(len,B),U(len,parent)),A(fit,parent,B)),OR(A(fit,yes,B),A(fit,no,B))))));
}
GET(require_local_box_cover,"localBoxCover",2,box_cover)
static Symbol match_box_row(DefinitionState*s){
 Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),len=require_list_length(s),sub=four_color_structure_require(s,SC_SUB),succ=require_natural_successor(s);
 const DefinitionExpr *index=A(sub,A(sub,U(len,R(Y)),U(succ,ZERO)),R(X));
 return E(P0(P1(P1(A(at,R(Y),index)))));
}
static Symbol match_hub_row(DefinitionState*s){
 Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),nat=require_to_nat(s);
 return E(EQ(U(nat,P0(R(Y))),U(nat,P0(P1(A(at,P1(R(Y)),R(X)))))));
}
static Symbol match_fold(DefinitionState*s,bool boxes){
 Operations o=operations(s);Symbol rec=require_natural_recursion(s),cons=require_list_cons(s);
 Symbol row=four_color_semantic_bound_require(s,boxes?NB_MATCH_BOX_ROW:NB_MATCH_HUB_ROW);
 const DefinitionExpr*v=A(row,P0(B),L(R(Y)));
 return E(A(rec,PAIR(boxes?ZERO:ONE,R(X)),boxes?A(cons,v,P1(B)):AND(P1(B),v)));
}
static Symbol match_boxes(DefinitionState*s){return match_fold(s,true);}
static Symbol match_hubs(DefinitionState*s){return match_fold(s,false);}
GET(require_local_match_box_row,"localMatchBoxRow",2,match_box_row)
GET(require_local_match_box_all,"localMatchBoxAll",2,match_boxes)
GET(require_local_match_hub_row,"localMatchHubRow",2,match_hub_row)
GET(require_local_match_hub_all,"localMatchHubAll",2,match_hubs)
Symbol four_color_semantic_bound_require(DefinitionState*s,unsigned i){
 if(i<GB_OPS)return four_color_guarded_bound_require(s,i);
 switch(i){case NB_UPPER:return require_local_count_upper(s);
 case NB_LOWER:return require_local_count_lower(s);
 case NB_CHARGE:return require_local_charge_bound(s);
 case NB_MATCH_BOX_ROW:return require_local_match_box_row(s);case NB_MATCH_BOX_ALL:return require_local_match_box_all(s);
 case NB_MATCH_HUB_ROW:return require_local_match_hub_row(s);case NB_MATCH_HUB_ALL:return require_local_match_hub_all(s);
 default:definitions_require(false,"semantic bound index");return 0;}
}
const char*four_color_semantic_bound_name(unsigned i){
 if(i<GB_OPS)return four_color_guarded_bound_name(i);
 switch(i){case NB_UPPER:return "localCountUpper";case NB_LOWER:return "localCountLower";case NB_CHARGE:return "localChargeBound";
 case NB_MATCH_BOX_ROW:return "localMatchBoxRow";case NB_MATCH_BOX_ALL:return "localMatchBoxAll";
 case NB_MATCH_HUB_ROW:return "localMatchHubRow";case NB_MATCH_HUB_ALL:return "localMatchHubAll";default:return "invalid";}
}
bool four_color_semantic_bound_fold(unsigned i,unsigned*r,unsigned*m){
 if(i<GB_OPS)return four_color_guarded_bound_fold(i,r,m);
 if(i==NB_MATCH_BOX_ALL||i==NB_MATCH_HUB_ALL){*r=i-1;*m=i==NB_MATCH_BOX_ALL?4:0;return true;}return false;
}
