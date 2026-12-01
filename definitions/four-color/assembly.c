#include "internal.h"
#include "assembly.h"
#include "presentation-root.h"
#include "hubcap-assembly.h"
#include "definitions/numerals.h"
static Symbol interval(DefinitionState*s){
 Operations o=operations(s);Symbol nat=require_to_nat(s),lt=four_color_structure_require(s,SC_LT),
 excluded=four_color_presentation_root_require(s,PR_EXCLUDED_ARITY);
 return E(AI(ONE,IMP(AND(NOT(A(lt,U(nat,B),L(U(nat,R(X))))),
                           A(lt,U(nat,B),L(U(nat,R(Y))))),U(excluded,B))));
}
GET(require_excluded_degree_interval,"excludedDegreeInterval",2,interval)
static Symbol outside(DefinitionState*s){
 Operations o=operations(s);Symbol nat=require_to_nat(s),lt=four_color_structure_require(s,SC_LT),
 excluded=four_color_presentation_root_require(s,PR_EXCLUDED_ARITY);
 return E(AI(ONE,IMP(OR(A(lt,U(nat,B),L(U(nat,R(X)))),
                       NOT(A(lt,U(nat,B),L(U(nat,R(Y)))))),U(excluded,B))));
}
GET(require_excluded_degree_outside,"excludedDegreeOutside",2,outside)
static Symbol all_degrees(DefinitionState*s){
 Operations o=operations(s);Symbol excluded=four_color_presentation_root_require(s,PR_EXCLUDED_ARITY);
 return E(AI(ONE,U(excluded,B)));
}
GET(require_all_degrees_excluded,"allDegreesExcluded",0,all_degrees)
static Symbol positive(DefinitionState*s){
 Operations o=operations(s);Symbol minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),
 charge=require_map_discharge_charge(s),le=require_integer_le(s);
 return E(AI(U(minimal,B),EA(IN(B,L(U(darts,B))),NOT(A(le,A(charge,L(B),B),ZERO)))));
}
GET(require_minimal_positive_charge,"minimalPositiveCharge",0,positive)

Symbol four_color_empty_degree_interval_body(DefinitionState*s){
 Operations o=operations(s);Symbol op=require_excluded_degree_interval(s);
 return E(A(op,R(X),R(X)));
}
Symbol four_color_extend_degree_interval_body(DefinitionState*s){
 Operations o=operations(s);Symbol op=require_excluded_degree_interval(s),
  excluded=four_color_presentation_root_require(s,PR_EXCLUDED_ARITY),next=require_natural_successor(s);
 return E(IMP(AND(A(op,R(X),R(Y)),U(excluded,R(Y))),A(op,R(X),U(next,R(Y)))));
}
Symbol four_color_cover_degrees_body(DefinitionState*s){
 Operations o=operations(s);Symbol in=require_excluded_degree_interval(s),
  out=require_excluded_degree_outside(s),all=require_all_degrees_excluded(s);
 return E(IMP(AND(A(out,R(X),R(Y)),A(in,R(X),R(Y))),R(all)));
}
Symbol four_color_eliminate_positive_hub_body(DefinitionState*s){
 Operations o=operations(s);Symbol positive=require_minimal_positive_charge(s),
  all=require_all_degrees_excluded(s),none=require_no_minimal_map(s);
 return E(IMP(AND(R(positive),R(all)),R(none)));
}
Symbol four_color_minimal_charge_baseline_body(DefinitionState*s){
 Operations o=operations(s);Symbol minimal=require_map_minimal_counterexample(s),
  darts=require_map_darts(s),face=require_map_face(s),family=require_orbit_family(s),
  card=require_nat_cardinality(s),mul=require_integer_mul(s),sub=require_integer_sub(s);
 Symbol ten=definition_numeral_u64(s,10),sixty=definition_numeral_u64(s,60),
  total=definition_numeral_u64(s,120);
 const DefinitionExpr *carrier=U(darts,R(X)),*faces=A(family,carrier,U(face,R(X)));
 const DefinitionExpr *charge=A(sub,A(mul,U(card,faces),R(sixty)),A(mul,U(card,carrier),R(ten)));
 return E(IMP(U(minimal,R(X)),EQ(charge,R(total))));
}
