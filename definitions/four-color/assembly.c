#include "internal.h"
#include "assembly.h"
#include "presentation-root.h"
#include "hubcap-assembly.h"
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
static Symbol no_minimal(DefinitionState*s){
 Operations o=operations(s);Symbol minimal=require_map_minimal_counterexample(s);
 return E(AI(ONE,NOT(U(minimal,B))));
}
GET(require_no_minimal_map,"noMinimalMapCounterexample",0,no_minimal)
static Symbol color(DefinitionState*s){
 Operations o=operations(s);Symbol eligible=require_map_eligible(s),colorable=require_map_colorable(s);
 return E(AI(U(eligible,B),U(colorable,B)));
}
GET(require_combinatorial_four_color,"combinatorialFourColor",0,color)
