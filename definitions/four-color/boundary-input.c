#include "internal.h"
#include "boundary-input.h"
#include "color-bits.h"
#include "interpreters.h"
#include "decoded.h"
static Symbol row(DefinitionState*s){
 Operations o=operations(s);Symbol at=require_diagram_bit_at(s),apply=require_graph_apply(s),
  low=require_color_low(s),high=require_color_high(s),round=definition_symbol(s,"ite.RoundBool");
 const DefinitionExpr *value=A(apply,P0(R(Y)),PAIR(ONE,R(X)));
 return E(AND(EQ(A(at,V0,P1(R(Y))),U(round,U(low,value))),
              EQ(A(at,V1,P1(R(Y))),U(round,U(high,value)))));
}
GET(require_boundary_color_row,"boundaryColorRow",2,row)
static Symbol check(DefinitionState*s){
 Operations o=operations(s);Symbol row=require_boundary_color_row(s),list=require_to_list(s),range=require_function_image(s);
 return E(AI(IN(B,L(U(range,U(list,R(X))))),A(row,P0(B),L(R(Y)))));
}
GET(require_boundary_color_check,"boundaryColorCheck",2,check)
static Symbol bad(DefinitionState*s){
 Operations o=operations(s);Symbol valid=require_diagram_code_valid(s),decode=require_diagram_decode(s),
  trace=require_diagram_trace(s),space=require_trace_space(s),len=require_list_length(s),
  ring=require_diagram_code_ring(s),good=require_diagram_code_good(s);
 const DefinitionExpr *t=A(trace,U(decode,R(X)),R(Y)),*n=U(len,U(ring,R(X)));
 return E(AND(U(valid,R(X)),AND(IN(t,U(space,n)),NOT(A(good,R(X),t)))));
}
GET(require_semantic_boundary_bad,"semanticBoundaryBad",2,bad)
static Symbol transport(DefinitionState*s){
 Operations o=operations(s);Symbol check=require_boundary_color_check(s),bad=require_diagram_code_bad(s),semantic=require_semantic_boundary_bad(s);
 return E(IMP(A(check,P0(V1),R(Y)),EQ(A(bad,R(X),P1(R(Y))),A(semantic,R(X),P0(R(Y))))));
}
GET(require_boundary_color_transport,"boundaryColorTransport",2,transport)
