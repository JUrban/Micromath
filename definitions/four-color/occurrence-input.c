#include "internal.h"
#include "occurrence-input.h"
#include "exclusion.h"
#include "encoding.h"
#include "structure.h"
#include "color-constraints.h"
#include "decoded.h"
#include "embedding.h"
static Symbol candidates(DefinitionState*s){
 Operations o=operations(s);Symbol candidate=require_diagram_color_candidate(s),cset=four_color_encoding_require(s,AD_CONTRACT_SET);
 const DefinitionExpr *payload=P1(P1(P1(R(X))));
 const DefinitionExpr *args=PAIR(P0(payload),PAIR(U(cset,P1(payload)),R(Y)));
 return E(EX(A(candidate,L(args),B)));
}
GET(require_encoding_color_candidates,"encodingColorCandidates",2,candidates)
static Symbol premises(DefinitionState*s){
 Operations o=operations(s);Symbol check=four_color_structure_require(s,SC_CHECK),
  structure=four_color_structure_require(s,SC_CONCLUSION),encoding=four_color_encoding_require(s,AD_CONCLUSION);
 return E(AND(U(check,V0),AND(U(structure,V0),U(encoding,R(X)))));
}
GET(require_encoding_occurrence_premises,"encodingOccurrencePremises",1,premises)
static Symbol map_face_names(DefinitionState *s){
  Operations o=operations(s);Symbol map=four_color_structure_require(s,SC_MAP),read=four_color_structure_require(s,SC_AT),
    darts=require_map_darts(s),graph=require_function_graph(s);
  Symbol labels=E(P0(R(X))),left=definition_symbol(s,"bool.P0"),right=definition_symbol(s,"bool.P1");
  for(unsigned i=0;i<SC_LABEL;++i)labels=definition_unary(s,right,labels);
  labels=definition_unary(s,left,labels);
  const DefinitionExpr *names=P0(V1);
  const DefinitionExpr *body=A(read,L(names),A(read,L(R(labels)),B));
  return E(A(graph,U(darts,U(map,V0)),body));
}
GET(require_encoding_map_face_names,"encodingMapFaceNames",1,map_face_names)
static Symbol contract_graph_coloring(DefinitionState *s){
  Operations o=operations(s);
  Symbol read=four_color_structure_require(s,SC_AT),vertices=require_diagram_code_vertices(s),
    normal=require_to_list(s),inverse=require_inverse(s),at=require_graph_apply(s),
    clamp=require_to_four_color(s),graph=require_function_graph(s);
  Symbol reps=E(P0(R(X))),left=definition_symbol(s,"bool.P0"),right=definition_symbol(s,"bool.P1");
  for(unsigned i=0;i<SC_REPS;++i)reps=definition_unary(s,right,reps);
  reps=definition_unary(s,left,reps);
  const DefinitionExpr *index=A(at,L(U(inverse,U(normal,P0(V1)))),B);
  const DefinitionExpr *representative=A(read,L(R(reps)),index),*code=P0(P1(P1(P1(R(X)))));
  return E(A(graph,U(vertices,code),U(clamp,A(at,L(R(Y)),representative))));
}
GET(require_encoding_contract_graph_coloring,"encodingContractGraphColoring",2,contract_graph_coloring)
Symbol four_color_encoding_occurrence_transport_body(DefinitionState*s){
 Operations o=operations(s);Symbol premise=require_encoding_occurrence_premises(s),
  excluded=require_configuration_excluded(s),candidate=require_encoding_color_candidates(s);
 return E(IMP(U(premise,R(X)),IMP(NOT(U(excluded,V0)),A(candidate,R(X),R(Y)))));
}
GET(require_encoding_occurrence_transport,"encodingOccurrenceTransport",2,four_color_encoding_occurrence_transport_body)
