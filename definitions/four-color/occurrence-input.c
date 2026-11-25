#include "internal.h"
#include "occurrence-input.h"
#include "exclusion.h"
#include "encoding.h"
#include "structure.h"
#include "color-constraints.h"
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
static Symbol transport(DefinitionState*s){
 Operations o=operations(s);Symbol premise=require_encoding_occurrence_premises(s),
  excluded=require_configuration_excluded(s),candidate=require_encoding_color_candidates(s);
 return E(IMP(U(premise,R(X)),IMP(NOT(U(excluded,V0)),A(candidate,R(X),R(Y)))));
}
GET(require_encoding_occurrence_transport,"encodingOccurrenceTransport",2,transport)
