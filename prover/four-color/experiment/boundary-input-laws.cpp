#include "boundary-input-laws.h"
extern "C" {
#include "definitions/four-color/boundary-input.h"
#include "definitions/lists.h"
#include "prover/logic/bool.h"
}
namespace fourcolor {
BoundaryLemmas declare_boundary_input_laws(DefinitionState*s,BitPathLemmas paths,DiagramAdmission admit){
 Symbol check=require_boundary_color_check(s),row=require_boundary_color_row(s),cons=require_list_cons(s);
 Theorem empty=admit(boolean.True,check,boolean.False,X,"boundary agreement empty (global)");
 Symbol head=unary(boolean.P0,X),tail=unary(boolean.P1,X),descriptor=unary(boolean.P0,head);
 Symbol a=term(row,descriptor,Y),b=term(check,tail,Y),body=term(boolean.And,a,b),list=term(cons,head,tail);
 Theorem step=admit(body,check,list,Y,"boundary agreement cons (global)");
 Theorem transport=admit(boolean.True,require_boundary_color_transport(s),X,Y,"boundary color transport (global)");
 return {paths,empty,step,transport};
}
}
