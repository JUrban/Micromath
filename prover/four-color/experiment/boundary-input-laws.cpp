#include "boundary-input-laws.h"
extern "C" {
#include "prover/four-color/internal.h"
#include "definitions/four-color/boundary-input.h"
#include "definitions/lists.h"
}
namespace fourcolor {
BoundaryLemmas require_boundary_input_laws(DefinitionState*s,BitPathLemmas paths){
 Symbol check=require_boundary_color_check(s),row=require_boundary_color_row(s),cons=require_list_cons(s);
 Theorem empty=four_color_finitary_fact(s,"boundary-agreement-empty",X,Y);
 empty=proof_as_application(empty,check,boolean.False,X);
 Symbol head=unary(boolean.P0,X),tail=unary(boolean.P1,X),descriptor=unary(boolean.P0,head);
 Symbol a=term(row,descriptor,Y),b=term(check,tail,Y),body=term(boolean.And,a,b),list=term(cons,head,tail);
 Symbol cell=term(check,list,Y),statement=eq_value(cell,body);
 Theorem step=proof_equation(four_color_finitary_fact(s,"boundary-agreement-cons",X,Y));
 step=proof_trans(step,fol_equal(get_thm(step)->f,statement));
 step=proof_as_application(step,equality_axioms.Eq,cell,body);
 step=proof_as_application(proof_symm(eq_eliminate(step)),check,list,Y);
 Theorem transport=four_color_finitary_fact(s,"boundary-color-transport",X,Y);
 transport=proof_as_application(transport,require_boundary_color_transport(s),X,Y);
 return {paths,empty,step,transport};
}
}
