#include <string.h>
#include "structural-laws.h"
#include "internal.h"
#include "definitions/four-color/bulk-tables.h"
#include "definitions/four-color/structure.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"

bool four_color_bulk_law_available(const char *name) {
 return !strcmp(name,"bulk-leaf-2")||!strcmp(name,"bulk-leaf-3")||!strcmp(name,"bulk-leaf-5")||
  !strcmp(name,"bulk-fork-2")||!strcmp(name,"bulk-fork-3")||!strcmp(name,"bulk-fork-5")||
  !strcmp(name,"bulk-read-leaf")||!strcmp(name,"bulk-read-fork");
}
/* Open only the chosen interpreter. The arbitrary-algebra law supplies its
 * recursion step; the rest is a small binder evaluation, with the consumer's
 * named list/query operations kept folded. Cache this specialization once,
 * rather than evaluating interpreter definitions for each concrete tree. */
Theorem four_color_bulk_law(DefinitionState*s,const char*name,Symbol lhs,Symbol rhs,Theorem law) {
 ScratchMark mark=theory_scratch_mark();
 theory_require(four_color_bulk_law_available(name),"bulk specialization kind");
 bool isleaf=strstr(name,"leaf")!=NULL;
 ThmBody call=*get_thm(theory_node(lhs).definition);
 Theorem outer=opened(call.f,call.x,call.y);
 Symbol fold=four_color_bulk_fold_require(s),leaf=four_color_bulk_require(s,BT_LEAF),fork=four_color_bulk_require(s,BT_FORK);
 ThmBody f=view(get_thm(outer)->f,fold),node=view(f.x,isleaf?leaf:fork);
 Symbol argument=isleaf?node.x:term(boolean.Pair,node.x,node.y);
 Theorem instance=proof_equation(proof_template_instantiate(law,argument,f.y));
 outer=proof_trans(outer,fol_equal(get_thm(outer)->f,get_thm(instance)->out));
 Theorem result=proof_trans(outer,instance);
 ThmBody body=view(get_thm(instance)->f,context.Let);
 FolOperator ops[3];size_t n=0;
 if(call.f==four_color_bulk_require(s,BT_LIST)){
  ops[n++]=(FolOperator){require_list_cons(s),0,2};
  ops[n++]=(FolOperator){require_list_concat(s),0,2};
 }else if(call.f==four_color_bulk_require(s,BT_RANGE)){
  ops[n++]=(FolOperator){require_to_nat(s),0,1};
  ops[n++]=(FolOperator){require_natural_successor(s),0,1};
 }else if(call.f==four_color_bulk_require(s,BT_READ))
  ops[n++]=(FolOperator){four_color_structure_require(s,SC_AT),0,2};
 FolFold scopes[3];fol_operators_begin(scopes,n,ops);
 result=proof_trans(result,fol_value(body.x,body.y));
 result=proof_trans(result,fol_equal(get_thm(result)->f,rhs));
 fol_operators_end(scopes,n);
 result=proof_equation(result);ThmBody h=*get_thm(result);
 theory_require(h.out==lhs&&h.f==rhs&&h.x==X&&h.y==Y,"bulk specialization exact endpoint");
 return theory_scratch_return(mark,result);
}
