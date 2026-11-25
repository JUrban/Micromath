#include <string.h>
#include "structural-laws.h"
#include "internal.h"
#include "definitions/lists.h"
#include "definitions/functions.h"
#include "definitions/arithmetic.h"

const char *four_color_map_law_premise(const char *name) {
 const char *suffix=NULL;
 if(!strncmp(name,"group-keys-",11))suffix=name+11;
 else if(!strncmp(name,"edge-keys-",10))suffix=name+10;
 else if(!strncmp(name,"natural-keys-",13))suffix=name+13;
 if(!suffix)return NULL;
 if(!strcmp(suffix,"empty"))return "list-map-empty";
 if(!strcmp(suffix,"cons"))return "list-map-cons";
 if(!strcmp(suffix,"concat"))return "list-map-concat";
 return NULL;
}
/* Specialize the element body once; never traverse a concrete list. Keep the
 * generic map folded by using its definition equation in the reverse direction
 * for the named element maps. No context law for the whole map is needed;
 * the natural-key specialization prepares toNat's pointwise law once. */
Theorem four_color_map_law(DefinitionState *s,const char *name,Symbol lhs,Symbol rhs,Theorem law) {
 FolFold normal;bool natural=!strncmp(name,"natural-keys-",13);
 if(natural)fol_fold_begin(&normal,require_to_nat(s));
 ScratchMark mark=theory_scratch_mark();
 const char *premise=four_color_map_law_premise(name);
 theory_require(premise!=NULL,"list-map specialization kind");
 ThmBody call=*get_thm(theory_node(lhs).definition);
 Theorem outer=opened(call.f,call.x,call.y);
 ThmBody m=view(get_thm(outer)->f,require_list_map(s));
 Symbol argument=boolean.False,cons=require_list_cons(s),cat=require_list_concat(s);
 bool empty=!strcmp(premise,"list-map-empty"),prepend=!strcmp(premise,"list-map-cons");
 ThmBody node={0};
 if(!empty){node=view(call.x,prepend?cons:cat);argument=term(boolean.Pair,node.x,node.y);}
 Theorem instance=proof_equation(proof_template_instantiate(law,argument,m.y));
 Theorem result=proof_trans(outer,fol_equal(get_thm(outer)->f,get_thm(instance)->out));
 result=proof_trans(result,instance);
 if(!empty){
  Theorem left=prepend?fol_value(node.x,m.y):proof_symm(opened(call.f,node.x,node.x));
  Theorem right=proof_symm(opened(call.f,node.y,node.y));
  Theorem step=proof_congruence(prepend?cons:cat,left,right);
  result=proof_trans(result,fol_equal(get_thm(result)->f,get_thm(step)->out));
  result=proof_trans(result,step);
 }
 result=proof_trans(result,fol_equal(get_thm(result)->f,rhs));
 result=proof_equation(result);ThmBody h=*get_thm(result);
 theory_require(h.out==lhs&&h.f==rhs&&h.x==X&&h.y==Y,"list-map specialization exact endpoints");
 result=theory_scratch_return(mark,result);
 if(natural)fol_fold_end(&normal);
 return result;
}
