#include "internal.h"
#include "mask-program.h"
#include "definitions/four-color/masks.h"
#include "definitions/set-theory.h"
#include "definitions/functions.h"
#include "definitions/lists.h"
#include "prover/core/lemma-store.h"
#include "prover/core/profile.h"

typedef struct {DefinitionState*s;unsigned direction,palette,row;Symbol op,lhs,rhs;} Row;
static Theorem chain(Theorem a,Theorem b){
 if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
 return proof_trans(a,b);
}
static Symbol projection(unsigned i,Symbol v){return unary(i&1?boolean.P1:boolean.P0,unary(i<2?boolean.P0:boolean.P1,v));}
static Symbol digit(DefinitionState*s,unsigned i){if(!i)return boolean.False;Symbol x=boolean.True;while(--i)x=unary(require_successor(s),x);return x;}
static Symbol row_value(Row*r,bool empty,unsigned bit){
 unsigned color=r->row==3?0:r->row+1;bool active=color&&color!=r->direction;
 unsigned value=(r->palette>>(2*(color^(active&&bit?r->direction:0))))&3;
 Symbol child=empty||!active?boolean.False:unary(r->op,unary(require_list_tail(r->s),X));
 return term(boolean.Pair,digit(r->s,value),term(boolean.Pair,empty||!active?boolean.True:boolean.False,child));
}
static Theorem row_build(void*data){
 Row*r=data;DefinitionState*s=r->s;Symbol op=r->op,core=require_color_mask_program_core(s),step=require_color_mask_program_step(s),
  selector=projection(r->row,X),len=require_list_length(s),normal=require_to_list(s),tail=require_list_tail(s),at=require_graph_apply(s);
 Theorem law=four_color_mask_program_decomposition(s);
 FolOperator ops[]={{op,0,1},{core,0,2},{step,0,2},{len,0,1},{normal,0,1},{tail,0,1},{at,0,2},{require_successor(s),0,1}};
 FolFold folds[8];fol_operators_begin(folds,8,ops);
 Theorem original=opened(op,X,X);ThmBody call=view(get_thm(original)->f,core);
 Theorem whole=chain(original,proof_equation(proof_template_instantiate(law,X,call.y)));
 ThmBody outer=view(get_thm(whole)->f,conditional.Ite),branches=view(outer.y,boolean.Pair),cons=view(branches.y,step),choice=view(cons.x,conditional.Ite),templates=view(choice.y,boolean.Pair);
 Symbol rest=unary(tail,X);Theorem previous=opened(op,rest,rest);
 proof_profile_enter("mask row: step cases");
 Theorem stepview=proof_congruence(step,proof_refl(cons.x),proof_symm(previous));
 Symbol child=get_thm(previous)->out;
 stepview=chain(stepview,fol_ite_argument(step,choice.x,templates.x,templates.y,child,false));
 stepview=chain(stepview,ite_rewrite(proof_refl(choice.x),four_color_mask_step_rows(s,templates.x,child),four_color_mask_step_rows(s,templates.y,child)));
 proof_profile_leave();proof_profile_enter("mask row: whole program");
 whole=chain(whole,ite_rewrite(proof_refl(outer.x),proof_refl(branches.x),stepview));
 proof_profile_leave();proof_profile_enter("mask row: projection");
 ThmBody nested=view(get_thm(stepview)->f,conditional.Ite),tables=view(nested.y,boolean.Pair);
 Theorem part=fol_ite_argument(selector,choice.x,tables.x,tables.y,X,false);
 part=chain(part,ite_rewrite(proof_refl(choice.x),fol_equal(term(selector,tables.x,X),row_value(r,false,1)),fol_equal(term(selector,tables.y,X),row_value(r,false,0))));
 Theorem result=proof_diagonal_congruence(selector,whole);
 result=chain(result,fol_ite_argument(selector,outer.x,branches.x,get_thm(stepview)->f,X,false));
 result=chain(result,ite_rewrite(proof_refl(outer.x),fol_equal(term(selector,branches.x,X),row_value(r,true,0)),part));
 result=chain(fol_equal(r->lhs,get_thm(result)->out),result);result=chain(result,fol_equal(get_thm(result)->f,r->rhs));
 proof_profile_leave();
 fol_operators_end(folds,8);return result;
}
Theorem four_color_mask_program_row(DefinitionState*s,unsigned d,unsigned p,unsigned i){
 theory_require(i<4,"mask program row");Row r={s,d,p,i,require_color_mask_program(s,d,p),0,0};
 fol_prove_unary(r.op);fol_prove_unary(require_list_length(s));fol_prove_unary(require_to_list(s));fol_prove_unary(require_list_tail(s));
 r.lhs=projection(i,unary(r.op,X));
 Symbol empty=eq_value(unary(require_list_length(s),X),boolean.False),head=term(require_graph_apply(s),unary(require_to_list(s),X),boolean.False);
 r.rhs=ite(empty,row_value(&r,true,0),ite(eq_value(head,boolean.True),row_value(&r,false,1),row_value(&r,false,0)));
 char key[96];snprintf(key,sizeof(key),"four-color.mask-program-row.%u.%u.%u.v1",d,p,i);
 return lemma_require(key,(ThmBody){r.lhs,r.rhs,X,Y},row_build,&r);
}
Theorem four_color_mask_program_rows(DefinitionState*s){
 Theorem result=proof_refl(boolean.True);
 for(unsigned d=1;d<4;++d)for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b){
  unsigned p=(a<<2)|(b<<4)|((6-a-b)<<6);
  for(unsigned i=0;i<4;++i){Theorem t=proof_equation(eq_introduce(four_color_mask_program_row(s,d,p,i)));
   result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,result),logic_from_truth(boolean.True,t)));}
 }
 return result;
}
