#include "internal.h"
#include "mask-program.h"
#include "color-bits.h"
#include "definitions/four-color/masks.h"
#include "definitions/four-color/flips.h"
#include "definitions/four-color/color-bits.h"
#include "definitions/lists.h"
#include "prover/arithmetic/theorems.h"
#include "prover/core/lemma-store.h"
#include "prover/core/profile.h"
#include "prover/logic/boolean-prover.h"

typedef struct {DefinitionState*s;unsigned d,p;Symbol op,lhs,rhs;} Request;
static Theorem chain(Theorem a,Theorem b){if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));return proof_trans(a,b);}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem qchain(Theorem a,Theorem b){ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));return logic_eq_transitive(a,b);}
static Symbol active(DefinitionState*s,unsigned d,Symbol letter){return both(set_in(letter,require_nonzero_colors(s)),unary(boolean.Not,eq_value(letter,four_color_digit(s,d))));}
static Symbol pick(DefinitionState*s,unsigned d,Symbol yes,Symbol no,Symbol letter){Symbol out=no;for(unsigned c=4;--c;)out=ite(eq_value(letter,four_color_digit(s,c)),c==d?no:yes,out);return out;}
/* A fixed three-test decision tree, converted once to a Boolean polynomial.
 * Its leaves stay opaque; no program or mask definition is unfolded. */
static Theorem polynomial(Symbol tree,Symbol yes,Symbol no){
 if(tree==yes||tree==no)return proof_refl(tree);
 ThmBody t=view(tree,conditional.Ite),b=view(t.y,boolean.Pair);
 Theorem out=ite_boolean_selection(t.x,b.x,b.y),round=proof_symm(logic_proposition(t.x));
 out=chain(out,proof_congruence(boolean.Or,proof_congruence(boolean.And,round,proof_refl(b.x)),
  proof_congruence(boolean.And,proof_diagonal_congruence(boolean.Not,round),proof_refl(b.y))));
 return chain(out,proof_congruence(boolean.Or,proof_congruence(boolean.And,proof_refl(t.x),polynomial(b.x,yes,no)),
  proof_congruence(boolean.And,proof_refl(unary(boolean.Not,t.x)),polynomial(b.y,yes,no))));
}
static Theorem selector_build(void*data){
 Request*r=data;DefinitionState*s=r->s;Symbol yes=boolean.P0,no=boolean.P1,a[3],guards[3];
 for(unsigned i=0;i<3;++i)a[i]=eq_value(Y,four_color_digit(s,i+1));
 Theorem facts[3];unsigned k=0;for(unsigned i=1;i<4;++i)for(unsigned j=i+1;j<4;++j){facts[k]=four_color_tests_exclusive(s,Y,i,j);guards[k]=get_thm(facts[k])->out;++k;}
 Symbol phi=both(guards[0],both(guards[1],guards[2]));
 Theorem truephi=proof_congruence(boolean.And,facts[0],proof_congruence(boolean.And,facts[1],facts[2]));
 truephi=chain(truephi,bool_evaluate(get_thm(truephi)->f));
 Theorem left=polynomial(pick(s,r->d,yes,no,Y),yes,no);
 Theorem right=ite_rewrite(proof_congruence(boolean.And,four_color_nonzero_membership(s,Y),proof_refl(unary(boolean.Not,a[r->d-1]))),proof_refl(yes),proof_refl(no));
 right=chain(right,polynomial(get_thm(right)->f,yes,no));
 Symbol l=get_thm(left)->f,h=get_thm(right)->f,atoms[]={a[0],a[1],a[2],yes,no};
 Theorem first=proof_symm(chain(proof_congruence(boolean.And,truephi,proof_refl(l)),boolean_equation(both(boolean.True,l),l,1,&l)));
 Theorem last=chain(proof_congruence(boolean.And,truephi,proof_refl(h)),boolean_equation(both(boolean.True,h),h,1,&h));
 left=chain(left,first);left=chain(left,boolean_equation(both(phi,l),both(phi,h),5,atoms));
 return chain(chain(left,last),proof_symm(right));
}
static Theorem selector(DefinitionState*s,unsigned d){
 Request r={.s=s,.d=d};char key[80];snprintf(key,sizeof(key),"four-color.active-selection.%u.v1",d);
 Symbol lhs=pick(s,d,boolean.P0,boolean.P1,Y),rhs=ite(active(s,d,Y),boolean.P0,boolean.P1);
 return lemma_require(key,(ThmBody){lhs,rhs,X,Y},selector_build,&r);
}
static Theorem row_action(Symbol action,Symbol row,Symbol program){
 ThmBody r=view(row,boolean.Pair),flags=view(r.y,boolean.Pair);
 theory_require(flags.x==boolean.True||flags.x==boolean.False,"compiled row self flag");
 Theorem t=fol_equal(term(action,row,program),ite(flags.x,program,flags.y));
 return chain(t,flags.x==boolean.True?ite_true(program,flags.y):ite_false(program,flags.y));
}
PROFILE_STATIC_PROOF(advance_build,(void*data),(data)){
 Request*r=data;DefinitionState*s=r->s;Symbol op=r->op,program=unary(op,X),tail=unary(require_list_tail(s),X),child=unary(op,tail),
  entry=require_color_program_entry(s),advance=require_color_program_advance(s),
  action=ite(unary(boolean.P0,unary(boolean.P1,X)),Y,unary(boolean.P1,unary(boolean.P1,X))),
  e=eq_value(unary(require_list_length(s),X),boolean.False);
 Theorem picklaw=selector(s,r->d),empty=four_color_mask_program_empty_tail(s),rows[4];
 Theorem digits[]={proof_refl(boolean.True),arithmetic_successor_one(s),0};digits[2]=proof_diagonal_congruence(require_successor(s),digits[1]);
 for(unsigned i=0;i<4;++i)rows[i]=four_color_mask_program_row(s,r->d,r->p,i);
 FolOperator ops[]={{op,0,1},{entry,0,2},{advance,0,2},{require_list_length(s),0,1},{require_list_tail(s),0,1},{require_successor(s),0,1}};
 FolFold folds[6];fol_operators_begin(folds,6,ops);
 Theorem original=opened(op,X,X);ThmBody call=view(get_thm(original)->f,require_color_mask_program_core(s));
 empty=proof_equation(proof_template_instantiate(empty,X,call.y));empty=proof_as_application(empty,boolean.Impl,e,view(get_thm(empty)->f,boolean.Impl).y);
 empty=qchain(under(e,opened(op,tail,tail)),empty);empty=qchain(empty,under(e,proof_symm(original)));
 Theorem exhausted=eq_conditional_select(logic_eq_symmetry(empty)),out[4];Symbol values[4];
 for(unsigned i=0;i<4;++i){
  unsigned c=i==3?0:i+1;bool moving=c&&c!=r->d;
  ThmBody outer=view(get_thm(rows[i])->f,conditional.Ite),branches=view(outer.y,boolean.Pair),inner=view(branches.y,conditional.Ite),bits=view(inner.y,boolean.Pair);
  Theorem inside=fol_ite_argument(action,inner.x,bits.x,bits.y,program,false);
  inside=chain(inside,ite_rewrite(proof_refl(inner.x),row_action(action,bits.x,program),row_action(action,bits.y,program)));
  values[i]=moving?child:program;inside=chain(inside,ite_diagonal(inner.x,values[i]));
  out[i]=proof_congruence(action,rows[i],proof_refl(program));
  out[i]=chain(out[i],fol_ite_argument(action,outer.x,branches.x,branches.y,program,false));
  out[i]=chain(out[i],ite_rewrite(proof_refl(outer.x),row_action(action,branches.x,program),inside));
  out[i]=chain(out[i],moving?exhausted:ite_diagonal(outer.x,program));
 }
 Theorem chosen=opened(entry,program,Y);Symbol original_rows[4],conditions[3],tree=get_thm(chosen)->f;
 for(unsigned i=0;i<3;++i){ThmBody t=view(tree,conditional.Ite),b=view(t.y,boolean.Pair);conditions[i]=t.x;original_rows[i]=b.x;tree=b.y;}original_rows[3]=tree;
 Theorem t=out[3];Symbol rest=original_rows[3];
 for(unsigned i=3;i--;){
  Theorem branch=fol_ite_argument(action,conditions[i],original_rows[i],rest,program,false);
  branch=chain(branch,ite_rewrite(proof_refl(conditions[i]),out[i],t));
  ThmBody sides=view(view(get_thm(branch)->f,conditional.Ite).y,boolean.Pair);
  branch=chain(branch,ite_rewrite(proof_congruence(equality_axioms.Eq,proof_refl(Y),digits[i]),proof_refl(sides.x),proof_refl(sides.y)));
  rest=ite(conditions[i],original_rows[i],rest);t=branch;
 }
 Theorem result=chain(opened(advance,program,Y),proof_congruence(action,chosen,proof_refl(program)));
 result=chain(result,t);result=chain(result,proof_equation(proof_template_instantiate(picklaw,term(boolean.Pair,child,program),Y)));
 result=chain(fol_equal(r->lhs,get_thm(result)->out),result);result=chain(result,fol_equal(get_thm(result)->f,r->rhs));
 fol_operators_end(folds,6);return result;
}
Theorem four_color_mask_program_advance(DefinitionState*s,unsigned d,unsigned p){
 Request r={.s=s,.d=d,.p=p,.op=require_color_mask_program(s,d,p)};fol_prove_unary(r.op);fol_prove_unary(require_list_tail(s));fol_prove_unary(require_list_length(s));
 r.lhs=term(require_color_program_advance(s),unary(r.op,X),Y);
 r.rhs=ite(active(s,d,Y),unary(r.op,unary(require_list_tail(s),X)),unary(r.op,X));
 char key[96];snprintf(key,sizeof(key),"four-color.mask-program-advance.%u.%u.v1",d,p);
 return lemma_require(key,(ThmBody){r.lhs,r.rhs,X,Y},advance_build,&r);
}
Theorem four_color_mask_program_advances(DefinitionState*s){
 Theorem result=proof_refl(boolean.True);
 for(unsigned d=1;d<4;++d)for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b){unsigned p=(a<<2)|(b<<4)|((6-a-b)<<6);
  Theorem t=proof_equation(eq_introduce(four_color_mask_program_advance(s,d,p)));
  result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,result),logic_from_truth(boolean.True,t)));
 }return result;
}
