/* One recurrence proof for every mask compiler. Compare the first n steps
 * by recursion congruence; only the final reverse-index step reads the head.
 * Neither palettes nor row templates are unfolded in this proof. */
#include "internal.h"
#include "mask-program.h"
#include "definitions/four-color/masks.h"
#include "definitions/lists.h"
#include "definitions/functions.h"
#include "definitions/arithmetic.h"
#include "definitions/set-theory.h"
#include "prover/lists/theorems.h"
#include "prover/arithmetic/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/core/lemma-store.h"
#include "prover/core/profile.h"

typedef struct {
 DefinitionState*s;Symbol core,step,rec,rev,cons,len,norm,at,nat,succ,next,normal;
 Symbol a,l,w,n,base,yes,no;Theorem size,fixed,word_fixed,number,left,right;
 ThmBody lc,rc;
} Cons;
static Theorem chain(Theorem a,Theorem b){
 if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
 return proof_trans(a,b);
}
static Theorem exact(Theorem t){
 t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));
}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem qchain(Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));
 return logic_eq_transitive(a,b);
}
static Theorem use(Theorem law,Theorem fact){
 law=proof_equation(law);ThmBody d=view(get_thm(law)->f,boolean.Impl);
 return logic_apply(logic_from_truth(get_thm(fact)->x,law),fol_align_conclusion(fact,d.x));
}
static Theorem named(Cons*c,unsigned family,const char*name,Symbol x,Symbol y){
 const DefinitionChallenge*q=family==0?set_theory_challenge(name):family==1?arithmetic_challenge(name):four_color_finitary_challenge(name);
 Theorem t=family==0?require_set_theory_theorem(c->s,q):family==1?require_arithmetic_theorem(c->s,q):require_four_color_finitary_theorem(c->s,q);
 t=chain(proof_equation(t),opened(definition_require(c->s,&q->recipe),X,Y));
 return proof_equation(proof_template_instantiate(t,x,y));
}
/* Reverse-index transport plus one bounded tail access. */
PROFILE_STATIC_PROOF(tail_letter,(Cons*c,Symbol k,Theorem member),(c,k,member)){
 Symbol g=get_thm(member)->x,r=term(c->rev,c->n,k);
 Theorem premise=bool_implications_conjoin(logic_weaken(g,c->number),member);
 Theorem index=under(g,proof_congruence(c->rev,c->size,proof_refl(k)));
 index=qchain(index,use(named(c,2,"color-reverse-index-step",c->n,k),premise));
 Theorem bound=logic_and_right(use(named(c,2,"color-reverse-index-bound",c->n,k),premise));
 Theorem access=fol_object_congruence(index,term(c->at,ctx_lift(unary(c->norm,c->w)),context.Bvar0));
 access=qchain(access,under(g,proof_congruence(c->at,c->word_fixed,proof_refl(unary(c->succ,r)))));
 return qchain(access,use(list_truth(c->s,"list-cons-tail-value",term(boolean.Pair,c->a,c->l),r),bound));
}
static Symbol row_body(Cons*c,Symbol accumulator){
 return term(c->step,ite(eq_value(context.Bvar0,boolean.True),ctx_lift(c->yes),ctx_lift(c->no)),ctx_lift(accumulator));
}
PROFILE_STATIC_PROOF(prefix,(Cons*c),(c)){
 Theorem rule=named(c,1,"nat-recursion-congruence",term(boolean.Pair,c->base,c->n),term(boolean.Pair,c->lc.y,c->rc.y));
 ThmBody implication=view(get_thm(rule)->f,boolean.Impl);
 Symbol all=implication.x,w=fol_witness(all,false),k=unary(boolean.P0,w),v=unary(boolean.P1,w);
 ThmBody row=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
 Symbol g=both(boolean.True,row.x);
 Theorem bound=fol_rewrite(logic_extract(g,row.x),proof_congruence(sets.In,proof_refl(k),c->fixed));
 Theorem same=fol_object_congruence(tail_letter(c,k,bound),row_body(c,v));
 Theorem left=fol_value(term(boolean.Pair,k,v),c->lc.y),right=fol_value(term(boolean.Pair,k,v),c->rc.y);
 same=fol_align_conclusion(same,eq_value(get_thm(left)->f,get_thm(right)->f));
 same=fol_rewrite(same,proof_congruence(equality_axioms.Eq,proof_symm(left),proof_symm(right)));
 same=fol_align_conclusion(same,row.y);
 Theorem result=use(rule,fol_all_intro(all,logic_curry(same)));
 Theorem index=proof_congruence(boolean.Pair,proof_refl(c->base),c->fixed);
 result=fol_rewrite(result,proof_congruence(equality_axioms.Eq,
   proof_congruence(c->rec,index,proof_refl(c->lc.y)),proof_congruence(c->rec,index,proof_refl(c->rc.y))));
 return exact(logic_close(result));
}
PROFILE_STATIC_PROOF(last_letter,(Cons*c),(c)){
 Theorem index=proof_congruence(c->rev,c->size,proof_refl(c->n));
 index=chain(index,exact(logic_close(use(named(c,2,"color-reverse-index-last",c->n,Y),c->number))));
 Theorem access=proof_congruence(c->at,c->word_fixed,index);
 return chain(access,list_equation(c->s,"list-cons-head",c->a,c->l));
}
static Theorem build(void*data){
 Cons*c=data;
 const char*ls[]={"list-length-natural","list-cons-length","list-cons-valid","to-list-identity","list-cons-head","list-cons-tail-value"};
 for(size_t i=0;i<sizeof(ls)/sizeof(*ls);++i)(void)list_truth(c->s,ls[i],X,Y);
 (void)named(c,0,"nat-recursion-successor",X,Y);
 (void)named(c,1,"nat-recursion-congruence",X,Y);(void)named(c,1,"to-nat-identity",X,Y);
 (void)named(c,2,"color-reverse-index-last",X,Y);(void)named(c,2,"color-reverse-index-step",X,Y);(void)named(c,2,"color-reverse-index-bound",X,Y);
 FolOperator ops[]={{c->core,0,2},{c->step,0,2},{c->rec,2,2},{c->rev,0,2},{c->cons,0,2},{c->len,0,1},
  {c->norm,0,1},{c->at,0,2},{c->nat,0,1},{c->succ,0,1},{c->next,0,1},{c->normal,0,1}};
 FolFold folds[12];fol_operators_begin(folds,12,ops);
 c->number=logic_from_truth(boolean.True,list_truth(c->s,"list-length-natural",c->l,Y));
 c->fixed=exact(logic_close(use(named(c,1,"to-nat-identity",c->n,Y),c->number)));
 Theorem successor=chain(opened(c->next,c->n,c->n),proof_diagonal_congruence(c->succ,c->fixed));
 c->size=chain(list_equation(c->s,"list-cons-length",c->a,c->l),successor);
 c->word_fixed=exact(logic_close(use(list_truth(c->s,"to-list-identity",c->w,Y),logic_from_truth(boolean.True,list_truth(c->s,"list-cons-valid",c->a,c->l)))));
 c->left=opened(c->core,c->w,Y);c->right=opened(c->core,c->l,Y);
 c->lc=view(get_thm(c->left)->f,c->rec);c->rc=view(get_thm(c->right)->f,c->rec);
 Theorem previous=chain(prefix(c),proof_symm(c->right));
 Theorem result=chain(c->left,proof_congruence(c->rec,proof_congruence(boolean.Pair,proof_refl(c->base),c->size),proof_refl(c->lc.y)));
 result=chain(result,exact(logic_close(use(named(c,0,"nat-recursion-successor",term(boolean.Pair,c->base,c->n),c->lc.y),c->number))));
 Symbol prior=term(c->rec,term(boolean.Pair,c->base,c->n),c->lc.y);
 result=chain(result,fol_value(term(boolean.Pair,c->n,prior),c->lc.y));
 Theorem last=exact(logic_close(fol_object_congruence(under(boolean.True,last_letter(c)),row_body(c,prior))));
 result=chain(result,last);
 Symbol rows=ite(eq_value(c->a,boolean.True),c->yes,c->no);
 result=chain(result,proof_congruence(c->step,proof_refl(rows),previous));
 fol_operators_end(folds,12);return result;
}
Theorem four_color_mask_program_cons(DefinitionState*s){
 Cons c={.s=s,.core=require_color_mask_program_core(s),.step=require_color_mask_program_step(s),.rec=require_natural_recursion(s),
 .rev=require_color_reverse_index(s),.cons=require_list_cons(s),.len=require_list_length(s),.norm=require_to_list(s),.at=require_graph_apply(s),
 .nat=require_natural(s),.succ=require_successor(s),.next=require_natural_successor(s),.normal=require_to_nat(s),.a=boolean.P0,.l=boolean.P1};
 c.w=term(c.cons,c.a,c.l);c.n=unary(c.len,c.l);c.base=unary(boolean.P0,Y);
 c.yes=unary(boolean.P1,unary(boolean.P1,Y));c.no=unary(boolean.P0,unary(boolean.P1,Y));
 Symbol lhs=term(c.core,c.w,Y),rhs=term(c.step,ite(eq_value(c.a,boolean.True),c.yes,c.no),term(c.core,c.l,Y));
 return lemma_require("four-color.mask-program-cons.v1",(ThmBody){lhs,rhs,X,Y},build,&c);
}
