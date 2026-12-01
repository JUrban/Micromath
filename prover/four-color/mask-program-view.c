/* Expose one transition of an arbitrary mask. All later emit/advance proofs
 * use this view, keeping the reverse-index recursion entirely folded. */
#include "internal.h"
#include "mask-program.h"
#include "definitions/four-color/masks.h"
#include "definitions/functions.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/lists/theorems.h"
#include "prover/core/lemma-store.h"
#include "prover/logic/ite-rewrite.h"

typedef struct {DefinitionState*s;Symbol op,step,rec,rev,len,norm,tail,at,cons,lhs,rhs;} View;
static View setup(DefinitionState*s){return (View){s,require_color_mask_program_core(s),require_color_mask_program_step(s),
 require_natural_recursion(s),require_color_reverse_index(s),require_list_length(s),require_to_list(s),
 require_list_tail(s),require_graph_apply(s),require_list_cons(s),0,0};}
static Theorem chain(Theorem a,Theorem b){
 if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
 return proof_trans(a,b);
}
static Theorem exact(Theorem t){t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem qchain(Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));
 return logic_eq_transitive(a,b);
}
static Theorem use(Theorem law,Theorem fact){law=proof_equation(law);ThmBody d=view(get_thm(law)->f,boolean.Impl);return logic_apply(logic_from_truth(get_thm(fact)->x,law),fol_align_conclusion(fact,d.x));}
static void folds_begin(View*c,FolFold f[9]){
 FolOperator ops[]={{c->op,0,2},{c->step,0,2},{c->rec,2,2},{c->rev,0,2},{c->len,0,1},
 {c->norm,0,1},{c->tail,0,1},{c->at,0,2},{c->cons,0,2}};fol_operators_begin(f,9,ops);
}
/* A single binder-aware congruence changes the length and normalized data.
 * It does not compare recursions by induction or unfold their definitions. */
static Theorem normalized_build(void*data){
 View*c=data;DefinitionState*s=c->s;
 Theorem size=list_equation(s,"list-length-normalized",X,Y),normal=list_equation(s,"to-list-idempotent",X,Y);
 FolFold folds[9];folds_begin(c,folds);
 Symbol b=context.Bvar0,n=unary(boolean.P0,b),word=unary(boolean.P1,b),params=ctx_lift(Y),
  base=unary(boolean.P0,params),yes=unary(boolean.P1,unary(boolean.P1,params)),no=unary(boolean.P0,unary(boolean.P1,params)),
  bit=eq_value(term(c->at,ctx_lift(word),term(c->rev,ctx_lift(n),unary(boolean.P0,b))),boolean.True),
  body=term(c->rec,term(boolean.Pair,base,n),term(c->step,ite(bit,ctx_lift(yes),ctx_lift(no)),unary(boolean.P1,b)));
 Theorem equal=fol_object_congruence(under(boolean.True,proof_congruence(boolean.Pair,size,normal)),body);
 Theorem result=chain(opened(c->op,unary(c->norm,X),Y),exact(logic_close(equal)));
 FolFold raw;fol_unfold_begin(&raw,c->op);
 result=chain(result,proof_symm(opened(c->op,X,Y)));
 result=chain(fol_equal(c->lhs,get_thm(result)->out),result);
 result=chain(result,fol_equal(get_thm(result)->f,c->rhs));
 fol_fold_end(&raw);
 fol_operators_end(folds,9);return result;
}
Theorem four_color_mask_program_normalized(DefinitionState*s){
 View c=setup(s);fol_prove_unary(c.norm);
 c.lhs=term(c.op,unary(c.norm,X),Y);c.rhs=term(c.op,X,Y);
 return lemma_require("four-color.mask-program-normalized.v1",(ThmBody){c.lhs,c.rhs,X,Y},normalized_build,&c);
}
static Symbol decomposed(View*c){
 Symbol head=term(c->at,unary(c->norm,X),boolean.False),params=unary(boolean.P1,Y),
  selected=ite(eq_value(head,boolean.True),unary(boolean.P1,params),unary(boolean.P0,params)),
  tail=term(c->op,unary(c->tail,X),Y);
 return ite(eq_value(unary(c->len,X),boolean.False),unary(boolean.P0,Y),term(c->step,selected,tail));
}
static Theorem selected(Theorem condition,Symbol test,Symbol yes,Symbol no,bool positive){
 Symbol g=get_thm(condition)->x,p=get_thm(condition)->y;
 /* Selection needs only rounded truth, even when the guard itself is not a
  * rounded proposition. Here test is an equality, hence is rounded. */
 Theorem t=chain(ite_same_then(p,positive?yes:no,positive?no:yes,positive?yes:no),ite_diagonal(p,positive?yes:no));
 Theorem rule=proof_equation(eq_conditional_intro(p,ite(p,positive?yes:no,positive?no:yes),positive?yes:no,t));
 Theorem result=use(rule,fol_rewrite(condition,logic_proposition(p)));
 if(!positive)result=qchain(under(g,proof_symm(ite_swap(test,no,yes))),result);
 return result;
}
static Theorem decomposition_build(void*data){
 View*c=data;DefinitionState*s=c->s;Theorem normal=four_color_mask_program_normalized(s),cons=four_color_mask_program_cons(s);
 (void)list_truth(s,"list-nonempty-decomposition",X,Y);
 Theorem zero=opened(c->op,boolean.False,Y);zero=chain(zero,four_color_recursion_at_empty(s,get_thm(zero)->f));
 FolFold folds[9];folds_begin(c,folds);
 Symbol e=eq_value(unary(c->len,X),boolean.False),head=term(c->at,unary(c->norm,X),boolean.False),tail=unary(c->tail,X),rhs=decomposed(c);
 ThmBody branches=view(view(rhs,conditional.Ite).y,boolean.Pair);Theorem answers[2];
 for(unsigned side=0;side<2;++side){
  bool empty=side==0;Symbol g=both(boolean.True,empty?e:unary(boolean.Not,e));Theorem fact=logic_and_right(logic_assume(g));
  Theorem word=empty?list_empty_from_length(s,X,fact):logic_and_right(use(list_truth(s,"list-nonempty-decomposition",X,Y),fact));
  Theorem result=qchain(under(g,proof_symm(normal)),fol_object_congruence(word,term(c->op,context.Bvar0,ctx_lift(Y))));
  result=qchain(result,under(g,empty?zero:proof_equation(proof_template_instantiate(cons,term(boolean.Pair,head,tail),Y))));
  result=qchain(result,logic_eq_symmetry(selected(fact,e,branches.x,branches.y,empty)));
  answers[side]=fol_align_conclusion(result,eq_value(term(c->op,X,Y),rhs));
 }
 Theorem cases=logic_from_truth(boolean.True,proof_symm(bool_or_complement(e)));
 Theorem result=exact(logic_close(logic_or_cases(cases,answers[0],answers[1])));
 fol_operators_end(folds,9);return result;
}
Theorem four_color_mask_program_decomposition(DefinitionState*s){
 View c=setup(s);fol_prove_unary(c.norm);fol_prove_unary(c.len);fol_prove_unary(c.tail);
 return lemma_require("four-color.mask-program-decomposition.v1",
 (ThmBody){term(c.op,X,Y),decomposed(&c),X,Y},decomposition_build,&c);
}
static Theorem empty_tail_build(void*data){
 View*c=data;DefinitionState*s=c->s;Theorem norm=four_color_mask_program_normalized(s),tailnorm=list_equation(s,"list-tail-normalized",X,Y),tailzero=list_equation(s,"list-tail-empty",X,Y);
 FolFold folds[9];folds_begin(c,folds);
 Symbol g=eq_value(unary(c->len,X),boolean.False);
 Theorem empty=list_empty_from_length(s,X,logic_assume(g));
 Theorem left=qchain(under(g,proof_symm(tailnorm)),fol_object_congruence(empty,unary(c->tail,context.Bvar0)));
 left=qchain(left,under(g,tailzero));
 left=fol_object_congruence(left,term(c->op,context.Bvar0,ctx_lift(Y)));
 Theorem right=qchain(under(g,proof_symm(norm)),fol_object_congruence(empty,term(c->op,context.Bvar0,ctx_lift(Y))));
 Theorem result=qchain(left,logic_eq_symmetry(right));
 result=fol_align_conclusion(result,eq_value(term(c->op,unary(c->tail,X),Y),term(c->op,X,Y)));
 result=proof_equation(result);
 fol_operators_end(folds,9);return result;
}
Theorem four_color_mask_program_empty_tail(DefinitionState*s){
 View c=setup(s);fol_prove_unary(c.norm);fol_prove_unary(c.len);fol_prove_unary(c.tail);
 Symbol p=term(boolean.Impl,eq_value(unary(c.len,X),boolean.False),eq_value(term(c.op,unary(c.tail,X),Y),term(c.op,X,Y)));
 return lemma_require("four-color.mask-program-empty-tail.v1",(ThmBody){boolean.True,p,X,Y},empty_tail_build,&c);
}
