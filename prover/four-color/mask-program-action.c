/* The compiler/semantics theorem is one structural list induction. Its
 * hypothesis quantifies over masks, since a transition can consume the tail. */
#include "internal.h"
#include "mask-program.h"
#include "definitions/four-color/masks.h"
#include "definitions/four-color/matching-code.h"
#include "definitions/four-color/flips.h"
#include "definitions/four-color/color-bits.h"
#include "definitions/lists.h"
#include "definitions/functions.h"
#include "definitions/set-theory.h"
#include "prover/lists/theorems.h"
#include "prover/core/lemma-store.h"
#include "prover/core/profile.h"

typedef struct {
 DefinitionState*s;unsigned d,p;Symbol op,action,run,normal,cons,tail;
 Theorem empty,cons_law,emit,advance,action_empty,action_cons,normal_run,normal_action;
} Request;
static Theorem chain(Theorem a,Theorem b){if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));return proof_trans(a,b);}
static Theorem exact(Theorem t){t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem qchain(Theorem a,Theorem b){ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));return logic_eq_transitive(a,b);}
static Theorem use(Theorem law,Theorem fact){law=proof_equation(law);ThmBody h=view(get_thm(law)->f,boolean.Impl);return logic_apply(logic_from_truth(get_thm(fact)->x,law),fol_align_conclusion(fact,h.x));}
static Theorem instance(Theorem t,Symbol x,Symbol y){return proof_equation(proof_template_instantiate(t,x,y));}
static Symbol claim(Request*r,Symbol word,Symbol mask){return eq_value(term(r->run,word,unary(r->op,mask)),term(r->action,word,mask));}
static Symbol all_masks(Request*r,Symbol word){return unary(quantifiers.All,claim(r,ctx_lift(word),context.Bvar0));}
/* The existing action challenge is a conjunction of the eighteen proved
 * laws. Extract its actual equality; metadata alone supplies no evidence. */
static Theorem action_law(Request*r,bool cons){
 const DefinitionChallenge*c=four_color_finitary_challenge(cons?"color-mask-action-cons":"color-mask-action-empty");
 Theorem all=require_four_color_finitary_theorem(r->s,c);
 all=chain(all,opened(definition_require(r->s,&c->recipe),X,Y));
 unsigned wanted=0,index=0;
 for(unsigned d=1;d<4;++d)for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b){
  unsigned p=(a<<2)|(b<<4)|((6-a-b)<<6);if(d==r->d&&p==r->p)wanted=index;++index;
 }
 all=logic_from_truth(boolean.True,all);
 for(unsigned i=18;i>wanted+1;--i)all=logic_and_left(all);
 return exact(logic_close(logic_and_right(all)));
}
static Theorem empty_case(Request*r,Symbol mask){
 Theorem left=instance(r->empty,X,unary(r->op,mask)),right=instance(r->action_empty,X,mask);
 return under(boolean.True,chain(left,proof_symm(right)));
}
static Theorem cons_case(Request*r,Symbol head,Symbol tail,Symbol mask,Theorem ih){
 Symbol guard=get_thm(ih)->x,program=unary(r->op,mask),word=term(r->cons,head,tail);
 Theorem emit=instance(r->emit,mask,head),advance=instance(r->advance,mask,head);
 ThmBody select=view(get_thm(advance)->f,conditional.Ite),branches=view(select.y,boolean.Pair);
 Theorem rest=proof_congruence(r->run,proof_refl(tail),advance);
 rest=chain(rest,fol_ite_argument(r->run,select.x,branches.x,branches.y,tail,true));
 Theorem left=instance(r->cons_law,term(boolean.Pair,head,tail),program);
 left=chain(left,proof_congruence(r->cons,emit,rest));
 Theorem old=fol_all_eliminate(ih,mask),next=fol_all_eliminate(ih,unary(r->tail,mask));
 old=fol_align_conclusion(old,claim(r,tail,mask));next=fol_align_conclusion(next,claim(r,tail,unary(r->tail,mask)));
 Theorem equal=logic_eq_congruence(boolean.Pair,next,old);
 equal=logic_eq_argument(conditional.Ite,equal,select.x,true);
 equal=fol_object_congruence(equal,term(r->cons,ctx_lift(get_thm(emit)->f),context.Bvar0));
 Theorem result=qchain(under(guard,left),equal);
 result=qchain(result,under(guard,proof_symm(instance(r->action_cons,term(boolean.Pair,head,tail),mask))));
 return fol_align_conclusion(result,claim(r,word,mask));
}
PROFILE_STATIC_PROOF(action_build,(void*data),(data)){
 Request*r=data;DefinitionState*s=r->s;
 r->empty=four_color_program_empty(s);r->cons_law=four_color_program_cons(s);
 r->emit=four_color_mask_program_emit(s,r->d,r->p);r->advance=four_color_mask_program_advance(s,r->d,r->p);
 r->action_empty=action_law(r,false);r->action_cons=action_law(r,true);
 r->normal_run=four_color_program_normalized(s);r->normal_action=four_color_mask_action_normalized(s,r->d,r->p);
 (void)list_truth(s,"list-structural-induction",X,Y);
 FolOperator ops[]={{r->op,0,1},{r->action,0,2},{r->run,0,2},{r->normal,0,1},{r->cons,0,2},{r->tail,0,1},
  {require_list_length(s),0,1},{require_graph_apply(s),0,2},{require_color_program_emit(s),0,2},{require_color_program_advance(s),0,2},
  {define_four_color_relabel(s,r->p),0,1},{require_four_color_xor(s),0,2}};
 FolFold folds[12];fol_operators_begin(folds,12,ops);
 Symbol predicate=all_masks(r,context.Bvar0);
 Theorem induction=list_truth(s,"list-structural-induction",predicate,predicate);
 ThmBody rule=view(get_thm(induction)->f,boolean.Impl),premise=view(rule.x,boolean.And);
 Symbol base=all_masks(r,boolean.False),mask=fol_witness(base,false);
 Theorem zero=fol_all_intro(base,empty_case(r,mask));
 Theorem base_eval=chain(ite_round_definition(ctx_let(boolean.False,predicate)),fol_evaluate(boolean.False,predicate));
 zero=fol_align_conclusion(fol_rewrite_reverse(zero,base_eval),premise.x);
 Symbol step=fol_witness(premise.y,false);Theorem step_eval=fol_evaluate(step,fol_body(premise.y,false));
 ThmBody implication=view(get_thm(step_eval)->f,boolean.Impl);
 Symbol head=unary(boolean.P0,step),tail=unary(r->normal,unary(boolean.P1,step)),
  word=term(r->cons,head,unary(boolean.P1,step)),output=all_masks(r,word),query=fol_witness(output,false);
 Theorem previous=fol_align_conclusion(logic_assume(implication.x),all_masks(r,tail));
 Theorem next=cons_case(r,head,tail,query,previous);
 Theorem normalized=list_equation(s,"list-cons-normalized",head,unary(boolean.P1,step));
 next=qchain(under(implication.x,proof_congruence(r->run,proof_symm(normalized),proof_refl(unary(r->op,query)))),next);
 next=qchain(next,under(implication.x,proof_congruence(r->action,normalized,proof_refl(query))));
 Theorem all=fol_align_conclusion(fol_all_intro(output,next),implication.y);
 all=fol_all_intro(premise.y,logic_from_truth(boolean.True,proof_equation(all)));
 Theorem result=use(induction,bool_implications_conjoin(zero,all));
 result=fol_all_eliminate(result,X);result=fol_all_eliminate(result,Y);
 result=qchain(under(boolean.True,proof_symm(instance(r->normal_run,X,unary(r->op,Y)))),result);
 result=qchain(result,under(boolean.True,r->normal_action));
 result=exact(logic_close(result));fol_operators_end(folds,12);return result;
}
Theorem four_color_mask_program_action(DefinitionState*s,unsigned d,unsigned p){
 Request r={.s=s,.d=d,.p=p,.op=require_color_mask_program(s,d,p),.action=define_color_mask_action(s,d,p),
  .run=require_color_program_run(s),.normal=require_to_list(s),.cons=require_list_cons(s),.tail=require_list_tail(s)};
 fol_prove_unary(r.op);fol_prove_unary(r.normal);fol_prove_unary(r.tail);
 char key[96];snprintf(key,sizeof(key),"four-color.mask-program-action.%u.%u.v1",d,p);
 return lemma_require(key,(ThmBody){term(r.run,X,unary(r.op,Y)),term(r.action,X,Y),X,Y},action_build,&r);
}
Theorem four_color_mask_program_actions(DefinitionState*s){
 Theorem result=proof_refl(boolean.True);
 for(unsigned d=1;d<4;++d)for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b){unsigned p=(a<<2)|(b<<4)|((6-a-b)<<6);
  Theorem t=proof_equation(eq_introduce(four_color_mask_program_action(s,d,p)));
  result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,result),logic_from_truth(boolean.True,t)));
 }return result;
}
