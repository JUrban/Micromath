/* Semantic trace counters: shared algebra/fold laws before specializing the
 * native count rows. No concrete trace or tick list is unfolded here. */
#include "internal.h"
#include "counted-trace.h"
#include "color-bits.h"
#include "structural-laws.h"
#include "definitions/four-color/masks.h"
#include "definitions/four-color/color-bits.h"
#include "definitions/lists.h"
#include "definitions/functions.h"
#include "definitions/auxiliary.h"
#include "definitions/set-theory.h"
#include "prover/lists/theorems.h"
#include "prover/arithmetic/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/algebra.h"
#include "prover/core/lemma-store.h"
#include "prover/core/profile.h"
#include "prover/logic/boolean-prover.h"

static Symbol neg(Symbol x){return unary(boolean.Not,x);}
static Theorem chain(Theorem a,Theorem b){if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));return proof_trans(a,b);}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem exact(Theorem t){t=proof_equation(t);ThmBody h=view(get_thm(t)->f,equality_axioms.Eq);return eq_eliminate(proof_as_application(t,equality_axioms.Eq,h.x,h.y));}
static Theorem qchain(Theorem a,Theorem b){ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));return logic_eq_transitive(a,b);}
static Theorem use(Theorem law,Theorem fact){law=proof_equation(law);ThmBody h=view(get_thm(law)->f,boolean.Impl);return logic_apply(logic_from_truth(get_thm(fact)->x,law),fol_align_conclusion(fact,h.x));}
static Theorem instance(Theorem t,Symbol x,Symbol y){return proof_equation(proof_template_instantiate(t,x,y));}
static Theorem external(DefinitionState*s,const DefinitionChallenge*c,Theorem(*get)(DefinitionState*,const DefinitionChallenge*),Symbol a,Symbol b){
 Theorem t=get(s,c);t=chain(t,opened(definition_require(s,&c->recipe),X,Y));return instance(t,a,b);
}
static Theorem setlaw(DefinitionState*s,const char*n,Symbol a,Symbol b){return external(s,set_theory_challenge(n),require_set_theory_theorem,a,b);}
static Theorem arith(DefinitionState*s,const char*n,Symbol a,Symbol b){return external(s,arithmetic_challenge(n),require_arithmetic_theorem,a,b);}
static Theorem normal(DefinitionState*s,Symbol n,Theorem number){return use(arith(s,"to-nat-identity",n,Y),number);}
static Symbol prefix(DefinitionState*s,Symbol n,Symbol body){return term(require_color_xor_prefix(s),n,body);}
static Symbol shift(DefinitionState*s,Symbol body){return ctx_let(unary(require_successor(s),context.Bvar0),ctx_comp(body,ctx_keep(context.Tail)));}
static Theorem expose(DefinitionState*s,Symbol n,Symbol body,Theorem number){
 Theorem t=opened(require_color_xor_prefix(s),n,body);ThmBody call=view(get_thm(t)->f,require_natural_recursion(s));
 Symbol expression=term(call.f,term(boolean.Pair,boolean.False,context.Bvar0),ctx_comp(call.y,ctx_keep(context.Tail)));
 return qchain(under(get_thm(number)->x,t),fol_object_congruence(normal(s,n,number),expression));
}
static Theorem zero(DefinitionState*s,Symbol body){
 Theorem t=expose(s,boolean.False,body,logic_from_truth(boolean.True,setlaw(s,"nat-zero",X,Y)));
 ThmBody call=view(view(get_thm(t)->y,equality_axioms.Eq).y,require_natural_recursion(s));
 return chain(exact(logic_close(t)),exact(setlaw(s,"nat-recursion-zero",boolean.False,call.y)));
}
static Theorem step(DefinitionState*s,Symbol n,Symbol body,Theorem number){
 Symbol g=get_thm(number)->x,succ=require_successor(s),rec=require_natural_recursion(s),xo=require_four_color_xor(s);
 Theorem next=use(setlaw(s,"nat-successor",n,Y),number),t=expose(s,unary(succ,n),body,next);
 ThmBody call=view(view(get_thm(t)->y,equality_axioms.Eq).y,rec);
 Theorem law=use(setlaw(s,"nat-recursion-successor",term(boolean.Pair,boolean.False,n),call.y),number);
 Symbol old=term(rec,term(boolean.Pair,boolean.False,n),call.y);
 /* The recursion formula may store its predecessor as the defining
  * membership-recursion application. Close that single wrapper explicitly. */
 ThmBody end=view(view(get_thm(law)->y,equality_axioms.Eq).y,context.Let),arg=view(end.x,boolean.Pair);
 if(arg.y!=old){
  Theorem wrapped=opened(rec,term(boolean.Pair,boolean.False,n),call.y);
  wrapped=chain(wrapped,fol_equal(get_thm(wrapped)->f,arg.y));
  law=qchain(law,under(g,proof_symm(proof_congruence(context.Let,
    proof_congruence(boolean.Pair,proof_refl(n),wrapped),proof_refl(call.y)))));
 }
 law=qchain(law,under(g,fol_value(term(boolean.Pair,n,old),call.y)));
 law=qchain(law,logic_eq_argument(xo,logic_eq_symmetry(expose(s,n,body,number)),ctx_let(n,body),false));
 return qchain(t,law);
}
static Symbol head_statement(DefinitionState*s,Symbol n,Symbol body){return eq_value(prefix(s,unary(require_successor(s),n),body),term(require_four_color_xor(s),ctx_let(boolean.False,body),prefix(s,n,shift(s,body))));}
static DefinitionState*induction_state;
static Theorem head_step(Symbol n,Theorem number,Theorem previous){
 DefinitionState*s=induction_state;Symbol g=get_thm(number)->x,succ=require_successor(s),xo=require_four_color_xor(s),body=shift(s,Y),
  first=ctx_let(boolean.False,Y),old=prefix(s,n,body),last=ctx_let(unary(succ,n),Y);
 previous=fol_align_conclusion(previous,head_statement(s,n,Y));
 Theorem next=use(setlaw(s,"nat-successor",n,Y),number),left=step(s,unary(succ,n),Y,next);
 left=qchain(left,logic_eq_argument(xo,previous,last,false));
 left=qchain(left,under(g,instance(four_color_xor_associative(s),term(boolean.Pair,first,old),last)));
 Theorem right=step(s,n,body,number),value=fol_value(n,body);
 value=chain(value,fol_equal(get_thm(value)->f,last));
 right=qchain(right,under(g,proof_congruence(xo,proof_refl(old),value)));
 right=logic_eq_argument(xo,right,first,true);
 return fol_align_conclusion(qchain(left,logic_eq_symmetry(right)),head_statement(s,unary(succ,n),Y));
}
static void folds(DefinitionState*s,FolFold f[6]){
 for(unsigned c=0;c<4;++c)fol_prove_constant(four_color_digit(s,c));
 FolOperator ops[]={{require_four_color_xor(s),0,2},{require_to_four_color(s),0,1},{require_successor(s),0,1},{require_natural(s),0,1}};
 fol_operators_begin(f,4,ops);fol_fold_function_data_begin(f+4,require_natural_recursion(s));fol_fold_function_data_begin(f+5,require_color_xor_prefix(s));
}
static Theorem zero_build(void*data){DefinitionState*s=data;FolFold f[6];folds(s,f);Theorem t=zero(s,Y);fol_operators_end(f,6);return t;}
Theorem four_color_xor_prefix_zero(DefinitionState*s){return lemma_require("four-color.xor-prefix-zero.v1",(ThmBody){prefix(s,boolean.False,Y),boolean.False,X,Y},zero_build,s);}
PROFILE_STATIC_PROOF(head_build,(void*data),(data)){
 DefinitionState*s=data;Theorem commute=four_color_xor_commutative(s),neutral=four_color_xor_zero(s);(void)four_color_xor_associative(s);
 FolFold f[6];folds(s,f);Symbol first=ctx_let(boolean.False,Y),body=shift(s,Y),xo=require_four_color_xor(s);
 Theorem left=step(s,boolean.False,Y,logic_from_truth(boolean.True,setlaw(s,"nat-zero",X,Y)));
 left=qchain(left,under(boolean.True,proof_congruence(xo,zero(s,Y),proof_refl(first))));
 left=qchain(left,under(boolean.True,instance(commute,boolean.False,first)));
 left=qchain(left,under(boolean.True,instance(neutral,first,Y)));
 Theorem right=chain(proof_congruence(xo,proof_refl(first),zero(s,body)),instance(neutral,first,Y));
 Theorem base=logic_close(qchain(left,under(boolean.True,proof_symm(right))));
 Symbol predicate=head_statement(s,context.Bvar0,ctx_comp(Y,ctx_keep(context.Tail)));
 DefinitionState*saved=induction_state;induction_state=s;
 Theorem all=arithmetic_natural_induction(s,predicate,proof_equation(base),head_step,require_to_nat(s));induction_state=saved;
 Theorem result=fol_all_eliminate(logic_from_truth(boolean.True,all),X);
 result=logic_close(fol_align_conclusion(result,term(boolean.Impl,unary(require_natural(s),X),head_statement(s,X,Y))));
 fol_operators_end(f,6);return result;
}
Theorem four_color_xor_prefix_head(DefinitionState*s){
 fol_prove_unary(require_natural(s));fol_prove_unary(require_successor(s));
 Symbol statement=term(boolean.Impl,unary(require_natural(s),X),head_statement(s,X,Y));
 return lemma_require("four-color.xor-prefix-head.v1",(ThmBody){boolean.True,statement,X,Y},head_build,s);
}

static Symbol agreement(DefinitionState*s,Symbol n,Symbol a,Symbol b){
 Symbol w=context.Bvar0,keep=ctx_keep(context.Tail);
 return term(quantifiers.AllImpl,set_in(w,ctx_lift(unary(require_to_nat(s),n))),
  eq_value(ctx_let(w,ctx_comp(a,keep)),ctx_let(w,ctx_comp(b,keep))));
}
static Theorem congruence_build(void*data){
 DefinitionState*s=data;Symbol a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),rows=agreement(s,X,a,b),xo=require_four_color_xor(s),rec=require_natural_recursion(s);
 Theorem law=arith(s,"nat-recursion-congruence",term(boolean.Pair,boolean.False,X),Y);
 FolFold f[6];folds(s,f);
 Theorem left=opened(require_color_xor_prefix(s),X,a),right=opened(require_color_xor_prefix(s),X,b);
 ThmBody l=view(get_thm(left)->f,rec),r=view(get_thm(right)->f,rec);
 law=arith(s,"nat-recursion-congruence",term(boolean.Pair,boolean.False,X),term(boolean.Pair,l.y,r.y));
 Symbol all=view(get_thm(law)->f,boolean.Impl).x,w=fol_witness(all,false),k=unary(boolean.P0,w),v=unary(boolean.P1,w);
 ThmBody item=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);Symbol g=both(rows,item.x);
 Theorem equal=fol_all_eliminate(logic_extract(g,rows),k);equal=fol_apply_bounded(equal,logic_extract(g,item.x),NULL);
 equal=logic_eq_argument(xo,equal,v,true);
 Theorem lv=fol_value(term(boolean.Pair,k,v),l.y),rv=fol_value(term(boolean.Pair,k,v),r.y);
 equal=fol_align_conclusion(equal,eq_value(get_thm(lv)->f,get_thm(rv)->f));
 equal=qchain(under(g,lv),equal);equal=qchain(equal,under(g,proof_symm(rv)));equal=fol_align_conclusion(equal,item.y);
 Theorem result=use(law,fol_all_intro(all,logic_curry(equal)));
 result=qchain(under(rows,left),result);result=qchain(result,under(rows,proof_symm(right)));
 fol_operators_end(f,6);return proof_equation(result);
}
static Theorem congruence(DefinitionState*s,Symbol n,Symbol a,Symbol b){
 Symbol pair=term(boolean.Pair,a,b),f=unary(boolean.P0,Y),h=unary(boolean.P1,Y),statement=term(boolean.Impl,agreement(s,X,f,h),eq_value(prefix(s,X,f),prefix(s,X,h)));
 Theorem t=lemma_require("four-color.xor-prefix-congruence.v1",(ThmBody){boolean.True,statement,X,Y},congruence_build,s);
 return instance(t,n,pair);
}
static Symbol word_body(DefinitionState*s,Symbol word){return term(require_graph_apply(s),ctx_lift(unary(require_to_list(s),word)),context.Bvar0);}
static Theorem trace_view_build(void*data){
 DefinitionState*s=data;Symbol n=unary(require_list_length(s),X),body=word_body(s,X);
 Theorem number=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",X,Y));
 FolFold f[6];folds(s,f);
 Theorem t=exact(logic_close(expose(s,n,body,number)));
 Theorem result=chain(opened(require_color_trace_xor(s),X,X),proof_symm(t));
 fol_operators_end(f,6);return result;
}
static Theorem trace_view(DefinitionState*s,Symbol word){
 Symbol op=require_color_trace_xor(s),len=require_list_length(s),normal=require_to_list(s);fol_prove_unary(op);fol_prove_unary(len);fol_prove_unary(normal);
 Theorem t=lemma_require("four-color.trace-xor-prefix-view.v1",(ThmBody){op,prefix(s,unary(len,X),word_body(s,X)),X,Y},trace_view_build,s);
 t=instance(t,word,word);
 FolFold raw;fol_unfold_begin(&raw,op);
 t=chain(fol_equal(unary(op,word),get_thm(t)->out),t);
 t=chain(t,fol_equal(get_thm(t)->f,prefix(s,unary(len,word),word_body(s,word))));fol_fold_end(&raw);return t;
}
static Theorem trace_empty_build(void*data){DefinitionState*s=data;Theorem t=opened(require_color_trace_xor(s),boolean.False,boolean.False);return chain(t,four_color_recursion_at_empty(s,get_thm(t)->f));}
Theorem four_color_trace_xor_empty(DefinitionState*s){return lemma_require("four-color.trace-xor-empty.v1",(ThmBody){unary(require_color_trace_xor(s),boolean.False),boolean.False,X,Y},trace_empty_build,s);}
PROFILE_STATIC_PROOF(trace_cons_build,(void*data),(data)){
 DefinitionState*s=data;Symbol cons=require_list_cons(s),len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s),xo=require_four_color_xor(s),
  succ=require_successor(s),next=require_natural_successor(s),word=term(cons,X,Y),n=unary(len,Y),body=word_body(s,word),rest=word_body(s,Y),sh=shift(s,body);
 Theorem number=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",Y,Y));
 Theorem first=use(instance(four_color_xor_prefix_head(s),n,body),number),agreeLaw=congruence(s,n,sh,rest),right=trace_view(s,Y);
 FolFold f[6];folds(s,f);FolOperator ops[]={{len,0,1},{norm,0,1},{at,0,2},{cons,0,2}};FolFold list[4];fol_operators_begin(list,4,ops);
 Theorem size=list_equation(s,"list-cons-length",X,Y);
 Theorem sn=chain(opened(next,n,n),proof_diagonal_congruence(succ,exact(logic_close(normal(s,n,number)))));size=chain(size,sn);
 Theorem t=chain(trace_view(s,word),proof_congruence(require_color_xor_prefix(s),size,proof_refl(body)));
 t=chain(t,exact(logic_close(first)));
 Theorem valid=logic_from_truth(boolean.True,list_truth(s,"list-cons-valid",X,Y));
 Theorem normalized=exact(logic_close(use(list_truth(s,"to-list-identity",word,Y),valid)));
 Theorem access=chain(proof_congruence(at,normalized,proof_refl(boolean.False)),list_equation(s,"list-cons-head",X,Y));
 Theorem head=chain(fol_value(boolean.False,body),access);
 Symbol all=view(get_thm(agreeLaw)->f,boolean.Impl).x,k=fol_witness(all,false);
 ThmBody item=view(get_thm(fol_evaluate(k,fol_body(all,false)))->f,boolean.Impl);Symbol g=both(boolean.True,item.x),sk=unary(succ,k);
 Theorem bound=fol_rewrite(logic_and_right(logic_assume(g)),proof_congruence(sets.In,proof_refl(k),exact(logic_close(normal(s,n,number)))));
 Theorem value=qchain(under(g,proof_congruence(at,normalized,proof_refl(sk))),use(list_truth(s,"list-cons-tail-value",term(boolean.Pair,X,Y),k),bound));
 Theorem av=fol_value(k,sh),bv=fol_value(k,rest);value=fol_align_conclusion(value,eq_value(get_thm(av)->f,get_thm(bv)->f));
 value=qchain(under(g,av),value);value=qchain(value,under(g,proof_symm(bv)));value=fol_align_conclusion(value,item.y);
 Theorem agreementProof=fol_all_intro(all,logic_curry(value));
 Theorem same=exact(logic_close(use(agreeLaw,agreementProof)));same=chain(same,proof_symm(right));
 t=chain(t,proof_congruence(xo,head,same));
 fol_operators_end(list,4);fol_operators_end(f,6);return t;
}
Theorem four_color_trace_xor_cons(DefinitionState*s){
 Symbol op=require_color_trace_xor(s);fol_prove_unary(op);
 return lemma_require("four-color.trace-xor-cons.v1",(ThmBody){unary(op,term(require_list_cons(s),X,Y)),term(require_four_color_xor(s),X,unary(op,Y)),X,Y},trace_cons_build,s);
}

static Symbol closed_statement(DefinitionState*s,Symbol n,Symbol body){Symbol f=prefix(s,n,body);return eq_value(unary(require_to_four_color(s),f),f);}
static Theorem closed_step(Symbol n,Theorem number,Theorem previous){
 (void)previous;DefinitionState*s=induction_state;Symbol g=get_thm(number)->x,succ=require_successor(s),norm=require_to_four_color(s);
 Theorem tail=step(s,n,Y,number),t=fol_object_congruence(tail,unary(norm,context.Bvar0));
 Symbol old=prefix(s,n,Y),last=ctx_let(n,Y);
 t=qchain(t,under(g,instance(four_color_xor_clamp(s),old,last)));
 t=qchain(t,logic_eq_symmetry(tail));
 return fol_align_conclusion(t,closed_statement(s,unary(succ,n),Y));
}
static Theorem prefix_closed_build(void*data){
 DefinitionState*s=data;Theorem clamp=four_color_clamp_digit(s,0);(void)four_color_xor_clamp(s);
 FolFold f[6];folds(s,f);Theorem z=zero(s,Y),base=chain(proof_diagonal_congruence(require_to_four_color(s),z),clamp);base=chain(base,proof_symm(z));
 Symbol predicate=closed_statement(s,context.Bvar0,ctx_comp(Y,ctx_keep(context.Tail)));
 DefinitionState*saved=induction_state;induction_state=s;
 Theorem all=arithmetic_natural_induction(s,predicate,proof_equation(eq_introduce(base)),closed_step,require_to_nat(s));induction_state=saved;
 Symbol statement=term(boolean.Impl,unary(require_natural(s),X),closed_statement(s,X,Y));
 Theorem t=logic_close(fol_align_conclusion(fol_all_eliminate(logic_from_truth(boolean.True,all),X),statement));
 fol_operators_end(f,6);return t;
}
static Theorem prefix_closed(DefinitionState*s){
 fol_prove_unary(require_natural(s));fol_prove_unary(require_to_four_color(s));
 Symbol statement=term(boolean.Impl,unary(require_natural(s),X),closed_statement(s,X,Y));
 return lemma_require("four-color.xor-prefix-closed.v1",(ThmBody){boolean.True,statement,X,Y},prefix_closed_build,s);
}
static Theorem trace_closed_build(void*data){
 DefinitionState*s=data;Symbol len=require_list_length(s),n=unary(len,X),p=word_body(s,X),norm=require_to_four_color(s);
 Theorem number=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",X,Y)),law=instance(prefix_closed(s),n,p);
 Theorem closed=exact(logic_close(use(law,number))),view=trace_view(s,X);
 return chain(chain(proof_diagonal_congruence(norm,view),closed),proof_symm(view));
}
Theorem four_color_trace_xor_closed(DefinitionState*s){
 Symbol op=require_color_trace_xor(s);fol_prove_unary(op);fol_prove_unary(require_to_four_color(s));
 return lemma_require("four-color.trace-xor-closed.v1",(ThmBody){unary(require_to_four_color(s),op),op,X,Y},trace_closed_build,s);
}

static Theorem active_selection(DefinitionState*s,Symbol word,Symbol color){
 Symbol count=require_color_active_count(s),card=require_nat_cardinality(s),select=require_select(s);
 Theorem definition=opened(count,word,color);
 ThmBody body=view(get_thm(definition)->f,card);
 ThmBody selection=*get_thm(theory_node(body.x).definition);
 /* An earlier proof can name the selection body. Keep the primitive select
    application visible for the generic list-filter law. */
 if(selection.f!=select){
  Theorem meaning=opened(selection.f,selection.x,selection.y);
  (void)view(get_thm(meaning)->f,select);
  definition=proof_trans(definition,proof_diagonal_congruence(card,meaning));
 }
 return definition;
}
static Theorem active_cons_build(void*data){
 DefinitionState*s=data;Symbol op=require_color_active_count(s),cons=require_list_cons(s),next=require_natural_successor(s),
  a=boolean.P0,l=boolean.P1,word=term(cons,a,l),predicate=neg(eq_value(context.Bvar0,ctx_lift(Y))),old=term(op,l,Y);
 Theorem t=list_equation(s,"list-filter-count-cons",X,predicate);
 FolOperator ops[]={{op,0,2},{cons,0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},
  {require_graph_apply(s),0,2},{require_select(s),2,2},{require_nat_cardinality(s),0,1},{next,0,1}};
 FolFold f[8];fol_operators_begin(f,8,ops);
 Theorem left=active_selection(s,word,Y),right=active_selection(s,l,Y);
 t=chain(left,t);
 Symbol target=ite(neg(eq_value(a,Y)),unary(next,old),old);
 Theorem expanded=ite_rewrite(proof_refl(neg(eq_value(a,Y))),proof_diagonal_congruence(next,right),right);
 t=chain(t,proof_symm(expanded));t=chain(t,fol_equal(get_thm(t)->f,target));
 fol_operators_end(f,8);return t;
}
Theorem four_color_active_count_cons(DefinitionState*s){
 Symbol op=require_color_active_count(s),a=boolean.P0,l=boolean.P1,old=term(op,l,Y);
 return lemma_require("four-color.active-count-cons.v1",(ThmBody){term(op,term(require_list_cons(s),a,l),Y),ite(neg(eq_value(a,Y)),unary(require_natural_successor(s),old),old),X,Y},active_cons_build,s);
}
static Theorem active_empty_build(void*data){
 DefinitionState*s=data;Symbol op=require_color_active_count(s),nc=require_nat_cardinality(s);
 Theorem card=external(s,cardinal_challenge("cardinality-empty"),require_cardinal_theorem,X,Y);
 card=exact(card);
 Theorem norm=exact(logic_close(use(arith(s,"to-nat-identity",boolean.False,Y),logic_from_truth(boolean.True,setlaw(s,"nat-zero",X,Y)))));
 FolOperator ops[]={{require_list_length(s),0,1},{require_select(s),2,2},{nc,0,1}};FolFold f[3];fol_operators_begin(f,3,ops);
 Theorem t=opened(op,boolean.False,Y);ThmBody sel=view(view(get_thm(t)->f,nc).x,require_select(s));
 Theorem z=chain(proof_congruence(require_select(s),list_equation(s,"list-length-empty",X,Y),proof_refl(sel.y)),set_select_empty(sel.y));
 t=chain(t,proof_diagonal_congruence(nc,z));t=chain(t,opened(nc,boolean.False,boolean.False));
 t=chain(t,proof_diagonal_congruence(require_to_nat(s),card));t=chain(t,norm);
 fol_operators_end(f,3);return t;
}
Theorem four_color_active_count_empty(DefinitionState*s){return lemma_require("four-color.active-count-empty.v1",(ThmBody){term(require_color_active_count(s),boolean.False,Y),boolean.False,X,Y},active_empty_build,s);}

/* The semantic body with its already-normalized trace exposed. This is used
 * only in shared proofs, never to re-evaluate a concrete compiler count state. */
static Symbol count_body(DefinitionState*s,Symbol trace,Symbol data){
 Symbol len=require_list_length(s),at=require_graph_apply(s),nc=require_nat_cardinality(s),
  direction=unary(boolean.P0,data),more=unary(boolean.P1,data),ticks=unary(boolean.P1,more),
  body=neg(eq_value(term(at,ctx_lift(trace),context.Bvar0),ctx_lift(direction))),
  active=unary(nc,set_select(unary(len,trace),body));
 return both(set_subset(unary(require_function_image(s),trace),require_nonzero_colors(s)),
  both(eq_value(unary(len,trace),unary(len,unary(boolean.P0,ticks))),
   both(eq_value(active,unary(len,unary(boolean.P1,ticks))),eq_value(unary(require_color_trace_xor(s),trace),unary(boolean.P0,more)))));
}
static Symbol zero_data(Symbol y){return term(boolean.Pair,unary(boolean.P0,y),term(boolean.Pair,unary(boolean.P0,unary(boolean.P1,y)),term(boolean.Pair,boolean.False,unary(boolean.P1,unary(boolean.P1,y)))));}
static Symbol zero_rest(DefinitionState*s,Symbol y){
 return both(eq_value(boolean.False,unary(require_list_length(s),unary(boolean.P1,unary(boolean.P1,y)))),eq_value(boolean.False,unary(boolean.P0,unary(boolean.P1,y))));
}
static Theorem count_empty_body(DefinitionState*s,Symbol data){
 Symbol image=require_function_image(s),len=require_list_length(s),nc=require_nat_cardinality(s),
  more=unary(boolean.P1,data),ticks=unary(boolean.P1,more),dir=unary(boolean.P0,data),
  predicate=neg(eq_value(term(require_graph_apply(s),ctx_lift(boolean.False),context.Bvar0),ctx_lift(dir)));
 Theorem im=opened(image,boolean.False,boolean.False);ThmBody imbody=view(get_thm(im)->f,sets.Image);im=chain(im,set_image_empty(imbody.y));
 Theorem support=chain(proof_congruence(sets.Subset,im,proof_refl(require_nonzero_colors(s))),proof_equation_symm(set_empty_subset(require_nonzero_colors(s))));
 Theorem length=list_equation(s,"list-length-empty",X,Y),active=chain(proof_congruence(require_select(s),length,proof_refl(predicate)),set_select_empty(predicate));
 active=proof_diagonal_congruence(nc,active);
 Theorem nc0=opened(nc,boolean.False,boolean.False),c0=exact(external(s,cardinal_challenge("cardinality-empty"),require_cardinal_theorem,X,Y));
 nc0=chain(nc0,proof_diagonal_congruence(require_to_nat(s),c0));
 nc0=chain(nc0,exact(logic_close(use(arith(s,"to-nat-identity",boolean.False,Y),logic_from_truth(boolean.True,setlaw(s,"nat-zero",X,Y))))));
 active=chain(active,nc0);
 Theorem size=proof_congruence(equality_axioms.Eq,length,proof_refl(unary(len,unary(boolean.P0,ticks)))),
  count=proof_congruence(equality_axioms.Eq,active,proof_refl(unary(len,unary(boolean.P1,ticks)))),
  xo=proof_congruence(equality_axioms.Eq,four_color_trace_xor_empty(s),proof_refl(unary(boolean.P0,more)));
 Theorem t=proof_congruence(boolean.And,support,proof_congruence(boolean.And,size,proof_congruence(boolean.And,count,xo)));
 Symbol result=view(get_thm(t)->f,boolean.And).y;return chain(t,boolean_equation(get_thm(t)->f,result,1,&result));
}
PROFILE_STATIC_PROOF(count_zero_length_build,(void*data),(data)){
 DefinitionState*s=data;Symbol op=require_color_counted_trace(s),len=require_list_length(s),norm=require_to_list(s),args=zero_data(Y),
  lhs=term(op,X,args),size=eq_value(unary(len,X),boolean.False),rest=zero_rest(s,Y),rhs=both(size,rest);
 /* Prepare all prerequisites before the local views. */
 (void)four_color_trace_xor_empty(s);(void)list_equation(s,"list-length-normalized",X,Y);
 (void)list_empty_from_length(s,X,logic_assume(size));
 Theorem empty=count_empty_body(s,args);
 Theorem eqzero=chain(proof_congruence(equality_axioms.Eq,proof_refl(boolean.False),list_equation(s,"list-length-empty",X,Y)),proof_equation_symm(eq_reflexive(boolean.False)));
 empty=chain(empty,proof_congruence(boolean.And,eqzero,proof_refl(rest)));empty=chain(empty,boolean_equation(get_thm(empty)->f,rest,1,&rest));
 FolOperator ops[]={{op,0,2},{len,0,1},{norm,0,1},{require_color_trace_xor(s),0,1},
  {require_nat_cardinality(s),0,1},{require_select(s),2,2},{require_graph_apply(s),0,2},{require_function_image(s),0,1}};
 FolFold f[8];fol_operators_begin(f,8,ops);
 Theorem d=opened(op,X,args);d=chain(d,fol_equal(get_thm(d)->f,count_body(s,unary(norm,X),args)));
 Symbol expression=count_body(s,context.Bvar0,ctx_lift(args));
 Theorem inSize=logic_and_left(logic_and_right(fol_rewrite(logic_assume(lhs),d)));
 inSize=fol_rewrite(inSize,proof_congruence(equality_axioms.Eq,list_equation(s,"list-length-normalized",X,Y),list_equation(s,"list-length-empty",X,Y)));
 Theorem change=fol_object_congruence(list_empty_from_length(s,X,inSize),expression);
 Theorem forward=fol_eq_rewrite_bounded(fol_rewrite(logic_assume(lhs),d),change,NULL);
 forward=fol_rewrite(forward,empty);
 forward=bool_implications_conjoin(inSize,fol_align_conclusion(forward,rest));
 change=fol_object_congruence(list_empty_from_length(s,X,logic_and_left(logic_assume(rhs))),expression);
 Theorem backward=fol_rewrite_reverse(logic_and_right(logic_assume(rhs)),empty);
 backward=fol_eq_rewrite_bounded(backward,logic_eq_symmetry(change),NULL);backward=fol_rewrite_reverse(backward,d);
 forward=fol_align_conclusion(fol_align_guard(forward,lhs),rhs);
 backward=fol_align_conclusion(fol_align_guard(backward,rhs),lhs);
 Theorem t=bool_implies_antisymm(forward,backward);fol_operators_end(f,8);return t;
}
Theorem four_color_count_zero_length(DefinitionState*s){
 Symbol op=require_color_counted_trace(s),len=require_list_length(s);fol_prove_unary(len);
 Symbol lhs=term(op,X,zero_data(Y)),rhs=both(eq_value(unary(len,X),boolean.False),zero_rest(s,Y));
 return lemma_require("four-color.count-zero-length.v1",(ThmBody){lhs,rhs,X,Y},count_zero_length_build,s);
}


typedef struct {DefinitionState*s;unsigned direction,x,form;ThmBody expected;} NativeCount;
static Theorem count_zero_native_build(void*data){
 NativeCount*r=data;DefinitionState*s=r->s;Symbol op=require_color_parameterized_count(s,r->direction,r->x),
  word=r->expected.x,ticks=r->expected.y,core=require_color_counted_trace(s),len=require_list_length(s);
 Theorem t=opened(op,word,ticks);ThmBody call=view(get_thm(t)->f,core),parts=view(call.y,boolean.Pair),more=view(parts.y,boolean.Pair),counts=view(more.y,boolean.Pair);
 Symbol params=term(boolean.Pair,parts.x,term(boolean.Pair,more.x,counts.y));
 Theorem law=instance(four_color_count_zero_length(s),word,params);
 FolOperator ops[]={{core,0,2},{len,0,1},{require_list_cons(s),0,2}};FolFold f[3];fol_operators_begin(f,3,ops);
 t=chain(t,law);
 Theorem active;
 if(r->form){
  Symbol n=unary(len,Y),succ=require_natural_successor(s);
  Theorem nz=four_color_structural_law(s,"eq-zero-successor",eq_value(boolean.False,unary(succ,X)),boolean.False);
  active=chain(proof_congruence(equality_axioms.Eq,proof_refl(boolean.False),list_equation(s,"list-cons-length",boolean.False,Y)),instance(nz,n,Y));
 }else active=chain(proof_congruence(equality_axioms.Eq,proof_refl(boolean.False),list_equation(s,"list-length-empty",X,Y)),proof_equation_symm(eq_reflexive(boolean.False)));
 Theorem digit=proof_refl(more.x);
 if(r->x>=2){digit=arithmetic_successor_one(s);if(r->x==3)digit=proof_diagonal_congruence(require_successor(s),digit);}
 Theorem xeq=chain(proof_congruence(equality_axioms.Eq,proof_refl(boolean.False),digit),four_color_digit_equal(s,0,r->x));
 Symbol size=eq_value(unary(len,word),boolean.False);
 t=chain(t,proof_congruence(boolean.And,proof_refl(size),proof_congruence(boolean.And,active,xeq)));
 Symbol result=(!r->form&&!r->x)?size:boolean.False;
 t=chain(t,boolean_equation(get_thm(t)->f,result,1,&size));
 t=chain(t,fol_equal(get_thm(t)->f,r->expected.out));
 fol_operators_end(f,3);return proof_as_application(proof_symm(t),r->expected.f,r->expected.x,r->expected.y);
}
Theorem four_color_count_zero_native(DefinitionState*s,unsigned d,unsigned x,unsigned form,ThmBody expected){
 theory_require(d>=1&&d<=3&&x<4&&form<2,"zero-length counter interface");char key[96];
 snprintf(key,sizeof(key),"four-color.count-zero-native.%u.%u.%u.v1",d,x,form);
 Theorem old=lemma_find(key,&expected);if(old)return old;
 NativeCount r={s,d,x,form,expected};return lemma_require(key,expected,count_zero_native_build,&r);
}
Theorem four_color_count_zero_ticks(DefinitionState*s){
 Theorem all=proof_refl(boolean.True);Symbol cons=require_list_cons(s),len=require_list_length(s);
 for(unsigned d=1;d<4;++d)for(unsigned x=0;x<4;++x)for(unsigned form=0;form<2;++form){
  Symbol word=boolean.P0,r=form?term(cons,boolean.False,Y):boolean.False,
   value=(!form&&!x)?eq_value(unary(len,word),boolean.False):boolean.False;
  Theorem t=four_color_count_zero_native(s,d,x,form,(ThmBody){value,require_color_parameterized_count(s,d,x),word,term(boolean.Pair,boolean.False,r)});
  t=proof_equation(eq_introduce(proof_equation_symm(t)));
  all=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,all),logic_from_truth(boolean.True,t)));
 }
 return all;
}

static Theorem trace_normalized_build(void*data){
 DefinitionState*s=data;Symbol op=require_color_trace_xor(s),rec=require_natural_recursion(s),normal=require_to_list(s),at=require_graph_apply(s),xo=require_four_color_xor(s);
 Theorem size=list_equation(s,"list-length-normalized",X,Y),norm=list_equation(s,"to-list-idempotent",X,Y);
 FolFold raw[3];fol_unfold_begin(raw,op);fol_unfold_begin(raw+1,require_list_length(s));fol_unfold_begin(raw+2,normal);
 Theorem left=opened(op,unary(normal,X),unary(normal,X)),right=opened(op,X,X);
 Symbol first=unary(boolean.P0,context.Bvar0),previous=unary(boolean.P1,context.Bvar0);
 Theorem body=proof_congruence(xo,proof_refl(previous),proof_congruence(at,proof_diagonal_congruence(context.Lift,norm),proof_refl(first)));
 left=chain(left,proof_congruence(rec,proof_congruence(boolean.Pair,proof_refl(boolean.False),size),body));
 Theorem result=chain(left,proof_symm(right));for(unsigned i=3;i-->0;)fol_fold_end(raw+i);return result;
}
Theorem four_color_trace_xor_normalized(DefinitionState*s){
 Symbol op=require_color_trace_xor(s);fol_prove_unary(op);fol_prove_unary(require_to_list(s));
 return lemma_require("four-color.trace-xor-normalized.v1",(ThmBody){unary(op,unary(require_to_list(s),X)),op,X,Y},trace_normalized_build,s);
}
static Symbol count_view_body(DefinitionState*s,Symbol word,Symbol data){
 Symbol len=require_list_length(s),parts=unary(boolean.P1,data),ticks=unary(boolean.P1,parts);
 return both(set_subset(unary(require_function_image(s),unary(require_to_list(s),word)),require_nonzero_colors(s)),
  both(eq_value(unary(len,word),unary(len,unary(boolean.P0,ticks))),
   both(eq_value(term(require_color_active_count(s),word,unary(boolean.P0,data)),unary(len,unary(boolean.P1,ticks))),
    eq_value(unary(require_color_trace_xor(s),word),unary(boolean.P0,parts)))));
}
static Theorem count_view_build(void*data){
 DefinitionState*s=data;Symbol op=require_color_counted_trace(s),normal=require_to_list(s),len=require_list_length(s),nc=require_nat_cardinality(s),
  d=unary(boolean.P0,Y),parts=unary(boolean.P1,Y),ticks=unary(boolean.P1,parts),trace=unary(normal,X),
  predicate=neg(eq_value(term(require_graph_apply(s),ctx_lift(trace),context.Bvar0),ctx_lift(d)));
 Theorem length=list_equation(s,"list-length-normalized",X,Y),xor=four_color_trace_xor_normalized(s),active=opened(require_color_active_count(s),X,d);
 active=chain(proof_diagonal_congruence(nc,proof_congruence(require_select(s),length,proof_refl(predicate))),proof_symm(active));
 Theorem components=proof_congruence(boolean.And,
  proof_congruence(equality_axioms.Eq,length,proof_refl(unary(len,unary(boolean.P0,ticks)))),
  proof_congruence(boolean.And,proof_congruence(equality_axioms.Eq,active,proof_refl(unary(len,unary(boolean.P1,ticks)))),
   proof_congruence(equality_axioms.Eq,xor,proof_refl(unary(boolean.P0,parts)))));
 Symbol support=set_subset(unary(require_function_image(s),trace),require_nonzero_colors(s));
 Theorem t=chain(opened(op,X,Y),proof_congruence(boolean.And,proof_refl(support),components));
 FolFold raw;fol_unfold_begin(&raw,len);t=chain(t,fol_equal(get_thm(t)->f,count_view_body(s,X,Y)));fol_fold_end(&raw);return t;
}
static Theorem count_view(DefinitionState*s,Symbol word,Symbol data){
 Symbol op=require_color_counted_trace(s);
 Theorem law=lemma_require("four-color.count-components.v1",(ThmBody){op,count_view_body(s,X,Y),X,Y},count_view_build,s);
 return instance(law,word,data);
}
static Theorem support_cons_build(void*data){
 DefinitionState*s=data;Symbol cons=require_list_cons(s),word=term(cons,X,Y),norm=require_to_list(s),image=require_function_image(s),nz=require_nonzero_colors(s),rest=unary(image,unary(norm,Y));
 Theorem normalized=exact(logic_close(use(list_truth(s,"to-list-identity",word,Y),logic_from_truth(boolean.True,list_truth(s,"list-cons-valid",X,Y)))));
 Theorem t=chain(proof_diagonal_congruence(image,normalized),list_cons_image(s,X,Y));
 t=chain(t,set_lattice_commutative(true,set_singleton(X),rest));
 t=proof_congruence(sets.Subset,t,proof_refl(nz));
 t=chain(t,set_insert_subset(rest,X,nz));
 return chain(t,proof_equation(proof_instantiate(boolean.commutative,set_subset(rest,nz),set_in(X,nz))));
}
Theorem four_color_trace_support_cons(DefinitionState*s){
 Symbol image=require_function_image(s),norm=require_to_list(s),nz=require_nonzero_colors(s),word=term(require_list_cons(s),X,Y);
 Symbol lhs=set_subset(unary(image,unary(norm,word)),nz),rhs=both(set_in(X,nz),set_subset(unary(image,unary(norm,Y)),nz));
 return lemma_require("four-color.trace-support-cons.v1",(ThmBody){lhs,rhs,X,Y},support_cons_build,s);
}

static Symbol cons_components(DefinitionState*s,Symbol pair,Symbol data){
 Symbol head=unary(boolean.P0,pair),tail=unary(boolean.P1,pair),parts=unary(boolean.P1,data),ticks=unary(boolean.P1,parts),
  len=require_list_length(s),next=require_natural_successor(s),active=term(require_color_active_count(s),tail,unary(boolean.P0,data));
 return both(set_in(head,require_nonzero_colors(s)),both(set_subset(unary(require_function_image(s),unary(require_to_list(s),tail)),require_nonzero_colors(s)),
  both(eq_value(unary(next,unary(len,tail)),unary(len,unary(boolean.P0,ticks))),
   both(eq_value(ite(neg(eq_value(head,unary(boolean.P0,data))),unary(next,active),active),unary(len,unary(boolean.P1,ticks))),
    eq_value(term(require_four_color_xor(s),head,unary(require_color_trace_xor(s),tail)),unary(boolean.P0,parts))))));
}
static Theorem count_cons_build(void*data){
 DefinitionState*s=data;Symbol a=boolean.P0,l=boolean.P1,word=term(require_list_cons(s),a,l),parts=unary(boolean.P1,Y),ticks=unary(boolean.P1,parts),
  len=require_list_length(s),direction=unary(boolean.P0,Y),active=require_color_active_count(s),xo=require_color_trace_xor(s);
 Theorem support=instance(four_color_trace_support_cons(s),a,l),size=list_equation(s,"list-cons-length",a,l),
  count=instance(four_color_active_count_cons(s),X,direction),xor=instance(four_color_trace_xor_cons(s),a,l);
 FolOperator ops[]={{require_color_counted_trace(s),0,2},{active,0,2},{xo,0,1},{require_to_list(s),0,1},{len,0,1},{require_function_image(s),0,1}};
 FolFold f[6];fol_operators_begin(f,6,ops);
 Theorem t=count_view(s,word,Y);
 Theorem tail=proof_congruence(boolean.And,proof_congruence(equality_axioms.Eq,size,proof_refl(unary(len,unary(boolean.P0,ticks)))),
  proof_congruence(boolean.And,proof_congruence(equality_axioms.Eq,count,proof_refl(unary(len,unary(boolean.P1,ticks)))),
   proof_congruence(equality_axioms.Eq,xor,proof_refl(unary(boolean.P0,parts)))));
 t=chain(t,proof_congruence(boolean.And,support,tail));
 ThmBody split=view(get_thm(t)->f,boolean.And),head=view(split.x,boolean.And);Symbol atoms[]={head.x,head.y,split.y};
 t=chain(t,boolean_equation(get_thm(t)->f,cons_components(s,X,Y),3,atoms));
 fol_operators_end(f,6);return t;
}
Theorem four_color_count_cons_components(DefinitionState*s){
 Symbol len=require_list_length(s),norm=require_to_list(s),image=require_function_image(s),xo=require_color_trace_xor(s);
 fol_prove_unary(len);fol_prove_unary(norm);fol_prove_unary(image);fol_prove_unary(xo);
 Symbol lhs=term(require_color_counted_trace(s),term(require_list_cons(s),boolean.P0,boolean.P1),Y),rhs=cons_components(s,X,Y);
 return lemma_require("four-color.count-cons-components.v1",(ThmBody){lhs,rhs,X,Y},count_cons_build,s);
}
static Theorem active_natural_build(void*data){
 DefinitionState*s=data;Symbol op=require_color_active_count(s);Theorem d=opened(op,X,Y);ThmBody card=view(get_thm(d)->f,require_nat_cardinality(s));
 Theorem fact=external(s,cardinal_challenge("nat-cardinality-natural"),require_cardinal_theorem,card.x,Y);
 return chain(fact,proof_diagonal_congruence(require_natural(s),proof_symm(d)));
}
static Theorem active_natural(DefinitionState*s,Symbol word,Symbol direction){
 Symbol op=require_color_active_count(s),nat=require_natural(s);fol_prove_unary(nat);
 Theorem t=lemma_require("four-color.active-count-natural.v1",(ThmBody){boolean.True,unary(nat,op),X,Y},active_natural_build,s);
 return instance(t,word,direction);
}

static Symbol raw_digit(DefinitionState*s,unsigned c){
 Symbol v=c?boolean.True:boolean.False;for(unsigned i=1;i<c;++i)v=unary(require_successor(s),v);return v;
}
static Theorem digit_view(DefinitionState*s,unsigned c){
 if(c<2)return proof_refl(raw_digit(s,c));
 Theorem t=arithmetic_successor_one(s);return c==2?t:proof_diagonal_congruence(require_successor(s),t);
}
static Theorem raw_digit_equal(DefinitionState*s,unsigned a,unsigned b){
 return chain(proof_congruence(equality_axioms.Eq,digit_view(s,a),digit_view(s,b)),four_color_digit_equal(s,a,b));
}
static Theorem raw_digit_member(DefinitionState*s,unsigned c){
 Symbol d=four_color_digit(s,c);Theorem t=chain(proof_congruence(sets.In,digit_view(s,c),proof_refl(require_nonzero_colors(s))),four_color_nonzero_membership(s,d));
 Theorem eq[3];for(unsigned i=0;i<3;++i)eq[i]=four_color_digit_equal(s,c,i+1);
 t=chain(t,proof_congruence(boolean.Or,eq[0],proof_congruence(boolean.Or,eq[1],eq[2])));
 return chain(t,bool_evaluate(get_thm(t)->f));
}
static Theorem cancel_natural_successors(DefinitionState*s,Symbol a,Symbol b,Theorem an,Theorem bn){
 Symbol next=require_natural_successor(s),norm=require_to_nat(s);
 Theorem t=four_color_structural_law(s,"eq-successors",eq_value(unary(next,X),unary(next,Y)),eq_value(unary(norm,X),unary(norm,Y)));
 t=instance(t,a,b);
 return chain(t,proof_congruence(equality_axioms.Eq,exact(logic_close(normal(s,a,an))),exact(logic_close(normal(s,b,bn)))));
}
static Theorem trace_target(DefinitionState*s,unsigned head,unsigned target,Symbol word){
 Symbol a=raw_digit(s,head),c=raw_digit(s,target),trace=unary(require_color_trace_xor(s),word),norm=require_to_four_color(s);
 Theorem closed=chain(proof_diagonal_congruence(norm,digit_view(s,target)),four_color_clamp_digit(s,target));closed=chain(closed,proof_symm(digit_view(s,target)));
 Theorem facts=bool_implications_conjoin(under(boolean.True,instance(four_color_trace_xor_closed(s),word,word)),under(boolean.True,closed));
 Theorem t=exact(logic_close(use(instance(four_color_xor_target(s),term(boolean.Pair,a,trace),c),facts)));
 Theorem value=chain(proof_congruence(require_four_color_xor(s),digit_view(s,head),digit_view(s,target)),four_color_xor_digit(s,head,target));
 value=chain(value,proof_symm(digit_view(s,head^target)));
 return chain(t,proof_congruence(equality_axioms.Eq,proof_refl(trace),value));
}
typedef struct {DefinitionState*s;unsigned d,x,c,active;} FixedCount;
static Symbol fixed_ticks(FixedCount*r){return term(boolean.Pair,term(require_list_cons(r->s),boolean.False,unary(boolean.P0,Y)),r->active?term(require_list_cons(r->s),boolean.False,unary(boolean.P1,Y)):boolean.False);}
static Symbol fixed_result(FixedCount*r){
 if(r->c!=r->d&&!r->active)return boolean.False;
 Symbol remaining=r->c==r->d?(r->active?term(require_list_cons(r->s),boolean.False,unary(boolean.P1,Y)):boolean.False):unary(boolean.P1,Y);
 return term(require_color_parameterized_count(r->s,r->d,r->x^r->c),X,term(boolean.Pair,unary(boolean.P0,Y),remaining));
}
static Theorem fixed_count_build(void*data){
 FixedCount*r=data;DefinitionState*s=r->s;Symbol op=require_color_parameterized_count(s,r->d,r->x),core=require_color_counted_trace(s),
  a=raw_digit(s,r->c),word=term(require_list_cons(s),a,X),ticks=fixed_ticks(r),len=require_list_length(s),
  next=require_natural_successor(s),n=unary(boolean.P0,Y),rr=unary(boolean.P1,Y),ac=term(require_color_active_count(s),X,raw_digit(s,r->d));
 Theorem t=opened(op,word,ticks);ThmBody body=view(get_thm(t)->f,core);
 t=chain(t,instance(four_color_count_cons_components(s),term(boolean.Pair,a,X),body.y));
 Theorem test=proof_diagonal_congruence(boolean.Not,raw_digit_equal(s,r->c,r->d));test=chain(test,bool_evaluate(get_thm(test)->f));
 Theorem choice=ite_rewrite(test,proof_refl(unary(next,ac)),proof_refl(ac));choice=chain(choice,r->c==r->d?ite_false(unary(next,ac),ac):ite_true(unary(next,ac),ac));
 Theorem rightSize=r->active?list_equation(s,"list-cons-length",boolean.False,rr):list_equation(s,"list-length-empty",X,Y);
 Theorem active=proof_congruence(equality_axioms.Eq,choice,rightSize);
 ThmBody conjunction=view(get_thm(t)->f,boolean.And),tail=view(conjunction.y,boolean.And),fields=view(tail.y,boolean.And),last=view(fields.y,boolean.And);
 if(r->c!=r->d&&!r->active){
  Theorem nz=four_color_structural_law(s,"eq-successor-zero",eq_value(unary(next,X),boolean.False),boolean.False);
  active=chain(active,instance(nz,ac,Y));
  Theorem replace=proof_congruence(boolean.And,proof_refl(conjunction.x),proof_congruence(boolean.And,proof_refl(tail.x),proof_congruence(boolean.And,proof_refl(fields.x),proof_congruence(boolean.And,active,proof_refl(last.y)))));
  t=chain(t,replace);Symbol atoms[]={conjunction.x,tail.x,fields.x,last.y};return chain(t,boolean_equation(get_thm(t)->f,boolean.False,4,atoms));
 }
 Theorem an=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",X,Y)),bn=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",n,Y));
 Theorem size=proof_congruence(equality_axioms.Eq,proof_refl(unary(next,unary(len,X))),list_equation(s,"list-cons-length",boolean.False,n));
 size=chain(size,cancel_natural_successors(s,unary(len,X),unary(len,n),an,bn));
 if(r->c!=r->d)active=chain(active,cancel_natural_successors(s,ac,unary(len,rr),logic_from_truth(boolean.True,active_natural(s,X,raw_digit(s,r->d))),logic_from_truth(boolean.True,list_truth(s,"list-length-natural",rr,Y))));
 else active=chain(active,proof_congruence(equality_axioms.Eq,proof_refl(ac),proof_symm(rightSize)));
 Theorem xor=trace_target(s,r->c,r->x,X),support=raw_digit_member(s,r->c);
 t=chain(t,proof_congruence(boolean.And,support,proof_congruence(boolean.And,proof_refl(tail.x),proof_congruence(boolean.And,size,proof_congruence(boolean.And,active,xor)))));
 Symbol result=fixed_result(r);ThmBody child=view(result,require_color_parameterized_count(s,r->d,r->x^r->c));
 Theorem d=opened(child.f,child.x,child.y);ThmBody nextCall=view(get_thm(d)->f,core);d=chain(d,count_view(s,nextCall.x,nextCall.y));
 Symbol atom=get_thm(d)->f;t=chain(t,boolean_equation(get_thm(t)->f,atom,1,&atom));return chain(t,proof_symm(d));
}
static Theorem fixed_count(DefinitionState*s,unsigned d,unsigned x,unsigned c,unsigned active){
 FixedCount r={s,d,x,c,active};char key[96];snprintf(key,sizeof(key),"four-color.count-fixed-head.%u.%u.%u.%u.v1",d,x,c,active);
 Symbol lhs=term(require_color_parameterized_count(s,d,x),term(require_list_cons(s),raw_digit(s,c),X),fixed_ticks(&r));
 return lemma_require(key,(ThmBody){lhs,fixed_result(&r),X,Y},fixed_count_build,&r);
}
Theorem four_color_count_fixed_heads(DefinitionState*s){
 Theorem all=proof_refl(boolean.True);
 for(unsigned d=1;d<4;++d)for(unsigned x=0;x<4;++x)for(unsigned c=1;c<4;++c)for(unsigned a=0;a<2;++a){
  Theorem t=proof_equation(eq_introduce(fixed_count(s,d,x,c,a)));
  all=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,all),logic_from_truth(boolean.True,t)));
 }return all;
}

static Theorem count_normalized_build(void*data){
 DefinitionState*s=data;Symbol op=require_color_counted_trace(s),norm=require_to_list(s);
 Theorem idempotent=list_equation(s,"to-list-idempotent",X,Y);fol_prove_constant(require_nonzero_colors(s));
 FolOperator ops[]={{norm,0,1},{require_list_length(s),0,1},{require_function_image(s),0,1},{require_nat_cardinality(s),0,1},{require_color_trace_xor(s),0,1},{require_graph_apply(s),0,2},{require_select(s),2,2}};
 FolFold f[7];fol_operators_begin(f,7,ops);
 Theorem left=opened(op,unary(norm,X),Y),right=opened(op,X,Y);
 Theorem change=fol_object_congruence(under(boolean.True,idempotent),count_body(s,context.Bvar0,ctx_lift(Y)));
 Theorem t=chain(chain(left,exact(logic_close(change))),proof_symm(right));fol_operators_end(f,7);return t;
}
static Theorem count_normalized(DefinitionState*s){
 Symbol op=require_color_counted_trace(s),norm=require_to_list(s);fol_prove_unary(norm);
 return lemma_require("four-color.count-normalized.v1",(ThmBody){term(op,unary(norm,X),Y),op,X,Y},count_normalized_build,s);
}
static Symbol count_head(DefinitionState*s,Symbol word){return term(require_graph_apply(s),unary(require_to_list(s),word),boolean.False);}
static Symbol empty_test(DefinitionState*s,Symbol word){return eq_value(unary(require_list_length(s),word),boolean.False);}
static Symbol positive_data(DefinitionState*s,Symbol data){
 Symbol more=unary(boolean.P1,data),ticks=unary(boolean.P1,more);
 return term(boolean.Pair,unary(boolean.P0,data),term(boolean.Pair,unary(boolean.P0,more),term(boolean.Pair,term(require_list_cons(s),boolean.False,unary(boolean.P0,ticks)),unary(boolean.P1,ticks))));
}
static Symbol head_case(DefinitionState*s,Symbol word,Symbol data,unsigned c){
 Symbol selector=both(neg(empty_test(s,word)),eq_value(count_head(s,word),raw_digit(s,c))),
  cons=term(require_list_cons(s),raw_digit(s,c),unary(require_list_tail(s),word));
 return both(selector,term(require_color_counted_trace(s),cons,data));
}
static Symbol positive_cases(DefinitionState*s,Symbol word,Symbol data){
 Symbol a=head_case(s,word,data,1),b=head_case(s,word,data,2),c=head_case(s,word,data,3);
 return term(boolean.Or,a,term(boolean.Or,b,c));
}
/* Nonempty decomposition transports the already interpreted counter; no
 * concrete word is visited and no recurrence is re-proved here. */
static Theorem count_decomposition(DefinitionState*s,Symbol word,Symbol data,Theorem nonempty){
 Symbol g=get_thm(nonempty)->x,op=require_color_counted_trace(s),norm=require_to_list(s);
 Theorem parts=logic_and_right(use(list_truth(s,"list-nonempty-decomposition",word,Y),nonempty));
 Theorem t=under(g,proof_symm(instance(count_normalized(s),word,data)));
 t=qchain(t,fol_object_congruence(parts,term(op,context.Bvar0,ctx_lift(data))));
 (void)norm;return t;
}
static Theorem count_positive_nonempty(DefinitionState*s,Symbol word,Symbol data,Theorem fact){
 Symbol g=get_thm(fact)->x,len=require_list_length(s),next=require_natural_successor(s),parts=unary(boolean.P1,data),ticks=unary(boolean.P1,parts),n=unary(boolean.P0,ticks);
 Theorem fields=fol_rewrite(fact,count_view(s,word,positive_data(s,data)));
 Theorem size=logic_and_left(logic_and_right(fields));size=qchain(size,under(g,list_equation(s,"list-cons-length",boolean.False,n)));
 Theorem nz=four_color_structural_law(s,"eq-successor-zero",eq_value(unary(next,X),boolean.False),boolean.False);
 nz=instance(nz,unary(len,n),Y);
 nz=chain(proof_diagonal_congruence(boolean.Not,nz),bool_evaluate(neg(boolean.False)));
 Theorem known=logic_from_truth(g,proof_symm(nz));
 return fol_eq_rewrite_bounded(known,fol_object_congruence(logic_eq_symmetry(size),neg(eq_value(context.Bvar0,ctx_lift(boolean.False)))),NULL);
}
static Theorem raw_nonzero_cases(DefinitionState*s,Symbol head){
 Theorem t=four_color_nonzero_membership(s,head),rows[3];
 for(unsigned c=1;c<4;++c)rows[c-1]=proof_congruence(equality_axioms.Eq,proof_refl(head),proof_symm(digit_view(s,c)));
 return chain(t,proof_congruence(boolean.Or,rows[0],proof_congruence(boolean.Or,rows[1],rows[2])));
}
static Theorem count_head_change(DefinitionState*s,Symbol word,Symbol data,Theorem equal){
 Symbol tail=ctx_lift(unary(require_list_tail(s),word));
 return fol_object_congruence(equal,term(require_color_counted_trace(s),term(require_list_cons(s),context.Bvar0,tail),ctx_lift(data)));
}
PROFILE_STATIC_PROOF(count_positive_build,(void*data),(data)){
 DefinitionState*s=data;Symbol op=require_color_counted_trace(s),params=positive_data(s,Y),lhs=term(op,X,params),rhs=positive_cases(s,X,params),head=count_head(s,X),tail=unary(require_list_tail(s),X);
 (void)neg(empty_test(s,X));
 Symbol letters[3],branches[3];
 (void)count_normalized(s);(void)four_color_count_cons_components(s);(void)list_truth(s,"list-nonempty-decomposition",X,Y);
 FolOperator ops[]={{op,0,2},{require_list_cons(s),0,2},{require_list_length(s),0,1},{require_list_tail(s),0,1},{require_to_list(s),0,1},{require_graph_apply(s),0,2}};
 FolFold f[6];fol_operators_begin(f,6,ops);
 for(unsigned c=1;c<4;++c){letters[c-1]=eq_value(head,raw_digit(s,c));branches[c-1]=head_case(s,X,params,c);}
 Theorem nonempty=count_positive_nonempty(s,X,Y,logic_assume(lhs)),decomposition=count_decomposition(s,X,params,nonempty);
 Theorem cons=fol_eq_rewrite_bounded(logic_assume(lhs),decomposition,NULL);
 Theorem fields=fol_rewrite(cons,instance(four_color_count_cons_components(s),term(boolean.Pair,head,tail),params));
 Theorem alternatives=fol_rewrite(logic_and_left(fields),raw_nonzero_cases(s,head));
 Symbol rest=term(boolean.Or,letters[1],letters[2]),guards[]={both(lhs,letters[0]),both(both(lhs,rest),letters[1]),both(both(lhs,rest),letters[2])};
 Theorem forward[3];
 for(unsigned c=1;c<4;++c){Symbol g=guards[c-1];Theorem eq=logic_extract(g,letters[c-1]);
  Theorem selected=fol_eq_rewrite_bounded(logic_weaken(g,cons),count_head_change(s,X,params,eq),NULL);
  selected=bool_implications_conjoin(bool_implications_conjoin(logic_weaken(g,nonempty),eq),selected);
  selected=fol_align_conclusion(selected,branches[c-1]);Symbol atoms[]={branches[0],branches[1],branches[2]};
  forward[c-1]=use(boolean_tautology(term(boolean.Impl,branches[c-1],rhs),3,atoms),selected);
 }
 Theorem fw=logic_or_cases(alternatives,forward[0],logic_or_cases(logic_extract(both(lhs,rest),rest),forward[1],forward[2]));
 Theorem backward[3];Symbol rhsrest=term(boolean.Or,branches[1],branches[2]),backguards[]={both(rhs,branches[0]),both(both(rhs,rhsrest),branches[1]),both(both(rhs,rhsrest),branches[2])};
 for(unsigned c=1;c<4;++c){Symbol g=backguards[c-1];Theorem branch=logic_extract(g,branches[c-1]),selector=logic_and_left(branch),eq=logic_and_right(selector);
  Theorem value=fol_eq_rewrite_bounded(logic_and_right(branch),logic_eq_symmetry(count_head_change(s,X,params,eq)),NULL);
  backward[c-1]=fol_eq_rewrite_bounded(value,logic_eq_symmetry(count_decomposition(s,X,params,logic_and_left(selector))),NULL);
  backward[c-1]=fol_align_conclusion(backward[c-1],lhs);
 }
 Theorem bw=logic_or_cases(logic_assume(rhs),backward[0],logic_or_cases(logic_extract(both(rhs,rhsrest),rhsrest),backward[1],backward[2]));
 fw=fol_align_conclusion(fol_align_guard(fw,lhs),rhs);bw=fol_align_conclusion(fol_align_guard(bw,rhs),lhs);
 Theorem t=bool_implies_antisymm(fw,bw);fol_operators_end(f,6);return t;
}
Theorem four_color_count_positive(DefinitionState*s){
 fol_prove_unary(require_to_list(s));fol_prove_unary(require_list_length(s));fol_prove_unary(require_list_tail(s));
 Symbol data=positive_data(s,Y),lhs=term(require_color_counted_trace(s),X,data),rhs=positive_cases(s,X,data);
 return lemma_require("four-color.count-positive.v1",(ThmBody){lhs,rhs,X,Y},count_positive_build,s);
}

static Theorem count_positive_native_build(void*data){
 NativeCount*r=data;DefinitionState*s=r->s;Symbol op=require_color_parameterized_count(s,r->direction,r->x),core=require_color_counted_trace(s),word=r->expected.x,ticks=r->expected.y;
 Theorem t=opened(op,word,ticks);ThmBody call=view(get_thm(t)->f,core),parts=view(call.y,boolean.Pair),more=view(parts.y,boolean.Pair),counts=view(more.y,boolean.Pair),length=view(counts.x,require_list_cons(s));
 Symbol dataArgs=term(boolean.Pair,parts.x,term(boolean.Pair,more.x,term(boolean.Pair,length.y,counts.y))),tail=unary(require_list_tail(s),word),base=r->form&1?view(counts.y,require_list_cons(s)).y:Y;
 t=chain(t,instance(four_color_count_positive(s),word,dataArgs));
 Theorem branches[3];Symbol remaining[3];unsigned used=0;
 for(unsigned c=1;c<4;++c){
  Symbol cons=term(require_list_cons(s),raw_digit(s,c),tail),selector=both(neg(empty_test(s,word)),eq_value(count_head(s,word),raw_digit(s,c)));
  Theorem value=chain(proof_symm(opened(op,cons,ticks)),instance(fixed_count(s,r->direction,r->x,c,r->form&1),tail,term(boolean.Pair,length.y,base)));
  branches[c-1]=proof_congruence(boolean.And,proof_refl(selector),value);
  if(get_thm(value)->f!=boolean.False)remaining[used++]=get_thm(branches[c-1])->f;
  else branches[c-1]=chain(branches[c-1],bool_and_false(selector));
 }
 t=chain(t,proof_congruence(boolean.Or,branches[0],proof_congruence(boolean.Or,branches[1],branches[2])));
 theory_require(used>0,"positive count has a direction-preserving branch");Symbol rhs=remaining[used-1];for(unsigned i=used-1;i-->0;)rhs=term(boolean.Or,remaining[i],rhs);
 t=chain(t,boolean_equation(get_thm(t)->f,rhs,used,remaining));
 FolFold f[13];fol_fold_begin(f,core);for(unsigned d=1;d<4;++d)for(unsigned x=0;x<4;++x)fol_fold_begin(f+1+(d-1)*4+x,require_color_parameterized_count(s,d,x));
 t=chain(t,fol_equal(get_thm(t)->f,r->expected.out));for(unsigned i=13;i-->0;)fol_fold_end(f+i);
 return proof_as_application(proof_symm(t),r->expected.f,r->expected.x,r->expected.y);
}
Theorem four_color_count_positive_native(DefinitionState*s,unsigned d,unsigned x,unsigned form,ThmBody expected){
 theory_require(d>=1&&d<=3&&x<4&&form>=2&&form<4,"positive-length counter interface");char key[96];
 snprintf(key,sizeof(key),"four-color.count-positive-native.%u.%u.%u.v1",d,x,form);
 Theorem old=lemma_find(key,&expected);if(old)return old;
 NativeCount r={s,d,x,form,expected};return lemma_require(key,expected,count_positive_native_build,&r);
}
Theorem four_color_count_positive_ticks(DefinitionState*s){
 Theorem all=proof_refl(boolean.True);Symbol cons=require_list_cons(s),word=boolean.P0,n=boolean.P1,tail=unary(require_list_tail(s),word);
 for(unsigned d=1;d<4;++d)for(unsigned x=0;x<4;++x)for(unsigned form=2;form<4;++form){
  Symbol r=form&1?term(cons,boolean.False,Y):boolean.False,value=boolean.False;
  for(unsigned c=3;c>0;--c){if(c!=d&&!(form&1))continue;
   Symbol remaining=c==d?r:Y,selector=both(neg(empty_test(s,word)),eq_value(count_head(s,word),raw_digit(s,c))),
    child=term(require_color_parameterized_count(s,d,x^c),tail,term(boolean.Pair,n,remaining)),branch=both(selector,child);
   value=value==boolean.False?branch:term(boolean.Or,branch,value);
  }
  Theorem t=four_color_count_positive_native(s,d,x,form,(ThmBody){value,require_color_parameterized_count(s,d,x),word,term(boolean.Pair,term(cons,boolean.False,n),r)});
  t=proof_equation(eq_introduce(proof_equation_symm(t)));all=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,all),logic_from_truth(boolean.True,t)));
 }return all;
}
