#include "internal.h"
#include "color-words.h"
#include "color-bits.h"
#include "definitions/functions.h"
#include "definitions/graphs.h"
#include "definitions/set-theory.h"
#include "definitions/arithmetic.h"
#include "definitions/auxiliary.h"
#include "definitions/four-color/finitary.h"
#include "definitions/four-color/masks.h"
#include "prover/sets/graphs.h"
#include "prover/sets/algebra.h"
#include "prover/lists/theorems.h"
#include "prover/arithmetic/theorems.h"
#include "prover/core/lemma-store.h"
#include "prover/logic/boolean-prover.h"

static Theorem chain(Theorem a,Theorem b){if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));return proof_trans(a,b);}
static Theorem use(Theorem law,Theorem fact){law=proof_equation(law);ThmBody d=view(get_thm(law)->f,boolean.Impl);return logic_apply(logic_from_truth(get_thm(fact)->x,law),fol_align_conclusion(fact,d.x));}
static Theorem named(DefinitionState*s,const char*n,Symbol a,Symbol b){const DefinitionChallenge*c=four_color_finitary_challenge(n);Theorem t=require_four_color_finitary_theorem(s,c);Symbol op=definition_require(s,&c->recipe);t=chain(proof_equation(t),opened(op,X,Y));return proof_equation(proof_template_instantiate(t,a,b));}
static Symbol next(DefinitionState*s,Symbol word,Symbol i){Symbol k=unary(require_natural_successor(s),i);return ite(eq_value(k,unary(require_list_length(s),word)),boolean.False,k);}
static Symbol proper_statement(DefinitionState*s){
 Symbol len=require_list_length(s),trace=unary(require_color_trace(s),X),at=require_graph_apply(s),n=unary(len,X),a=term(at,X,Y),b=term(at,X,next(s,X,Y));
 return term(boolean.Impl,both(unary(require_is_color_word(s),X),both(set_in(trace,unary(require_trace_space(s),n)),set_in(Y,n))),unary(boolean.Not,eq_value(a,b)));
}
static Theorem proper_build(void*data){
 DefinitionState*s=data;Symbol colorword=require_is_color_word(s),normal=require_to_color_word(s),traceop=require_color_trace(s),space=require_trace_space(s),len=require_list_length(s),at=require_graph_apply(s),graph=require_function_graph(s),nz=require_nonzero_colors(s),xor=require_four_color_xor(s),range=require_function_image(s),trace=unary(traceop,X),n=unary(len,X),normalized=unary(normal,X);
 (void)four_color_xor_diagonal(s,X);(void)named(s,"to-color-word-identity",X,Y);(void)fun_graph_function(s,X,Y);(void)fun_graph_domain(s,X,Y);(void)fun_graph_value(s,X,Y,X);(void)fun_apply_range(X,Y);
 FolOperator ops[]={{colorword,0,1},{normal,0,1},{traceop,0,1},{space,0,1},{len,0,1},{at,0,2},{graph,2,2},{xor,0,2},{range,0,1},{require_select(s),2,2}};FolFold folds[10];fol_operators_begin(folds,10,ops);
 Symbol p=proper_statement(s),g=view(p,boolean.Impl).x,a=term(at,X,Y),b=term(at,X,next(s,X,Y));Theorem valid=logic_extract(g,unary(colorword,X)),identity=use(named(s,"to-color-word-identity",X,Y),valid);
 Theorem td=opened(traceop,X,X);ThmBody call=view(get_thm(td)->f,graph);
 Theorem bound=logic_extract(g,set_in(Y,n));bound=fol_eq_rewrite_bounded(bound,fol_object_congruence(logic_eq_symmetry(identity),set_in(ctx_lift(Y),unary(len,context.Bvar0))),NULL);
 Theorem value=use(fun_graph_value(s,call.x,call.y,Y),bound);
 Symbol normalizedValue=term(xor,term(at,normalized,Y),term(at,normalized,next(s,normalized,Y)));
 FolFold raw,rawAt;fol_unfold_begin(&raw,traceop);fol_unfold_begin(&rawAt,at);value=fol_align_conclusion(value,eq_value(term(at,trace,Y),normalizedValue));fol_fold_end(&rawAt);fol_fold_end(&raw);
 Symbol body=term(xor,term(at,context.Bvar0,ctx_lift(Y)),term(at,context.Bvar0,next(s,context.Bvar0,ctx_lift(Y))));Theorem normalize=fol_object_congruence(identity,body);normalize=fol_align_conclusion(normalize,eq_value(normalizedValue,term(xor,a,b)));value=logic_eq_transitive(value,normalize);value=fol_align_conclusion(value,eq_value(term(at,trace,Y),term(xor,a,b)));
 Theorem function=logic_from_truth(g,proof_equation(fun_graph_function(s,call.x,call.y))),domain=logic_from_truth(g,proof_equation(fun_graph_domain(s,call.x,call.y)));
 fol_unfold_begin(&raw,traceop);function=fol_align_conclusion(function,fun_function(trace));domain=fol_align_conclusion(domain,eq_value(fun_domain(trace),call.x));fol_fold_end(&raw);
 Theorem inDomain=fol_eq_rewrite_bounded(bound,fol_object_congruence(logic_eq_symmetry(domain),set_in(ctx_lift(Y),context.Bvar0)),NULL);
 Theorem inRange=use(fun_apply_range(trace,Y),bool_implications_conjoin(function,inDomain));
 fol_unfold_begin(&raw,range);fol_unfold_begin(&rawAt,at);inRange=fol_align_conclusion(inRange,set_in(term(at,trace,Y),unary(range,trace)));fol_fold_end(&rawAt);fol_fold_end(&raw);
 Theorem sd=opened(space,n,n);ThmBody sel=view(get_thm(sd)->f,require_select(s));Theorem belongs=fol_rewrite(logic_extract(g,set_in(trace,unary(space,n))),proof_congruence(sets.In,proof_refl(trace),sd));belongs=fol_rewrite(belongs,set_select_membership(trace,sel.x,sel.y));Theorem subset=fol_rewrite(logic_and_right(belongs),fol_evaluate(trace,sel.y));
 subset=fol_align_conclusion(subset,set_subset(unary(range,trace),nz));Theorem inside=logic_apply(use(set_subset_eliminate(term(at,trace,Y),unary(range,trace),nz),subset),inRange);
 Theorem nd=opened(nz,X,Y);sel=view(get_thm(nd)->f,require_select(s));inside=fol_rewrite(inside,proof_congruence(sets.In,proof_refl(term(at,trace,Y)),nd));inside=fol_rewrite(inside,set_select_membership(term(at,trace,Y),sel.x,sel.y));Theorem nonzero=fol_rewrite(logic_and_right(inside),fol_evaluate(term(at,trace,Y),sel.y));
 Symbol h=both(g,eq_value(a,b));Theorem equal=fol_object_congruence(logic_eq_symmetry(logic_and_right(logic_assume(h))),term(xor,ctx_lift(a),context.Bvar0));equal=fol_align_conclusion(equal,eq_value(term(xor,a,b),term(xor,a,a)));
 equal=logic_eq_transitive(logic_weaken(h,value),equal);equal=logic_eq_transitive(equal,logic_from_truth(h,proof_equation(eq_introduce(four_color_xor_diagonal(s,a)))));
 Theorem contradiction=logic_contradiction(equal,logic_weaken(h,nonzero),boolean.False),result=logic_curry(contradiction);Symbol atom=eq_value(a,b);result=fol_rewrite(result,boolean_equation(term(boolean.Impl,atom,boolean.False),unary(boolean.Not,atom),1,&atom));fol_operators_end(folds,10);return proof_equation(result);
}
Theorem four_color_word_trace_proper(DefinitionState*s){fol_prove_unary(require_color_trace(s));fol_prove_unary(require_list_length(s));fol_prove_unary(require_is_color_word(s));fol_prove_unary(require_to_color_word(s));Symbol p=proper_statement(s);return lemma_require("four-color.word-trace-proper.v1",(ThmBody){boolean.True,p,X,Y},proper_build,s);}

static Symbol word_value_statement(DefinitionState*s){
 Symbol v=term(require_graph_apply(s),X,Y);
 return term(boolean.Impl,both(unary(require_is_color_word(s),X),set_in(Y,unary(require_list_length(s),X))),eq_value(unary(require_to_four_color(s),v),v));
}
static Theorem word_value_build(void*data){
 DefinitionState*s=data;Symbol word=require_is_color_word(s),len=require_list_length(s),at=require_graph_apply(s),image=require_function_image(s),four=require_four_colors(s);
 (void)named(s,"to-color-identity",X,Y);(void)list_truth(s,"list-length-valid",X,Y);(void)fun_apply_range(X,Y);
 FolOperator ops[]={{word,0,1},{len,0,1},{at,0,2},{image,0,1},{require_to_four_color(s),0,1}};FolFold folds[5];fol_operators_begin(folds,5,ops);
 Symbol p=word_value_statement(s),g=view(p,boolean.Impl).x,v=term(at,X,Y);
 Theorem parts=fol_rewrite(logic_and_left(logic_assume(g)),opened(word,X,X)),valid=logic_and_left(parts),function=list_function(s,X,valid),domain=use(list_truth(s,"list-length-valid",X,Y),valid);
 Theorem bound=fol_eq_rewrite_bounded(logic_and_right(logic_assume(g)),fol_object_congruence(domain,set_in(ctx_lift(Y),context.Bvar0)),NULL);
 Theorem member=use(fun_apply_range(X,Y),bool_implications_conjoin(function,bound));
 FolFold raw[2];fol_unfold_begin(&raw[0],at);fol_unfold_begin(&raw[1],image);member=fol_align_conclusion(member,set_in(v,unary(image,X)));fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
 member=logic_apply(use(set_subset_eliminate(v,unary(image,X),four),logic_and_right(parts)),member);
 Theorem result=use(named(s,"to-color-identity",v,Y),member);fol_operators_end(folds,5);return proof_equation(result);
}
Theorem four_color_word_value(DefinitionState*s){fol_prove_unary(require_is_color_word(s));fol_prove_unary(require_list_length(s));fol_prove_unary(require_to_four_color(s));Symbol p=word_value_statement(s);return lemma_require("four-color.word-value.v1",(ThmBody){boolean.True,p,X,Y},word_value_build,s);}

static Theorem trace_list_build(void*data){
 DefinitionState*s=data;Symbol trace=require_color_trace(s),graph=require_function_graph(s),len=require_list_length(s),natural=require_natural(s),word=unary(require_to_color_word(s),X),t=unary(trace,X);
 (void)list_truth(s,"list-length-natural",X,Y);(void)fun_graph_function(s,X,Y);(void)fun_graph_domain(s,X,Y);
 FolOperator ops[]={{graph,2,2},{len,0,1},{require_to_color_word(s),0,1},{natural,0,1}};FolFold folds[4];fol_operators_begin(folds,4,ops);
 Theorem d=opened(trace,X,X);ThmBody call=view(get_thm(d)->f,graph);
 Theorem function=logic_from_truth(boolean.True,proof_equation(fun_graph_function(s,call.x,call.y))),domain=logic_from_truth(boolean.True,proof_equation(fun_graph_domain(s,call.x,call.y))),number=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",word,Y));
 number=fol_eq_rewrite_bounded(number,fol_object_congruence(logic_eq_symmetry(domain),unary(natural,context.Bvar0)),NULL);
 Theorem result=list_from_function(s,get_thm(d)->f,function,number);result=fol_rewrite_reverse(result,proof_diagonal_congruence(require_is_list(s),d));result=fol_align_conclusion(result,unary(require_is_list(s),t));fol_operators_end(folds,4);return proof_equation(logic_close(result));
}
Theorem four_color_trace_list(DefinitionState*s){fol_prove_unary(require_color_trace(s));Symbol p=unary(require_is_list(s),unary(require_color_trace(s),X));return lemma_require("four-color.trace-list.v1",(ThmBody){boolean.True,p,X,Y},trace_list_build,s);}
static Symbol space_list_statement(DefinitionState*s){return term(boolean.Impl,set_in(X,unary(require_trace_space(s),Y)),unary(require_is_list(s),X));}
static Theorem space_list_build(void*data){
 DefinitionState*s=data;Symbol space=require_trace_space(s),trace=require_color_trace(s),g=view(space_list_statement(s),boolean.Impl).x;
 Theorem d=opened(space,Y,Y);ThmBody sel=view(get_thm(d)->f,require_select(s)),im=view(sel.x,sets.Image);
 Theorem parts=fol_rewrite(logic_assume(g),proof_congruence(sets.In,proof_refl(X),d));parts=fol_rewrite(parts,set_select_membership(X,sel.x,sel.y));
 Theorem exists=fol_rewrite(logic_and_left(parts),set_image_membership(X,im.x,im.y));Symbol w=fol_witness(get_thm(exists)->y,true);
 Theorem same=logic_and_right(fol_exists_eliminate(exists));same=fol_align_conclusion(same,eq_value(X,unary(trace,w)));
 Theorem valid=logic_from_truth(g,proof_equation(proof_template_instantiate(four_color_trace_list(s),w,Y)));
 return proof_equation(fol_eq_rewrite_bounded(valid,fol_object_congruence(logic_eq_symmetry(same),unary(require_is_list(s),context.Bvar0)),NULL));
}
Theorem four_color_trace_space_list(DefinitionState*s){
 (void)four_color_trace_list(s);fol_prove_unary(require_trace_space(s));
 FolOperator ops[]={{require_color_trace(s),0,1},{require_is_list(s),0,1},{require_color_words(s),0,1}};FolFold folds[3];fol_operators_begin(folds,3,ops);Symbol p=space_list_statement(s);Theorem t=lemma_require("four-color.trace-space-list.v1",(ThmBody){boolean.True,p,X,Y},space_list_build,s);fol_operators_end(folds,3);return t;
}

static Symbol word_space_statement(DefinitionState*s){
 return term(boolean.Impl,unary(require_is_color_word(s),X),set_in(X,unary(require_color_words(s),unary(require_list_length(s),X))));
}
static Theorem word_space_build(void*data){
 DefinitionState*s=data;Symbol word=require_is_color_word(s),words=require_color_words(s),len=require_list_length(s),four=require_four_colors(s),n=unary(len,X),tn=unary(require_to_nat(s),n),g=unary(word,X);
 Theorem parts=fol_rewrite(logic_assume(g),opened(word,X,X)),valid=logic_and_left(parts),function=list_function(s,X,valid);
 Theorem domain=use(list_truth(s,"list-length-valid",X,Y),valid);
 const DefinitionChallenge*c=arithmetic_challenge("to-nat-identity");
 Theorem nat=chain(proof_equation(require_arithmetic_theorem(s,c)),opened(definition_require(s,&c->recipe),X,Y));
 nat=proof_equation(proof_template_instantiate(nat,n,Y));
 Theorem fixed=use(nat,logic_from_truth(g,list_truth(s,"list-length-natural",X,Y)));
 /* toNat(length(X)) = domain(X), including the library's named domain view. */
 fixed=fol_align_conclusion(fixed,eq_value(tn,n));
 domain=fol_align_conclusion(domain,eq_value(n,unary(require_function_domain(s),X)));
 Theorem same=logic_eq_transitive(fixed,domain);
 FolFold raw;fol_unfold_begin(&raw,require_function_domain(s));
 same=fol_align_conclusion(same,eq_value(tn,fun_domain(X)));fol_fold_end(&raw);
 Theorem bound=logic_from_truth(g,proof_equation(set_subset_reflexive(tn)));
 bound=fol_eq_rewrite_bounded(bound,fol_object_congruence(same,set_subset(context.Bvar0,ctx_lift(tn))),NULL);
 Theorem range=logic_and_right(parts);fol_unfold_begin(&raw,require_function_image(s));
 range=fol_align_conclusion(range,set_subset(fun_image(X),four));fol_fold_end(&raw);
 Theorem product=use(fun_product_bound(X,tn,four),bool_implications_conjoin(logic_and_left(function),bool_implications_conjoin(bound,range)));
 product=fol_rewrite(product,set_powerset_membership(X,term(sets.CartProd,tn,four)));
 Theorem d=opened(words,n,n);ThmBody sel=view(get_thm(d)->f,require_select(s));
 function=fol_rewrite_reverse(function,opened(require_function(s),X,X));
 Theorem predicate=bool_implications_conjoin(function,logic_eq_symmetry(same));
 predicate=fol_align_conclusion(predicate,get_thm(fol_evaluate(X,sel.y))->f);
 predicate=fol_rewrite_reverse(predicate,fol_evaluate(X,sel.y));
 Theorem result=fol_rewrite_reverse(bool_implications_conjoin(product,predicate),set_select_membership(X,sel.x,sel.y));
 result=fol_rewrite_reverse(result,proof_congruence(sets.In,proof_refl(X),d));return proof_equation(result);
}
Theorem four_color_word_space(DefinitionState*s){
 (void)list_truth(s,"list-length-valid",X,Y);(void)list_truth(s,"list-length-natural",X,Y);
 (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));(void)fun_product_bound(X,Y,boolean.False);
 fol_prove_unary(require_is_color_word(s));fol_prove_unary(require_color_words(s));fol_prove_unary(require_list_length(s));
 FolOperator ops[]={{require_is_color_word(s),0,1},{require_color_words(s),0,1},{require_list_length(s),0,1},{require_to_nat(s),0,1},{require_function_domain(s),0,1},{require_function_image(s),0,1},{require_function(s),0,1}};
 FolFold folds[7];fol_operators_begin(folds,7,ops);Symbol p=word_space_statement(s);
 Theorem t=lemma_require("four-color.word-space.v1",(ThmBody){boolean.True,p,X,Y},word_space_build,s);fol_operators_end(folds,7);return t;
}
static Symbol trace_intro_statement(DefinitionState*s){
 Symbol t=unary(require_color_trace(s),X);
 return term(boolean.Impl,both(unary(require_is_color_word(s),X),set_subset(unary(require_function_image(s),t),require_nonzero_colors(s))),set_in(t,unary(require_trace_space(s),unary(require_list_length(s),X))));
}
static Theorem trace_intro_build(void*data){
 DefinitionState*s=data;Symbol p=trace_intro_statement(s),g=view(p,boolean.Impl).x,n=unary(require_list_length(s),X),t=unary(require_color_trace(s),X);
 Theorem d=opened(require_trace_space(s),n,n);ThmBody sel=view(get_thm(d)->f,require_select(s)),im=view(sel.x,sets.Image);
 Theorem member=use(four_color_word_space(s),logic_and_left(logic_assume(g)));
 Theorem equal=logic_from_truth(g,proof_equation(eq_introduce(fol_value(X,im.y))));
 Theorem law=set_image_membership(t,im.x,im.y);
 member=fol_exists_intro(get_thm(law)->f,X,bool_implications_conjoin(member,logic_eq_symmetry(equal)));
 member=fol_rewrite_reverse(member,law);
 Theorem predicate=fol_rewrite_reverse(logic_and_right(logic_assume(g)),fol_evaluate(t,sel.y));
 member=fol_rewrite_reverse(bool_implications_conjoin(member,predicate),set_select_membership(t,sel.x,sel.y));
 return proof_equation(fol_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(t),d)));
}
Theorem four_color_trace_space_intro(DefinitionState*s){
 (void)four_color_word_space(s);fol_prove_unary(require_color_trace(s));fol_prove_unary(require_trace_space(s));
 FolOperator ops[]={{require_is_color_word(s),0,1},{require_color_trace(s),0,1},{require_color_words(s),0,1},{require_list_length(s),0,1},{require_function_image(s),0,1}};
 FolFold folds[5];fol_operators_begin(folds,5,ops);Symbol p=trace_intro_statement(s);
 Theorem t=lemma_require("four-color.trace-space-introduction.v1",(ThmBody){boolean.True,p,X,Y},trace_intro_build,s);fol_operators_end(folds,5);return t;
}

static Theorem empty_word_build(void*data){
 DefinitionState*s=data;Symbol word=require_is_color_word(s),image=require_function_image(s),four=require_four_colors(s);
 Theorem im=opened(image,boolean.False,boolean.False);ThmBody body=view(get_thm(im)->f,sets.Image);im=chain(im,set_image_empty(body.y));
 Theorem subset=logic_from_truth(boolean.True,proof_equation(set_empty_subset(four)));
 subset=fol_rewrite_reverse(subset,proof_congruence(sets.Subset,im,proof_refl(four)));
 Theorem list=logic_from_truth(boolean.True,list_truth(s,"list-empty",X,Y));
 Theorem out=logic_close(bool_implications_conjoin(list,subset));return chain(out,proof_symm(opened(word,boolean.False,boolean.False)));
}
Theorem four_color_word_empty(DefinitionState*s){
 return lemma_require("four-color.word-empty.v1",(ThmBody){boolean.True,unary(require_is_color_word(s),boolean.False),X,Y},empty_word_build,s);
}
static Symbol word_cons_statement(DefinitionState*s){return term(boolean.Impl,unary(require_is_color_word(s),Y),unary(require_is_color_word(s),term(require_list_cons(s),unary(require_to_four_color(s),X),Y)));}
static Theorem word_cons_build(void*data){
 DefinitionState*s=data;Symbol word=require_is_color_word(s),color=require_to_four_color(s),cons=require_list_cons(s),image=require_function_image(s),normal=require_to_list(s),four=require_four_colors(s),a=unary(color,X),g=unary(word,Y),w=term(cons,a,Y);
 (void)four_color_member(s,X);(void)list_truth(s,"list-cons-valid",X,Y);(void)list_truth(s,"to-list-identity",X,Y);(void)list_cons_image(s,X,Y);
 (void)set_union_subset(X,Y,X);(void)set_singleton_subset_member(X,Y);
 FolOperator ops[]={{word,0,1},{color,0,1},{cons,0,2},{image,0,1},{normal,0,1}};FolFold folds[5];fol_operators_begin(folds,5,ops);
 Theorem parts=fol_rewrite(logic_assume(g),opened(word,Y,Y)),valid=logic_and_left(parts),tailSubset=logic_and_right(parts);
 Theorem fixed=use(list_truth(s,"to-list-identity",Y,Y),valid);
 tailSubset=fol_eq_rewrite_bounded(tailSubset,fol_object_congruence(logic_eq_symmetry(fixed),set_subset(unary(image,context.Bvar0),ctx_lift(four))),NULL);
 Theorem headSubset=use(set_singleton_subset_member(a,four),logic_from_truth(g,four_color_member(s,X)));
 Theorem subset=use(set_union_subset(set_singleton(a),unary(image,unary(normal,Y)),four),bool_implications_conjoin(headSubset,tailSubset));
 Theorem im=list_cons_image(s,a,Y);
 subset=fol_rewrite_reverse(subset,proof_congruence(sets.Subset,im,proof_refl(four)));
 Theorem list=logic_from_truth(g,list_truth(s,"list-cons-valid",a,Y));
 Theorem out=fol_rewrite_reverse(bool_implications_conjoin(list,subset),opened(word,w,w));
 out=proof_equation(out);out=chain(out,fol_equal(get_thm(out)->f,word_cons_statement(s)));fol_operators_end(folds,5);return out;
}
Theorem four_color_word_cons(DefinitionState*s){
 fol_prove_unary(require_is_color_word(s));fol_prove_unary(require_to_four_color(s));
 return lemma_require("four-color.word-cons.v1",(ThmBody){boolean.True,word_cons_statement(s),X,Y},word_cons_build,s);
}

static Theorem word_under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem word_chain(Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 if(x.y!=y.x)a=logic_eq_transitive(a,word_under(get_thm(a)->x,fol_equal(x.y,y.x)));
 return logic_eq_transitive(a,b);
}
static Theorem word_arithmetic(DefinitionState*s,const char*name,Symbol x){
 const DefinitionChallenge*c=arithmetic_challenge(name);Theorem t=require_arithmetic_theorem(s,c);
 t=chain(proof_equation(t),opened(definition_require(s,&c->recipe),X,Y));return proof_equation(proof_template_instantiate(t,x,Y));
}
static Theorem word_exact(Theorem t){t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));}
static Symbol words_carrier(DefinitionState*s,Symbol n){
 Symbol b=context.Bvar0;
 return set_select(set_powerset(term(sets.CartProd,n,require_four_colors(s))),
  both(unary(require_function(s),b),eq_value(unary(require_function_domain(s),b),ctx_lift(n))));
}
static Theorem word_value_congruence(Theorem e,Symbol body){
 ThmBody h=*get_thm(e);return chain(chain(proof_symm(fol_value(h.out,body)),proof_congruence(context.Let,e,proof_refl(body))),fol_value(h.f,body));
}
static Theorem space_normalized(DefinitionState*s,Symbol count){
 Symbol normal=require_to_nat(s),n=unary(normal,count),words=require_color_words(s),space=require_trace_space(s);
 Theorem fixed=word_exact(word_arithmetic(s,"to-nat-idempotent",count));
 Theorem data=word_value_congruence(fixed,words_carrier(s,context.Bvar0));
 data=chain(chain(opened(words,n,n),data),proof_symm(opened(words,count,count)));
 Theorem left=opened(space,n,n),right=opened(space,count,count);
 ThmBody ls=view(get_thm(left)->f,require_select(s)),im=view(ls.x,sets.Image);
 data=proof_congruence(sets.Image,data,proof_refl(im.y));
 data=proof_congruence(require_select(s),data,proof_refl(ls.y));
 return chain(chain(left,data),proof_symm(right));
}
Theorem four_color_trace_space_self(DefinitionState*s,Symbol t,Symbol n,Theorem member){
 Theorem shape=use(named(s,"trace-space-shape",t,n),member),size=logic_and_left(logic_and_right(shape));
 Theorem result=fol_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(t),space_normalized(s,n)));
 return fol_eq_rewrite_bounded(result,fol_object_congruence(logic_eq_symmetry(size),
  set_in(ctx_lift(t),unary(require_trace_space(s),context.Bvar0))),NULL);
}
static Theorem trace_space_properties(DefinitionState*s,Symbol target,bool xorZero){
 if(xorZero)(void)named(s,"color-trace-xor-zero",X,Y);
 (void)four_color_trace_space_list(s);(void)named(s,"to-color-word-identity",X,Y);
 (void)word_arithmetic(s,"to-nat-closed",Y);(void)word_arithmetic(s,"to-nat-idempotent",Y);
 (void)list_truth(s,"list-length-valid",X,Y);(void)list_truth(s,"list-graph-shape",X,Y);
 (void)fun_product_projection_bounds(X,Y,X);
 Symbol space=require_trace_space(s),trace=require_color_trace(s),words=require_color_words(s),normal=require_to_nat(s),
  n=unary(normal,Y),len=require_list_length(s),word=require_is_color_word(s),normalize=require_to_color_word(s),
  at=require_graph_apply(s),graph=require_function_graph(s),range=require_function_image(s),nat=require_natural(s);
 FolOperator ops[]={{space,0,1},{trace,0,1},{words,0,1},{normal,0,1},{len,0,1},{word,0,1},{normalize,0,1},
  {at,0,2},{graph,2,2},{range,0,1},{nat,0,1},{require_is_list(s),0,1},{require_to_trace(s),0,1},
  {require_function(s),0,1},{require_function_domain(s),0,1}};
 FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
 ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=statement.x;
 Theorem d=opened(space,Y,Y);ThmBody sel=view(get_thm(d)->f,require_select(s)),im=view(sel.x,sets.Image);
 Theorem parts=fol_rewrite(logic_assume(g),proof_congruence(sets.In,proof_refl(X),d));parts=fol_rewrite(parts,set_select_membership(X,sel.x,sel.y));
 Theorem support=logic_and_right(parts),exists=fol_rewrite(logic_and_left(parts),set_image_membership(X,im.x,im.y));
 Symbol w=fol_witness(get_thm(exists)->y,true);Theorem witness=fol_exists_eliminate(exists),same=logic_and_right(witness);
 same=fol_align_conclusion(same,eq_value(X,unary(trace,w)));
 Theorem wd=opened(words,Y,Y);ThmBody ws=view(get_thm(wd)->f,require_select(s));
 Theorem data=fol_rewrite(logic_and_left(witness),proof_congruence(sets.In,proof_refl(w),wd));data=fol_rewrite(data,set_select_membership(w,ws.x,ws.y));
 Theorem subset=fol_rewrite_reverse(logic_and_left(data),set_powerset_membership(w,term(sets.CartProd,n,require_four_colors(s))));
 Theorem properties=fol_rewrite(logic_and_right(data),fol_evaluate(w,ws.y)),function=logic_and_left(properties),domain=logic_and_right(properties);
 Theorem number=logic_from_truth(g,word_arithmetic(s,"to-nat-closed",Y));
 number=fol_eq_rewrite_bounded(number,fol_object_congruence(logic_eq_symmetry(domain),unary(nat,context.Bvar0)),NULL);
 Theorem list=list_from_function(s,w,function,number),length=use(list_truth(s,"list-length-valid",w,Y),list);
 length=word_chain(length,domain);
 Theorem rangeBound=logic_and_right(use(fun_product_projection_bounds(w,n,require_four_colors(s)),subset));
 FolFold rawRange;fol_unfold_begin(&rawRange,range);rangeBound=fol_align_conclusion(rangeBound,set_subset(unary(range,w),require_four_colors(s)));fol_fold_end(&rawRange);
 Theorem colorword=fol_rewrite_reverse(bool_implications_conjoin(list,rangeBound),opened(word,w,w));
 if(xorZero){
   Symbol fold=require_color_trace_xor(s);
   FolFold folded;fol_fold_begin(&folded,fold);
   Theorem value=use(named(s,"color-trace-xor-zero",w,Y),colorword);
   Theorem shared=fol_object_congruence(same,unary(fold,context.Bvar0));
   Theorem result=fol_align_conclusion(word_chain(shared,value),statement.y);
   fol_fold_end(&folded);
   fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
   return result;
 }
 Theorem normalized=use(named(s,"to-color-word-identity",w,Y),colorword);
 Theorem td=opened(trace,w,w);ThmBody call=view(get_thm(td)->f,graph);
 Theorem shape=use(list_truth(s,"list-graph-shape",call.x,call.y),logic_from_truth(g,list_truth(s,"list-length-natural",unary(normalize,w),Y)));
 Theorem traceLength=word_chain(word_under(g,proof_diagonal_congruence(len,td)),logic_and_right(shape));
 traceLength=word_chain(traceLength,fol_object_congruence(normalized,unary(len,context.Bvar0)));
 traceLength=word_chain(traceLength,length);
 Theorem size=word_chain(fol_object_congruence(same,unary(len,context.Bvar0)),traceLength);
 Theorem self=fol_rewrite_reverse(logic_assume(g),proof_congruence(sets.In,proof_refl(X),space_normalized(s,Y)));
 self=fol_eq_rewrite_bounded(self,fol_object_congruence(logic_eq_symmetry(size),set_in(ctx_lift(X),unary(space,context.Bvar0))),NULL);
 Theorem fixed=use(proof_equation(four_color_normalization_identity(require_to_trace(s),X)),self);
 Theorem valid=use(proof_equation(four_color_trace_space_list(s)),logic_assume(g));
 support=fol_rewrite(support,fol_evaluate(X,sel.y));
 support=fol_align_conclusion(support,set_subset(unary(range,X),require_nonzero_colors(s)));
 Theorem result=bool_implications_conjoin(valid,bool_implications_conjoin(size,bool_implications_conjoin(support,fixed)));
 fol_operators_end(folds,sizeof(ops)/sizeof(*ops));return fol_align_conclusion(result,statement.y);
}

Theorem four_color_trace_space_shape(DefinitionState *s,Symbol target){
 return trace_space_properties(s,target,false);
}

Theorem four_color_trace_space_xor_zero(DefinitionState *s,Symbol target){
 return trace_space_properties(s,target,true);
}
