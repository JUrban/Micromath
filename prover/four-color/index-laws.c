#include "internal.h"
#include "structural-laws.h"
#include "definitions/four-color/structure.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/sets/algebra.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/core/lemma-store.h"

/* Total structural indexing is an ordinary list value inside the length and
 * zero outside. Keep that distinction: graphApply alone is arbitrary outside
 * its function's domain. No concrete list is inspected here. */
static Theorem chain(Theorem a,Theorem b) {
 ThmBody x=*get_thm(a),y=*get_thm(b);
 if(x.f!=y.out){Theorem same=fol_match(x.f,y.out);
  if(!same)theory_diagnose_terms("structural index view",x.f,y.out);
  theory_require(same!=0,"structural index view");a=proof_trans(a,same);}
 return proof_trans(a,b);
}
static Theorem exact(Theorem t) {
 t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));
}
static Theorem arithmetic(DefinitionState*s,const char*name,Symbol x,Symbol y) {
 const DefinitionChallenge*c=arithmetic_challenge(name);
 Theorem t=require_arithmetic_theorem(s,c);Symbol f=definition_require(s,&c->recipe);
 t=chain(proof_equation(t),opened(f,X,Y));
 return proof_equation(proof_template_instantiate(t,x,y));
}
static Theorem apply(Theorem rule,Theorem fact) {
 ThmBody p=view(get_thm(rule)->f,boolean.Impl);
 fact=proof_equation(fact);fact=chain(fact,fol_equal(get_thm(fact)->f,p.x));
 return bool_apply_implication(proof_as_application(rule,boolean.Impl,p.x,p.y),fact);
}
/* A guarded branch equality changes I(c,a,z) to I(c,b,z), including
 * the false branch, without assuming c=True or making any domain claim there. */
static Theorem selected_branch(Theorem fact,Symbol otherwise) {
 Symbol guard=get_thm(fact)->x;ThmBody e=view(get_thm(fact)->y,equality_axioms.Eq);
 Theorem selected=eq_conditional_select(fact);
 Theorem t=proof_symm(ite_same_then(guard,e.x,e.y,otherwise));
 return chain(t,ite_rewrite(proof_refl(guard),selected,proof_refl(otherwise)));
}
static Theorem successor_normal(DefinitionState*s,Symbol x) {
 Symbol norm=require_to_nat(s),su=require_natural_successor(s),sx=unary(su,X);
 Theorem t=four_color_structural_law(s,"nat-normal-successor",unary(norm,sx),sx);
 return proof_equation(proof_template_instantiate(t,x,Y));
}
Theorem four_color_at_tail(DefinitionState*s,Symbol lhs,Symbol rhs) {
 Symbol at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
  cons=require_list_cons(s),len=require_list_length(s),norm=require_to_nat(s),toList=require_to_list(s),
  su=require_natural_successor(s),graph=require_graph_apply(s),a=boolean.P0,b=boolean.P1,
  size=unary(len,b),n=unary(norm,Y),word=term(cons,a,b),sy=unary(su,Y),sl=unary(su,size);
 Theorem values=list_truth(s,"list-cons-tail-value",X,n);
 Theorem length=list_equation(s,"list-cons-length",a,b),index=successor_normal(s,Y),size_next=successor_normal(s,size);
 Theorem size_normal=exact(apply(arithmetic(s,"to-nat-identity",size,Y),list_truth(s,"list-length-natural",b,Y)));
 Theorem list_normal=exact(apply(list_truth(s,"to-list-identity",word,Y),list_truth(s,"list-cons-valid",a,b)));
 Theorem id=exact(arithmetic(s,"to-nat-idempotent",Y,Y));
 Symbol sx=unary(su,X),nx=unary(norm,X),ny=unary(norm,Y);
 Theorem order=four_color_structural_law(s,"lt-successors",term(lt,sx,unary(su,Y)),term(lt,nx,ny));
 order=proof_equation(proof_template_instantiate(order,Y,size));
 FolOperator ops[]={{at,0,2},{lt,0,2},{cons,0,2},{len,0,1},{norm,0,1},{toList,0,1},{su,0,1},{graph,0,2}};FolFold folds[8];
 fol_operators_begin(folds,8,ops);
 // Identify the two bounds, including normalization of the list length.
 Symbol named_length=unary(len,word);
 if(named_length!=get_thm(length)->out) {
  FolFold cons_view;fol_unfold_begin(&cons_view,cons);
  length=chain(fol_equal(named_length,get_thm(length)->out),length);
  fol_fold_end(&cons_view);
 }
 if(get_thm(length)->f!=sl) {
  FolFold successor_view;fol_unfold_begin(&successor_view,su);
  length=chain(length,fol_equal(get_thm(length)->f,sl));
  fol_fold_end(&successor_view);
 }
 Theorem condition=proof_congruence(sets.In,index,length);
 Theorem left_order=opened(lt,sy,sl);
 ThmBody test=view(get_thm(left_order)->f,sets.In);
 Symbol normal_next=get_thm(size_next)->out;
 if(test.y!=normal_next) {
  FolFold successor_view;fol_unfold_begin(&successor_view,su);
  Theorem cast=fol_equal(test.y,normal_next);
  fol_fold_end(&successor_view);
  left_order=chain(left_order,proof_congruence(sets.In,proof_refl(test.x),cast));
 }
 left_order=chain(left_order,proof_congruence(sets.In,proof_refl(sy),size_next));
 if(get_thm(condition)->f!=get_thm(left_order)->f) {
  ThmBody from=view(get_thm(condition)->f,sets.In),into=view(get_thm(left_order)->f,sets.In);
  FolFold successor_view;fol_unfold_begin(&successor_view,su);
  Theorem first=fol_equal(from.x,into.x),second=fol_equal(from.y,into.y);
  fol_fold_end(&successor_view);
  condition=chain(condition,proof_congruence(sets.In,first,second));
 }
 condition=chain(chain(condition,proof_symm(left_order)),order);
 condition=chain(condition,opened(lt,n,unary(norm,size)));
 Theorem twice=chain(exact(arithmetic(s,"to-nat-idempotent",size,Y)),size_normal);
 condition=chain(condition,proof_congruence(sets.In,proof_refl(n),twice));
 Symbol guard=set_in(n,size);
 // The true branch is the ordinary cons value; the false branch stays zero.
 Theorem output=opened(at,word,sy);ThmBody select=view(get_thm(output)->f,conditional.Ite),branches=view(select.y,boolean.Pair);
 output=chain(output,ite_rewrite(condition,proof_refl(branches.x),proof_refl(boolean.False)));
 Theorem normalized=proof_congruence(graph,list_normal,index);
 normalized=chain(normalized,proof_congruence(graph,proof_refl(word),opened(su,Y,Y)));
 ThmBody implication=view(get_thm(values)->f,boolean.Impl),eq=view(implication.y,equality_axioms.Eq);
 Theorem equality=proof_congruence(equality_axioms.Eq,proof_symm(normalized),proof_refl(eq.y));
 values=logic_rewrite(proof_as_application(values,boolean.Impl,implication.x,implication.y),equality);
 theory_require(get_thm(values)->x==guard,"cons access bound");
 output=chain(output,selected_branch(values,boolean.False));
 Theorem target=opened(at,b,n);
 target=chain(target,ite_rewrite(proof_congruence(sets.In,id,proof_refl(size)),
    proof_congruence(graph,proof_refl(unary(toList,b)),id),proof_refl(boolean.False)));
 output=chain(output,proof_symm(target));
 output=chain(chain(fol_equal(lhs,get_thm(output)->out),output),fol_equal(get_thm(output)->f,rhs));
 fol_operators_end(folds,8);return output;
}

/* Common-prefix translation handles the bound in both directions. Merely
 * proving the value under a valid index would miss the zero fallback. */
static Theorem derive_concat_right(DefinitionState*s,Symbol lhs,Symbol rhs) {
 Symbol at=four_color_structure_require(s,SC_AT),add=four_color_structure_require(s,SC_ADD),
  cat=require_list_concat(s),len=require_list_length(s),norm=require_to_nat(s),toList=require_to_list(s),
  sum=require_integer_add(s),graph=require_graph_apply(s),a=boolean.P0,b=boolean.P1,
  l=unary(len,a),m=unary(len,b),n=unary(norm,Y),word=term(cat,a,b),index=term(add,l,Y),u=term(sum,l,n);
 Theorem ln=list_truth(s,"list-length-natural",a,Y),mn=list_truth(s,"list-length-natural",b,Y),nn=arithmetic(s,"to-nat-closed",Y,Y);
 Theorem bridge=exact(apply(four_color_add_natural(s,l,Y),ln));
 Theorem interval=apply(arithmetic(s,"natural-add-interval",l,n),
   logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,ln),logic_from_truth(boolean.True,nn))));
 Theorem un=logic_close(logic_and_left(logic_from_truth(boolean.True,interval)));
 Theorem unorm=exact(apply(arithmetic(s,"to-nat-identity",u,Y),un));
 Theorem normalized=chain(proof_diagonal_congruence(norm,bridge),unorm);
 Theorem length=list_equation(s,"list-concat-length",a,b);
 Theorem list_normal=exact(apply(list_truth(s,"to-list-identity",word,Y),list_truth(s,"list-concat-valid",a,b)));
 Theorem bounds=arithmetic(s,"natural-add-membership",term(boolean.Pair,n,m),l);
 Theorem facts=bool_implications_conjoin(logic_from_truth(boolean.True,nn),logic_from_truth(boolean.True,mn));
 facts=logic_close(bool_implications_conjoin(facts,logic_from_truth(boolean.True,ln)));
 bounds=exact(apply(bounds,facts));
 Theorem values=list_truth(s,"list-concat-right-value",X,n);
 FolOperator ops[]={{at,0,2},{add,0,2},{cat,0,2},{len,0,1},{norm,0,1},{toList,0,1},{sum,0,2},{graph,0,2}};FolFold folds[8];
 fol_operators_begin(folds,8,ops);
 /* A saved length rule can retain the graph view of concatenation. Align
  * that one constructor before substituting the length into the index test. */
 Symbol named_length=unary(len,word);
 if(named_length!=get_thm(length)->out) {
  FolFold concat_view;fol_unfold_begin(&concat_view,cat);
  length=chain(fol_equal(named_length,get_thm(length)->out),length);
  fol_fold_end(&concat_view);
 }
 Theorem output=opened(at,word,index);ThmBody select=view(get_thm(output)->f,conditional.Ite),branches=view(select.y,boolean.Pair);
 ThmBody test=view(select.x,sets.In);
 if(test.x!=get_thm(normalized)->out){
  FolFold add_view;fol_unfold_begin(&add_view,add);
  normalized=chain(fol_equal(test.x,get_thm(normalized)->out),normalized);
  fol_fold_end(&add_view);
 }
 Theorem condition=chain(proof_congruence(sets.In,normalized,length),bounds);
 output=chain(output,ite_rewrite(condition,proof_refl(branches.x),proof_refl(boolean.False)));
 Theorem evaluated=proof_congruence(graph,list_normal,normalized);
 ThmBody implication=view(get_thm(values)->f,boolean.Impl),eq=view(implication.y,equality_axioms.Eq);
 Theorem equality=proof_congruence(equality_axioms.Eq,proof_symm(evaluated),proof_refl(eq.y));
 values=logic_rewrite(proof_as_application(values,boolean.Impl,implication.x,implication.y),equality);
 output=chain(output,selected_branch(values,boolean.False));
 output=chain(output,proof_symm(opened(at,b,Y)));
 output=chain(chain(fol_equal(lhs,get_thm(output)->out),output),fol_equal(get_thm(output)->f,rhs));
 fol_operators_end(folds,8);return output;
}

/* The general lookup proof and the replay schemas share this actual theorem,
 * not two derivations of the same fixed right-offset interface. */
typedef struct {DefinitionState*s;Symbol lhs,rhs;} IndexLaw;
static Theorem build_concat_right(void*data) {
 IndexLaw*p=data;return derive_concat_right(p->s,p->lhs,p->rhs);
}
Theorem four_color_at_concat_right(DefinitionState*s,Symbol lhs,Symbol rhs) {
 IndexLaw request={s,lhs,rhs};
 return lemma_require("lemma.fourcolor.index.concat-right.v1",(ThmBody){lhs,rhs,X,Y},build_concat_right,&request);
}

static Theorem under_eq(Symbol g,Theorem e){return logic_from_truth(g,proof_equation(eq_introduce(e)));}
static Theorem use_guarded(Theorem rule,Theorem fact) {
 ThmBody p=view(get_thm(rule)->f,boolean.Impl);
 return logic_apply(logic_from_truth(get_thm(fact)->x,rule),fol_align_conclusion(fact,p.x));
}
static Theorem set_rule(DefinitionState*s,const char*name,Symbol a,Symbol b) {
 const DefinitionChallenge*c=set_theory_challenge(name);
 Theorem t=require_set_theory_theorem(s,c);Symbol f=definition_require(s,&c->recipe);
 t=chain(proof_equation(t),opened(f,X,Y));return proof_equation(proof_template_instantiate(t,a,b));
}
/* Natural-index evaluation under an actual membership fact. The false
 * branch remains present in the definition, and is eliminated only here. */
static Theorem at_inside(DefinitionState*s,Symbol word,Symbol n,Theorem normal,Theorem member) {
 Symbol at=four_color_structure_require(s,SC_AT),len=require_list_length(s),graph=require_graph_apply(s),tl=require_to_list(s);
 Symbol c=set_in(n,unary(len,word)),v=term(graph,unary(tl,word),n),g=get_thm(member)->x;
 Theorem d=opened(at,word,n);
 d=chain(d,ite_rewrite(proof_congruence(sets.In,normal,proof_refl(unary(len,word))),
    proof_congruence(graph,proof_refl(unary(tl,word)),normal),proof_refl(boolean.False)));
 Theorem selected=chain(ite_same_then(c,v,boolean.False,v),ite_diagonal(c,v));
 Theorem rule=conditional_predicate_with_round(conditional_selection(c,ite(c,v,boolean.False),v,selected),logic_proposition(c));
 if(get_thm(member)->y!=c){
  Theorem named=fol_match(get_thm(member)->y,c);
  if(named)member=logic_rewrite(member,named);
  else{
   FolFold concat_view;fol_unfold_begin(&concat_view,require_list_concat(s));
   member=fol_align_conclusion(member,c);
   fol_fold_end(&concat_view);
  }
 }
 return logic_eq_transitive(under_eq(g,d),bool_implication_transitive(member,rule));
}
Theorem four_color_at_concat(DefinitionState*s,Symbol lhs,Symbol rhs) {
 Symbol at=four_color_structure_require(s,SC_AT),add=four_color_structure_require(s,SC_ADD),sub=four_color_structure_require(s,SC_SUB),lt=four_color_structure_require(s,SC_LT),
  cat=require_list_concat(s),len=require_list_length(s),norm=require_to_nat(s),nat=require_natural(s),tl=require_to_list(s),sum=require_integer_add(s),graph=require_graph_apply(s),succ=require_successor(s),
  a=boolean.P0,b=boolean.P1,l=unary(len,a),m=unary(len,b),n=unary(norm,Y),word=term(cat,a,b),c=set_in(n,l),nc=unary(boolean.Not,c);
 Theorem cancellation=four_color_subtract_sum(s,X,Y);
 Theorem right=four_color_structural_law(s,"at-concat-right",term(at,word,term(add,l,Y)),term(at,b,Y));
 Theorem ln=list_truth(s,"list-length-natural",a,Y),mn=list_truth(s,"list-length-natural",b,Y),nn=arithmetic(s,"to-nat-closed",Y,Y);
 Theorem normal=exact(arithmetic(s,"to-nat-idempotent",Y,Y));
 Theorem lnormal=exact(apply(arithmetic(s,"to-nat-identity",l,Y),ln));
 Theorem partition=arithmetic(s,"natural-add-interval",l,m),remainder=arithmetic(s,"natural-add-remainder",n,l);
 Theorem nextnumber=set_rule(s,"nat-successor",n,Y),natmember=set_rule(s,"nat-member",X,Y);
 Theorem length=list_equation(s,"list-concat-length",a,b);
 Theorem listnormal=exact(apply(list_truth(s,"to-list-identity",word,Y),list_truth(s,"list-concat-valid",a,b)));
 Theorem values=list_truth(s,"list-concat-left-value",X,n);
 (void)four_color_add_natural(s,X,Y);
 FolOperator ops[]={{at,0,2},{add,0,2},{sub,0,2},{cat,0,2},{len,0,1},{norm,0,1},{nat,0,1},{tl,0,1},{sum,0,2},{graph,0,2},{succ,0,1}};FolFold folds[11];fol_operators_begin(folds,11,ops);
 // First interval: lift membership in the prefix through its union with
 // the translated suffix, then use the ordinary left-value law.
 Theorem part=use_guarded(partition,bool_implications_conjoin(logic_from_truth(c,ln),logic_from_truth(c,mn)));
 Theorem union_eq=logic_and_left(logic_and_right(part));
 ThmBody un=view(view(get_thm(union_eq)->y,equality_axioms.Eq).x,sets.Union2);
 Theorem inside=logic_or_intro(logic_assume(c),set_in(n,un.y),false);
 inside=logic_rewrite_reverse(inside,set_union2_membership(n,l,un.y));
 inside=logic_eq_rewrite(inside,logic_eq_argument(sets.In,union_eq,n,true));
 Symbol joined_length=view(get_thm(inside)->y,sets.In).y;
 if(get_thm(length)->f!=joined_length){
  FolFold add_body;fol_unfold_begin(&add_body,sum);
  length=chain(length,fol_equal(get_thm(length)->f,joined_length));
  fol_fold_end(&add_body);
 }
 inside=fol_rewrite_reverse(inside,proof_congruence(sets.In,proof_refl(n),length));
 Theorem yes=at_inside(s,word,n,normal,inside);
 yes=logic_eq_transitive(yes,under_eq(c,proof_congruence(graph,listnormal,proof_refl(n))));
 yes=logic_eq_transitive(yes,use_guarded(values,logic_assume(c)));
 yes=logic_eq_transitive(yes,logic_eq_symmetry(at_inside(s,a,n,normal,logic_assume(c))));
 // Second interval: a bounded natural witness gives n=l+k. The total
 // right-offset law already covers k beyond the suffix's domain.
 Theorem facts=bool_implications_conjoin(logic_from_truth(nc,nn),logic_from_truth(nc,ln));
 Theorem ex=use_guarded(remainder,bool_implications_conjoin(facts,logic_assume(nc)));
 Symbol k=fol_witness(get_thm(ex)->y,true);
 Theorem picked=fol_exists_eliminate(ex),inside_k=logic_and_left(picked),decomp=logic_and_right(picked);
 decomp=fol_align_conclusion(decomp,eq_value(n,term(sum,l,k)));
 Theorem ns=use_guarded(nextnumber,logic_from_truth(nc,nn));
 Theorem km=proof_equation(proof_template_instantiate(natmember,unary(succ,n),k));
 Theorem kn=use_guarded(km,bool_implications_conjoin(ns,inside_k));
 Theorem knormal=use_guarded(arithmetic(s,"to-nat-identity",k,Y),kn);
 Theorem bridge=use_guarded(four_color_add_natural(s,l,k),logic_from_truth(nc,ln));
 bridge=logic_eq_transitive(bridge,fol_object_congruence(knormal,term(sum,ctx_lift(l),context.Bvar0)));
 Theorem no=fol_object_congruence(logic_eq_transitive(decomp,logic_eq_symmetry(bridge)),term(at,ctx_lift(word),context.Bvar0));
 Theorem right_at=proof_equation(proof_template_instantiate(right,X,k));
 no=logic_eq_transitive(no,under_eq(nc,right_at));
 Theorem diff=fol_object_congruence(decomp,term(sub,context.Bvar0,ctx_lift(l)));
 Theorem cancel_at=proof_equation(proof_template_instantiate(cancellation,l,k));
 diff=logic_eq_transitive(diff,use_guarded(cancel_at,bool_implications_conjoin(kn,logic_from_truth(nc,ln))));
 diff=fol_object_congruence(diff,term(at,ctx_lift(b),context.Bvar0));
 no=logic_eq_transitive(no,logic_eq_symmetry(diff));
 // Merge the two guarded equalities directly in ite form.
 Symbol left=term(at,word,n),other=term(at,b,term(sub,n,l));
 Theorem collapsed=chain(proof_symm(ite_swap(c,other,left)),eq_conditional_select(logic_eq_symmetry(no)));
 Theorem result=chain(proof_symm(collapsed),selected_branch(yes,other));
 // Raw Y and toNat(Y) have the same total accessor; normalize the test too.
 Theorem normalized=opened(at,word,n);
 normalized=chain(normalized,ite_rewrite(proof_congruence(sets.In,normal,proof_refl(unary(len,word))),
    proof_congruence(graph,proof_refl(unary(tl,word)),normal),proof_refl(boolean.False)));
 normalized=chain(opened(at,word,Y),proof_symm(normalized));
 result=chain(normalized,result);
 Theorem condition=chain(opened(lt,n,l),proof_congruence(sets.In,proof_refl(n),lnormal));
 result=chain(result,ite_rewrite(proof_symm(condition),proof_refl(term(at,a,n)),proof_refl(other)));
 result=chain(chain(fol_equal(lhs,get_thm(result)->out),result),fol_equal(get_thm(result)->f,rhs));
 fol_operators_end(folds,11);return result;
}
