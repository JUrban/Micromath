/* Semantic weighted matching transport. These are local graph/value rules,
 * independent of the compiler's order of visiting chords or matchings. */
#include "internal.h"
#include "matching-folds.h"
#include "definitions/four-color/matching-code.h"
#include "definitions/four-color/masks.h"
#include "definitions/lists.h"
#include "definitions/functions.h"
#include "definitions/set-theory.h"
#include "prover/lists/theorems.h"
#include "prover/arithmetic/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/sets/graphs.h"
#include "prover/sets/algebra.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/logic/boolean-prover.h"
#include "prover/core/profile.h"

typedef struct {
 DefinitionState*s;Symbol at,graph,norm,nat,normal,add,shift,conj,chord,reverse,rows;
} Weights;
static Theorem chain(Theorem a,Theorem b){
 if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
 return proof_trans(a,b);
}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem exact(Theorem t){
 t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));
}
static Theorem qchain(Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));
 return logic_eq_transitive(a,b);
}
static Theorem use(Theorem law,Theorem premise){
 law=proof_equation(law);ThmBody h=view(get_thm(law)->f,boolean.Impl);
 return logic_apply(logic_from_truth(get_thm(premise)->x,law),fol_align_conclusion(premise,h.x));
}
static Theorem named(Weights*c,unsigned family,const char*name,Symbol x,Symbol y){
 const DefinitionChallenge*d=family==0?four_color_finitary_challenge(name):family==1?arithmetic_challenge(name):set_theory_challenge(name);
 theory_require(d!=NULL,"matching weight prerequisite");
 Theorem t=family==0?require_four_color_finitary_theorem(c->s,d):family==1?require_arithmetic_theorem(c->s,d):require_set_theory_theorem(c->s,d);
 t=chain(proof_equation(t),opened(definition_require(c->s,&d->recipe),X,Y));
 return proof_equation(proof_template_instantiate(t,x,y));
}
static Weights setup(DefinitionState*s){
 Weights c={.s=s,.at=require_graph_apply(s),.graph=require_function_graph(s),.norm=require_to_list(s),
  .nat=require_natural(s),.normal=require_to_nat(s),.add=require_integer_add(s),.shift=require_natural_shift(s),
  .conj=require_graph_conjugate(s),.chord=require_color_matching_chord(s),.reverse=require_color_reverse_index(s),
  .rows=require_color_chord_rows_tail(s)};return c;
}
static Theorem arg(Symbol op,Theorem eq,Symbol fixed,bool second){
 return fol_object_congruence(eq,term(op,second?ctx_lift(fixed):context.Bvar0,second?context.Bvar0:ctx_lift(fixed)));
}
static Theorem map(Symbol op,Theorem eq){return fol_object_congruence(eq,unary(op,context.Bvar0));}
static Theorem value_congruence(Theorem eq,Symbol body){
 ThmBody e=*get_thm(eq);
 Theorem t=proof_congruence(context.Let,eq,proof_refl(body));
 return chain(chain(proof_symm(fol_value(e.out,body)),t),fol_value(e.f,body));
}
/* The graph library deliberately uses raw application. Open the small named
 * wrapper at this boundary, never the graph construction or its predicates. */
static Theorem apply_view(Weights*c,Symbol f,Symbol i){
 Theorem t=opened(c->at,f,i);return chain(t,fol_equal(get_thm(t)->f,fun_apply(f,i)));
}
static Theorem graph_value(Weights*c,Symbol n,Symbol body,Symbol i,Theorem member){
 Symbol g=get_thm(member)->x,graph=term(c->graph,n,body);
 Theorem t=use(proof_equation(fun_graph_value(c->s,n,body,i)),member);
 return qchain(qchain(under(g,apply_view(c,graph,i)),t),under(g,fol_value(i,body)));
}
static Theorem shift_value(Weights*c,Symbol n,Symbol offset,Symbol i,Theorem nn,Theorem no,Theorem member){
 Symbol g=get_thm(member)->x,f=term(c->shift,n,offset);
 Theorem normalN=use(named(c,1,"to-nat-identity",n,Y),nn),normalO=use(named(c,1,"to-nat-identity",offset,Y),no);
 Theorem def=opened(c->shift,n,offset);ThmBody graph=view(get_thm(def)->f,c->graph);
 Theorem inside=fol_eq_rewrite_bounded(member,arg(sets.In,logic_eq_symmetry(normalN),i,true),NULL);
 Theorem t=qchain(under(g,proof_congruence(c->at,def,proof_refl(i))),graph_value(c,graph.x,graph.y,i,inside));
 t=qchain(t,arg(c->add,normalO,i,false));
 return fol_align_conclusion(t,eq_value(term(c->at,f,i),term(c->add,offset,i)));
}
static Theorem selected(Symbol condition,Symbol a,Symbol b,bool yes){
 Symbol gate=yes?condition:unary(boolean.Not,condition);Theorem t;
 if(yes)t=chain(ite_same_then(condition,a,b,a),ite_diagonal(condition,a));
 else {
  t=ite_rewrite(proof_refl(gate),proof_symm(ite_swap(condition,b,a)),proof_refl(b));
  t=chain(chain(t,ite_same_then(gate,b,a,b)),ite_diagonal(gate,b));
 }
 return conditional_predicate_with_round(conditional_selection(gate,ite(condition,a,b),yes?a:b,t),logic_proposition(gate));
}
static Symbol weight(Weights*c,Symbol a,Symbol b,Symbol distance){
 Symbol x=unary(boolean.P0,a),y=unary(boolean.P0,b),
  same=term(boolean.Or,both(x,y),both(unary(boolean.Not,x),unary(boolean.Not,y)));
 return both(same,unary(boolean.P0,term(c->rows,unary(boolean.P1,a),distance)));
}
static Symbol chord(Weights*c,Symbol ports,Symbol i,Symbol j){
 return ite(set_in(i,j),weight(c,term(c->at,ports,i),term(c->at,ports,j),term(c->reverse,j,i)),boolean.True);
}
Theorem four_color_matching_chord_shift(DefinitionState*s){
 Weights c=setup(s);Symbol word=boolean.P0,m=boolean.P1,n=unary(boolean.P0,Y),
  offset=unary(boolean.P0,unary(boolean.P1,Y)),i=unary(boolean.P1,unary(boolean.P1,Y)),
  permutation=term(require_permutation_on(s),n,m),
  g=both(both(unary(c.nat,n),unary(c.nat,offset)),both(permutation,set_in(i,n))),
  f=term(c.shift,n,offset),translated=term(c.conj,f,m),j=term(c.at,m,i),
  oi=term(c.add,offset,i),oj=term(c.add,offset,j),ports=unary(c.norm,word),
  body=term(c.at,ctx_lift(ports),term(c.add,ctx_lift(offset),context.Bvar0)),
  slice=term(c.graph,n,body),localPorts=unary(c.norm,slice);
 const char*as[]={"to-nat-identity","natural-shift-properties","natural-add-membership"};
 for(unsigned k=0;k<3;++k)(void)named(&c,1,as[k],X,Y);
 (void)named(&c,2,"nat-member",X,Y);(void)named(&c,0,"color-reverse-index-offset",X,Y);
 (void)list_truth(s,"list-graph-shape",X,Y);(void)list_truth(s,"to-list-identity",X,Y);
 (void)fun_conjugate_value(X,Y,X);(void)fun_apply_range(X,Y);(void)fun_graph_value(s,X,Y,X);
 FolOperator ops[]={{c.at,0,2},{c.graph,2,2},{c.norm,0,1},{c.nat,0,1},{c.normal,0,1},{c.add,0,2},
  {c.shift,0,2},{c.conj,0,2},{c.chord,0,2},{c.reverse,0,2},{c.rows,0,2}};
 FolFold scopes[11];fol_operators_begin(scopes,11,ops);
 Theorem nn=logic_extract(g,unary(c.nat,n)),no=logic_extract(g,unary(c.nat,offset)),member=logic_extract(g,set_in(i,n));
 Theorem perm=fol_rewrite(logic_extract(g,permutation),opened(require_permutation_on(s),n,m));
 Theorem inj=logic_and_left(perm),fields=logic_and_right(perm),
  dom=fol_align_conclusion(logic_and_left(fields),eq_value(fun_domain(m),n)),
  range=fol_align_conclusion(logic_and_right(fields),eq_value(fun_image(m),n));
 Theorem function=logic_and_left(fol_rewrite(inj,opened(require_injective_function(s),m,m)));
 function=fol_align_conclusion(function,fun_function(m));
 Theorem domainMember=fol_eq_rewrite_bounded(member,arg(sets.In,logic_eq_symmetry(dom),i,true),NULL);
 Theorem mate=use(proof_equation(fun_apply_range(m,i)),bool_implications_conjoin(function,domainMember));
 mate=fol_eq_rewrite_bounded(mate,arg(sets.In,range,fun_apply(m,i),true),NULL);
 mate=fol_rewrite_reverse(mate,proof_congruence(sets.In,apply_view(&c,m,i),proof_refl(n)));
 Theorem ni=use(named(&c,2,"nat-member",n,i),bool_implications_conjoin(nn,member)),
  nj=use(named(&c,2,"nat-member",n,j),bool_implications_conjoin(nn,mate));

 /* Conjugation transports the observed mate. No enumeration of graph pairs. */
 Theorem shift=logic_from_truth(g,named(&c,1,"natural-shift-properties",n,offset)),
  shiftInj=logic_and_left(shift),shiftDom=logic_and_left(logic_and_right(shift)),
  normalN=use(named(&c,1,"to-nat-identity",n,Y),nn);
 shiftDom=qchain(fol_align_conclusion(shiftDom,eq_value(fun_domain(f),unary(c.normal,n))),normalN);
 Theorem inShift=fol_eq_rewrite_bounded(member,arg(sets.In,logic_eq_symmetry(shiftDom),i,true),NULL);
 Theorem transported=use(proof_equation(fun_conjugate_value(f,m,i)),bool_implications_conjoin(shiftInj,inShift));
 Symbol rawConj=fun_conjugate(f,m),fi=term(c.at,f,i);
 FolFold rawGraph,rawApply;fol_unfold_begin(&rawGraph,c.graph);fol_unfold_begin(&rawApply,c.at);
 Theorem conjView=opened(c.conj,f,m);
 conjView=chain(conjView,fol_equal(get_thm(conjView)->f,rawConj));
 fol_fold_end(&rawApply);fol_fold_end(&rawGraph);
 /* Align just the named application wrappers; the conjugated graph stays folded. */
 Theorem namedTransport=fol_align_conclusion(transported,eq_value(fun_apply(rawConj,fun_apply(f,i)),fun_apply(f,fun_apply(m,i))));
 Theorem rawLeft=chain(proof_congruence(c.at,conjView,proof_refl(fi)),apply_view(&c,rawConj,fi));
 rawLeft=chain(rawLeft,value_congruence(apply_view(&c,f,i),fun_apply(ctx_lift(rawConj),context.Bvar0)));
 Theorem rawRight=chain(apply_view(&c,f,j),value_congruence(apply_view(&c,m,i),fun_apply(ctx_lift(f),context.Bvar0)));
 namedTransport=qchain(qchain(under(g,rawLeft),namedTransport),under(g,proof_symm(rawRight)));
 Theorem vi=shift_value(&c,n,offset,i,nn,no,member),vj=shift_value(&c,n,offset,j,nn,no,mate);
 Theorem mates=qchain(qchain(arg(c.at,logic_eq_symmetry(vi),translated,true),namedTransport),vj);

 Theorem valid=logic_and_left(use(list_truth(s,"list-graph-shape",n,body),nn)),
  normalized=use(list_truth(s,"to-list-identity",slice,Y),valid);
 Theorem a=qchain(arg(c.at,normalized,i,false),graph_value(&c,n,body,i,member)),
  b=qchain(arg(c.at,normalized,j,false),graph_value(&c,n,body,j,mate));
 Theorem order=use(named(&c,1,"natural-add-membership",term(boolean.Pair,i,j),offset),
  bool_implications_conjoin(bool_implications_conjoin(ni,nj),no));
 Symbol test=set_in(i,j),l=chord(&c,localPorts,i,j),r=chord(&c,ports,oi,oj);
 Theorem cases[2];
 for(unsigned k=0;k<2;++k){
  bool yes=k==0;Symbol gate=yes?test:unary(boolean.Not,test),h=both(g,gate);
  Symbol ld=term(c.reverse,j,i),rd=term(c.reverse,oj,oi),
   la=term(c.at,localPorts,i),lb=term(c.at,localPorts,j),ra=term(c.at,ports,oi),rb=term(c.at,ports,oj),
   lw=weight(&c,la,lb,ld),rw=weight(&c,ra,rb,rd);
  Theorem lhs=bool_implication_transitive(logic_and_right(logic_assume(h)),selected(test,lw,boolean.True,yes));
  Theorem condition=logic_and_right(logic_assume(h));
  Theorem direction=logic_weaken(h,order);if(!yes)direction=map(boolean.Not,direction);
  condition=fol_eq_rewrite_bounded(condition,logic_eq_symmetry(direction),NULL);
  Theorem rhs=bool_implication_transitive(condition,selected(set_in(oi,oj),rw,boolean.True,yes));
  if(yes){
   Theorem distance=use(named(&c,0,"color-reverse-index-offset",term(boolean.Pair,j,i),offset),
    bool_implications_conjoin(bool_implications_conjoin(logic_weaken(h,nj),logic_weaken(h,no)),logic_and_right(logic_assume(h))));
   Theorem first=fol_object_congruence(logic_weaken(h,a),weight(&c,context.Bvar0,ctx_lift(lb),ctx_lift(ld))),
    second=fol_object_congruence(logic_weaken(h,b),weight(&c,ctx_lift(ra),context.Bvar0,ctx_lift(ld))),
    third=fol_object_congruence(logic_eq_symmetry(distance),weight(&c,ctx_lift(ra),ctx_lift(rb),context.Bvar0));
   lhs=qchain(lhs,qchain(qchain(first,second),third));
  }
  cases[k]=qchain(lhs,logic_eq_symmetry(rhs));
  cases[k]=fol_align_conclusion(cases[k],eq_value(l,r));
 }
 Theorem weights=logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(test))),cases[0],cases[1]);
 Theorem left=opened(c.chord,term(boolean.Pair,slice,m),i);
 left=chain(left,fol_equal(get_thm(left)->f,l));
 Theorem right=opened(c.chord,term(boolean.Pair,word,translated),oi);
 Theorem changed=fol_object_congruence(mates,chord(&c,ctx_lift(ports),ctx_lift(oi),context.Bvar0));
 changed=fol_align_conclusion(changed,eq_value(get_thm(right)->f,r));
 Theorem result=qchain(qchain(under(g,left),weights),logic_eq_symmetry(qchain(under(g,right),changed)));
 fol_operators_end(scopes,11);return result;
}

Theorem four_color_matching_product_shift(DefinitionState*s){
 Weights c=setup(s);Symbol word=boolean.P0,m=boolean.P1,n=unary(boolean.P0,Y),offset=unary(boolean.P1,Y),
  perm=term(require_permutation_on(s),n,m),g=both(both(unary(c.nat,n),unary(c.nat,offset)),perm),
  translated=term(c.conj,term(c.shift,n,offset),m),
  sliceBody=term(c.at,ctx_lift(unary(c.norm,word)),term(c.add,ctx_lift(offset),context.Bvar0)),
  slice=term(c.graph,n,sliceBody),fold=require_natural_and_fold(s),
  local=term(c.chord,term(boolean.Pair,ctx_lift(slice),ctx_lift(m)),context.Bvar0),
  shifted=term(c.chord,term(boolean.Pair,ctx_lift(word),ctx_lift(translated)),term(c.add,ctx_lift(offset),context.Bvar0));
 Theorem folded=four_color_matching_product_fold(s);
 (void)named(&c,0,"color-matching-chord-shift",X,Y);
 (void)named(&c,1,"to-nat-identity",X,Y);
 (void)list_truth(s,"list-graph-shape",X,Y);
 (void)list_truth(s,"natural-and-fold-congruence",X,Y);
 FolOperator ops[]={{c.at,0,2},{c.graph,2,2},{c.norm,0,1},{c.nat,0,1},{c.normal,0,1},{c.add,0,2},
  {c.shift,0,2},{c.conj,0,2},{c.chord,0,2},{fold,2,2},{require_color_matching_product(s),0,2},{require_list_length(s),0,1}};
 FolFold scopes[12];fol_operators_begin(scopes,12,ops);
 Theorem nn=logic_extract(g,unary(c.nat,n)),no=logic_extract(g,unary(c.nat,offset)),
  permutation=logic_extract(g,perm),normal=use(named(&c,1,"to-nat-identity",n,Y),nn),
  length=logic_and_right(use(list_truth(s,"list-graph-shape",n,sliceBody),nn));
 Theorem rule=proof_equation(list_truth(s,"natural-and-fold-congruence",n,term(boolean.Pair,local,shifted)));
 Symbol all=view(get_thm(rule)->f,boolean.Impl).x,w=fol_witness(all,false);
 ThmBody item=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
 Symbol h=both(g,item.x);
 Theorem member=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(w,unary(c.normal,n)));
 member=fol_eq_rewrite_bounded(member,arg(sets.In,logic_weaken(h,normal),w,true),NULL);
 Theorem premise=bool_implications_conjoin(bool_implications_conjoin(logic_weaken(h,nn),logic_weaken(h,no)),
  bool_implications_conjoin(logic_weaken(h,permutation),member));
 Theorem point=use(named(&c,0,"color-matching-chord-shift",X,term(boolean.Pair,n,term(boolean.Pair,offset,w))),premise);
 point=fol_align_conclusion(point,item.y);
 Theorem equal=use(rule,fol_all_intro(all,logic_curry(point)));
 Theorem start=proof_equation(proof_template_instantiate(folded,slice,m));
 Theorem count=fol_object_congruence(length,term(fold,context.Bvar0,ctx_comp(local,ctx_keep(context.Tail))));
 Theorem result=qchain(qchain(under(g,start),count),equal);
 fol_operators_end(scopes,12);return result;
}

static Symbol shifted_product(Weights*c,Symbol data,Symbol offset,Symbol count){
 Symbol body=term(c->chord,ctx_lift(data),term(c->add,ctx_lift(offset),context.Bvar0));
 return term(require_natural_and_fold(c->s),count,body);
}
/* The second argument binds a list index. Rebase its free data while keeping
 * that index, rather than lifting the complete binder body. */
static Theorem fold_count(Weights*c,Theorem count,Symbol body){
 return fol_object_congruence(count,term(require_natural_and_fold(c->s),context.Bvar0,
  ctx_comp(body,ctx_keep(context.Tail))));
}
static Theorem successor_left(Weights*c,Symbol n,Theorem number){
 Theorem t=arithmetic_natural_successor_add(c->s,number);
 return qchain(t,under(get_thm(number)->x,exact(named(c,1,"int-add-comm",n,boolean.True))));
}
Theorem four_color_matching_product_cut(DefinitionState*s){
 Weights c=setup(s);Symbol a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),succ=require_successor(s),
  j=term(c.add,boolean.True,a),sj=unary(succ,j),len=require_list_length(s),fold=require_natural_and_fold(s),
  count=eq_value(unary(len,boolean.P0),term(c.add,sj,b)),returning=eq_value(term(c.at,boolean.P1,j),boolean.False),
  g=both(both(unary(c.nat,a),unary(c.nat,b)),both(count,returning)),
  p=term(c.chord,ctx_lift(X),context.Bvar0),first=term(c.chord,X,boolean.False),
  inner=shifted_product(&c,X,boolean.True,a),outer=shifted_product(&c,X,sj,b);
 Theorem folded=four_color_matching_product_fold(s);
 const char*ls[]={"natural-and-fold-split","natural-and-fold-successor","natural-and-fold-head","natural-and-fold-congruence"};
 for(unsigned k=0;k<4;++k)(void)list_truth(s,ls[k],X,Y);
 (void)named(&c,0,"color-matching-chord-zero-mate",X,Y);
 (void)named(&c,1,"to-nat-identity",X,Y);(void)named(&c,1,"int-add-comm",X,Y);
 (void)named(&c,1,"natural-add-interval",X,Y);
 (void)named(&c,2,"nat-zero",X,Y);(void)named(&c,2,"nat-successor",X,Y);(void)named(&c,2,"nat-member",X,Y);
 (void)arithmetic_natural_successor_add(s,logic_assume(unary(c.nat,X)));
 (void)arithmetic_successor_zero(s);
 FolOperator ops[]={{c.at,0,2},{c.nat,0,1},{c.normal,0,1},{c.add,0,2},{succ,0,1},
  {c.chord,0,2},{fold,2,2},{len,0,1},{require_color_matching_product(s),0,2}};
 FolFold scopes[9];fol_operators_begin(scopes,9,ops);
 proof_profile_enter("matching product cut: index facts");
 Theorem na=logic_extract(g,unary(c.nat,a)),nb=logic_extract(g,unary(c.nat,b)),
  nzero=logic_from_truth(g,named(&c,2,"nat-zero",X,Y)),
  none=use(named(&c,2,"nat-successor",boolean.False,Y),nzero);
 none=fol_rewrite(none,proof_diagonal_congruence(c.nat,arithmetic_successor_zero(s)));
 Theorem nj=logic_and_left(use(named(&c,1,"natural-add-interval",boolean.True,a),bool_implications_conjoin(none,na))),
  nsj=use(named(&c,2,"nat-successor",j,Y),nj),
  normalJ=use(named(&c,1,"to-nat-identity",sj,Y),nsj),normalB=use(named(&c,1,"to-nat-identity",b,Y),nb);
 proof_profile_leave();proof_profile_enter("matching product cut: split");
 /* Split after the returning endpoint j. The final factor of this prefix
  * is neutral because its mate is zero; the head is the first chord. */
 proof_profile_enter("matching product cut: split entry");
 Theorem start=proof_equation(proof_template_instantiate(folded,boolean.P0,boolean.P1));
 /* The product theorem carries (word,matching) explicitly; this consumer
  * uses X. Compare the chord definitions once, before lifting into the fold.
  * Letting generic matching discover this inside naturalAndFold unfolds
  * its recursion unnecessarily. No pair eta is asserted. */
 ThmBody startFold=view(get_thm(start)->f,fold),startChord=view(startFold.y,c.chord);
 Theorem dataView=chain(opened(c.chord,startChord.x,startChord.y),
  proof_symm(opened(c.chord,ctx_lift(X),context.Bvar0)));
 start=chain(start,proof_congruence(fold,proof_refl(startFold.x),dataView));
 Theorem result=qchain(under(g,start),fold_count(&c,logic_extract(g,count),p));
 proof_profile_leave();proof_profile_enter("matching product cut: split count");
 Theorem total=qchain(arg(c.add,normalJ,unary(c.normal,b),false),arg(c.add,normalB,sj,true));
 result=qchain(result,fold_count(&c,logic_eq_symmetry(total),p));
 proof_profile_leave();proof_profile_enter("matching product cut: split law");
 Theorem split=list_equation(s,"natural-and-fold-split",term(boolean.Pair,sj,b),p);
 result=qchain(result,under(g,split));
 proof_profile_leave();proof_profile_enter("matching product cut: split normal forms");
 Symbol normsj=unary(c.normal,sj),normb=unary(c.normal,b),
  offsetPair=term(boolean.Pair,normsj,normb);
 Theorem left=fold_count(&c,normalJ,p),pair=logic_eq_congruence(boolean.Pair,normalJ,normalB);
 Theorem right=fol_object_congruence(pair,shifted_product(&c,ctx_lift(X),unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)));
 right=fol_align_conclusion(right,eq_value(shifted_product(&c,X,unary(boolean.P0,offsetPair),unary(boolean.P1,offsetPair)),outer));
 result=qchain(result,logic_eq_congruence(boolean.And,left,right));
 proof_profile_leave();
 proof_profile_leave();proof_profile_enter("matching product cut: neutral return");
 Theorem prefix=use(list_truth(s,"natural-and-fold-successor",j,p),nj);
 Theorem returnWeight=use(named(&c,0,"color-matching-chord-zero-mate",X,j),logic_extract(g,returning));
 prefix=qchain(prefix,logic_eq_congruence(boolean.And,under(g,proof_refl(term(fold,j,p))),
  qchain(under(g,fol_value(j,p)),returnWeight)));
 prefix=qchain(prefix,under(g,boolean_equation(both(term(fold,j,p),boolean.True),term(fold,j,p),1,(Symbol[]){term(fold,j,p)})));
 proof_profile_leave();proof_profile_enter("matching product cut: first head");
 Theorem sa=successor_left(&c,a,na);
 prefix=qchain(prefix,fold_count(&c,logic_eq_symmetry(sa),p));
 Theorem head=use(list_truth(s,"natural-and-fold-head",a,p),na);
 Symbol shifted=term(c.chord,ctx_lift(X),unary(succ,context.Bvar0));
 head=fol_align_conclusion(head,eq_value(term(fold,unary(succ,a),p),both(first,term(fold,a,shifted))));
 prefix=qchain(prefix,head);
 proof_profile_leave();proof_profile_enter("matching product cut: local shift");

 /* Under the bounded conjunction, succ(i) = 1+i. Only this local arithmetic
  * equality is needed; no induction over the weight product is introduced. */
 Symbol canonical=view(inner,fold).y;
 Theorem rule=proof_equation(list_truth(s,"natural-and-fold-congruence",a,term(boolean.Pair,shifted,canonical)));
 Symbol all=view(get_thm(rule)->f,boolean.Impl).x,w=fol_witness(all,false);
 ThmBody item=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
 Symbol h=both(g,item.x);
 Theorem norma=use(named(&c,1,"to-nat-identity",a,Y),logic_weaken(h,na));
 Theorem member=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(w,unary(c.normal,a)));
 member=fol_eq_rewrite_bounded(member,arg(sets.In,norma,w,true),NULL);
 Theorem nw=use(named(&c,2,"nat-member",a,w),bool_implications_conjoin(logic_weaken(h,na),member));
 Theorem point=arg(c.chord,successor_left(&c,w,nw),X,true);
 point=fol_align_conclusion(point,item.y);
 Theorem innerEq=use(rule,fol_all_intro(all,logic_curry(point)));
 prefix=qchain(prefix,logic_eq_congruence(boolean.And,under(g,proof_refl(first)),innerEq));
 result=qchain(result,logic_eq_congruence(boolean.And,prefix,under(g,proof_refl(outer))));
 Symbol atoms[]={first,inner,outer};
 result=qchain(result,under(g,boolean_equation(both(both(first,inner),outer),both(first,both(inner,outer)),3,atoms)));
 proof_profile_leave();
 fol_operators_end(scopes,9);return result;
}

Theorem four_color_matching_product_subgraph(DefinitionState*s){
 Weights c=setup(s);Symbol word=boolean.P0,big=boolean.P1,n=unary(boolean.P0,Y),
  offset=unary(boolean.P0,unary(boolean.P1,Y)),m=unary(boolean.P1,unary(boolean.P1,Y)),
  f=term(c.shift,n,offset),translated=term(c.conj,f,m),fold=require_natural_and_fold(s),
  perm=term(require_permutation_on(s),n,m),function=unary(require_function(s),big),sub=set_subset(translated,big),
  g=both(both(unary(c.nat,n),unary(c.nat,offset)),both(perm,both(function,sub))),
  smallBody=view(shifted_product(&c,term(boolean.Pair,word,translated),offset,n),fold).y,
  largeBody=view(shifted_product(&c,X,offset,n),fold).y;
 (void)named(&c,0,"color-matching-product-shift",X,Y);(void)named(&c,0,"function-conjugate-domain",X,Y);
 (void)named(&c,1,"natural-shift-properties",X,Y);(void)named(&c,1,"to-nat-identity",X,Y);
 (void)list_truth(s,"natural-and-fold-congruence",X,Y);
 (void)fun_subset_value(X,Y,X);(void)fun_apply_range(X,Y);(void)fun_graph_value(s,X,Y,X);
 FolOperator ops[]={{c.at,0,2},{c.graph,2,2},{c.norm,0,1},{c.nat,0,1},{c.normal,0,1},{c.add,0,2},
  {c.shift,0,2},{c.conj,0,2},{c.chord,0,2},{fold,2,2},{require_color_matching_product(s),0,2},
  {c.reverse,0,2},{c.rows,0,2}};
 FolFold scopes[13];fol_operators_begin(scopes,13,ops);
 Theorem nn=logic_extract(g,unary(c.nat,n)),no=logic_extract(g,unary(c.nat,offset)),permutation=logic_extract(g,perm),
  normal=use(named(&c,1,"to-nat-identity",n,Y),nn),
  properties=logic_from_truth(g,named(&c,1,"natural-shift-properties",n,offset)),
  inj=logic_and_left(properties),dom=logic_and_left(logic_and_right(properties));
 dom=qchain(fol_align_conclusion(dom,eq_value(fun_domain(f),unary(c.normal,n))),normal);
 Theorem ff=logic_and_left(fol_rewrite(inj,opened(require_injective_function(s),f,f)));
 ff=fol_align_conclusion(ff,fun_function(f));
 Theorem domain=logic_from_truth(g,named(&c,0,"function-conjugate-domain",f,m));
 domain=fol_align_conclusion(domain,eq_value(fun_domain(translated),fun_image(f)));
 Theorem rule=proof_equation(list_truth(s,"natural-and-fold-congruence",n,term(boolean.Pair,smallBody,largeBody)));
 Symbol all=view(get_thm(rule)->f,boolean.Impl).x,w=fol_witness(all,false);
 ThmBody item=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
 Symbol h=both(g,item.x),index=term(c.add,offset,w);
 Theorem member=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(w,unary(c.normal,n)));
 member=fol_eq_rewrite_bounded(member,arg(sets.In,logic_weaken(h,normal),w,true),NULL);
 Theorem inDomain=fol_eq_rewrite_bounded(member,arg(sets.In,logic_eq_symmetry(logic_weaken(h,dom)),w,true),NULL);
 Theorem image=use(proof_equation(fun_apply_range(f,w)),bool_implications_conjoin(logic_weaken(h,ff),inDomain));
 image=fol_rewrite_reverse(image,proof_congruence(sets.In,apply_view(&c,f,w),proof_refl(fun_image(f))));
 Theorem indexValue=shift_value(&c,n,offset,w,logic_weaken(h,nn),logic_weaken(h,no),member);
 image=fol_eq_rewrite_bounded(image,arg(sets.In,indexValue,fun_image(f),false),NULL);
 inDomain=fol_eq_rewrite_bounded(image,arg(sets.In,logic_eq_symmetry(logic_weaken(h,domain)),index,true),NULL);
 Theorem premise=bool_implications_conjoin(logic_extract(h,function),bool_implications_conjoin(logic_extract(h,sub),inDomain));
 Theorem mates=use(proof_equation(fun_subset_value(translated,big,index)),premise);
 mates=qchain(qchain(under(h,apply_view(&c,translated,index)),mates),under(h,proof_symm(apply_view(&c,big,index))));
 Theorem point=four_color_matching_chord_mates(s,word,index,translated,big,mates);
 /* The chord reads two projections of its data. Prove this small view
  * explicitly; pair(p0(X),p1(X)) need not equal the arbitrary object X. */
 Theorem packed=chain(opened(c.chord,term(boolean.Pair,word,big),index),proof_symm(opened(c.chord,X,index)));
 point=qchain(point,under(h,packed));
 point=fol_align_conclusion(point,item.y);
 Theorem equal=use(rule,fol_all_intro(all,logic_curry(point)));
 premise=bool_implications_conjoin(bool_implications_conjoin(nn,no),permutation);
 Theorem start=use(named(&c,0,"color-matching-product-shift",term(boolean.Pair,word,m),term(boolean.Pair,n,offset)),premise);
 Theorem result=qchain(start,equal);
 fol_operators_end(scopes,13);return result;
}

static Theorem matching_permutation(Weights*c,Symbol n,Symbol m,Theorem matching,Theorem number){
 Theorem t=logic_and_left(fol_rewrite(matching,opened(require_noncrossing_matching(c->s),n,m)));
 Theorem norm=use(named(c,1,"to-nat-identity",n,Y),number);
 return fol_eq_rewrite_bounded(t,arg(require_permutation_on(c->s),norm,m,false),NULL);
}
static Theorem union_member(Theorem member,Symbol a,Symbol b,bool right){
 Symbol element=view(get_thm(member)->y,sets.In).x;
 member=logic_or_intro(member,set_in(element,right?a:b),right);
 return fol_rewrite_reverse(member,set_union2_membership(element,a,b));
}
Theorem four_color_matching_product_join(DefinitionState*s){
 Weights c=setup(s);Symbol sizes=unary(boolean.P0,Y),pieces=unary(boolean.P1,Y),
  a=unary(boolean.P0,sizes),b=unary(boolean.P1,sizes),mi=unary(boolean.P0,pieces),mo=unary(boolean.P1,pieces),
  matching=require_noncrossing_matching(s),succ=require_successor(s),len=require_list_length(s),
  j=term(c.add,boolean.True,a),sj=unary(succ,j),n=term(c.add,sj,b),
  inside=term(c.conj,term(c.shift,a,boolean.True),mi),outside=term(c.conj,term(c.shift,b,sj),mo),
  edge=set_union2(set_singleton(term(boolean.Pair,boolean.False,j)),set_singleton(term(boolean.Pair,j,boolean.False))),
  left=set_union2(edge,inside),whole=set_union2(left,outside),
  ca=term(matching,a,mi),cb=term(matching,b,mo),count=eq_value(unary(len,X),n),
  g=both(both(unary(c.nat,a),unary(c.nat,b)),both(both(ca,cb),count));
 const char*fs[]={"matching-pair-reconstruction","color-matching-product-cut","color-matching-product-subgraph"};
 for(unsigned k=0;k<3;++k)(void)named(&c,0,fs[k],X,Y);
 (void)named(&c,1,"to-nat-identity",X,Y);(void)named(&c,1,"natural-add-interval",X,Y);
 (void)named(&c,2,"nat-zero",X,Y);(void)named(&c,2,"nat-successor",X,Y);(void)arithmetic_successor_zero(s);
 (void)set_union_inclusion(X,Y,false);(void)set_union_inclusion(X,Y,true);(void)fun_apply_value(X,Y,X);
 FolOperator ops[]={{c.at,0,2},{c.graph,2,2},{c.norm,0,1},{c.nat,0,1},{c.normal,0,1},{c.add,0,2},
  {c.shift,0,2},{c.conj,0,2},{c.chord,0,2},{matching,0,2},{require_permutation_on(s),0,2},
  {require_color_matching_product(s),0,2},{len,0,1},{succ,0,1},{require_natural_and_fold(s),2,2}};
 FolFold scopes[15];fol_operators_begin(scopes,15,ops);
 Theorem na=logic_extract(g,unary(c.nat,a)),nb=logic_extract(g,unary(c.nat,b)),
  ma=logic_extract(g,ca),mb=logic_extract(g,cb),numbers=bool_implications_conjoin(na,nb),
  wholeMatching=use(named(&c,0,"matching-pair-reconstruction",sizes,pieces),
   bool_implications_conjoin(numbers,bool_implications_conjoin(ma,mb)));
 wholeMatching=fol_align_conclusion(wholeMatching,term(matching,n,whole));
 Theorem perm=logic_and_left(fol_rewrite(wholeMatching,opened(matching,n,whole)));
 perm=fol_rewrite(perm,opened(require_permutation_on(s),unary(c.normal,n),whole));
 Theorem inj=logic_and_left(perm),function=logic_and_left(fol_rewrite(inj,opened(require_injective_function(s),whole,whole)));
 function=fol_align_conclusion(function,fun_function(whole));
 Theorem incl=logic_from_truth(g,proof_equation(set_union_inclusion(edge,inside,true))),
  leftIn=logic_from_truth(g,proof_equation(set_union_inclusion(left,outside,false)));
 incl=use(proof_equation(set_subset_transitive(inside,left,whole)),bool_implications_conjoin(incl,leftIn));
 Theorem out=logic_from_truth(g,proof_equation(set_union_inclusion(left,outside,true)));
 Symbol returnEdge=term(boolean.Pair,j,boolean.False);
 Theorem member=logic_from_truth(g,proof_symm(set_singleton_contains(returnEdge)));
 member=union_member(member,set_singleton(term(boolean.Pair,boolean.False,j)),set_singleton(returnEdge),true);
 member=union_member(member,edge,inside,false);member=union_member(member,left,outside,false);
 Theorem value=use(proof_equation(fun_apply_value(whole,j,boolean.False)),bool_implications_conjoin(function,member));
 value=qchain(under(g,apply_view(&c,whole,j)),value);
 Theorem result=use(named(&c,0,"color-matching-product-cut",term(boolean.Pair,X,whole),sizes),
  bool_implications_conjoin(numbers,bool_implications_conjoin(logic_extract(g,count),value)));
 Theorem pa=matching_permutation(&c,a,mi,ma,na),pb=matching_permutation(&c,b,mo,mb,nb),
  nzero=logic_from_truth(g,named(&c,2,"nat-zero",X,Y)),none=use(named(&c,2,"nat-successor",boolean.False,Y),nzero);
 none=fol_rewrite(none,proof_diagonal_congruence(c.nat,arithmetic_successor_zero(s)));
 Theorem nj=logic_and_left(use(named(&c,1,"natural-add-interval",boolean.True,a),bool_implications_conjoin(none,na))),
  nsj=use(named(&c,2,"nat-successor",j,Y),nj);
 Theorem inner=use(named(&c,0,"color-matching-product-subgraph",term(boolean.Pair,X,whole),term(boolean.Pair,a,term(boolean.Pair,boolean.True,mi))),
  bool_implications_conjoin(bool_implications_conjoin(na,none),bool_implications_conjoin(pa,bool_implications_conjoin(function,incl))));
 Theorem outer=use(named(&c,0,"color-matching-product-subgraph",term(boolean.Pair,X,whole),term(boolean.Pair,b,term(boolean.Pair,sj,mo))),
  bool_implications_conjoin(bool_implications_conjoin(nb,nsj),bool_implications_conjoin(pb,bool_implications_conjoin(function,out))));
 Theorem factors=logic_eq_congruence(boolean.And,logic_eq_symmetry(inner),logic_eq_symmetry(outer));
 Symbol first=term(c.chord,term(boolean.Pair,X,whole),boolean.False);
 result=qchain(result,logic_eq_congruence(boolean.And,under(g,proof_refl(first)),factors));
 fol_operators_end(scopes,15);return result;
}

static Symbol joined_matching(Weights*c,Symbol a,Symbol b,Symbol mi,Symbol mo,Symbol j){
 Symbol inside=term(c->conj,term(c->shift,a,boolean.True),mi),
  outside=term(c->conj,term(c->shift,b,unary(require_successor(c->s),j)),mo),
  edge=set_union2(set_singleton(term(boolean.Pair,boolean.False,j)),set_singleton(term(boolean.Pair,j,boolean.False)));
 return set_union2(set_union2(edge,inside),outside);
}
Theorem four_color_matching_product_decomposition(DefinitionState*s,Symbol target){
 Weights c=setup(s);Symbol word=boolean.P0,m=boolean.P1,len=require_list_length(s),n=unary(len,word),
  matching=require_noncrossing_matching(s),succ=require_successor(s),product=require_color_matching_product(s);
 (void)named(&c,0,"matching-first-round-trip",X,Y);(void)named(&c,0,"color-matching-product-join",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);(void)named(&c,1,"to-nat-identity",X,Y);
 FolOperator ops[]={{c.at,0,2},{c.graph,2,2},{c.norm,0,1},{c.nat,0,1},{c.normal,0,1},{c.add,0,2},
  {c.shift,0,2},{c.conj,0,2},{c.chord,0,2},{matching,0,2},{product,0,2},{len,0,1},{succ,0,1},
  {require_graph_restrict(s),0,2},{require_inverse(s),0,1}};
 FolFold scopes[15];fol_operators_begin(scopes,15,ops);
 ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=statement.x;
 Theorem nn=logic_from_truth(g,list_truth(s,"list-length-natural",word,Y)),normal=use(named(&c,1,"to-nat-identity",n,Y),nn),
  member=logic_and_right(logic_assume(g));
 member=fol_eq_rewrite_bounded(member,arg(sets.In,logic_eq_symmetry(normal),boolean.False,true),NULL);
 Theorem source=use(named(&c,0,"matching-first-round-trip",term(boolean.Pair,n,m),Y),
  bool_implications_conjoin(logic_and_left(logic_assume(g)),member));
 Theorem parts=fol_exists_eliminate(source),numbers=logic_and_left(parts),rest=logic_and_right(parts),
  sizes=logic_and_left(rest),small=logic_and_left(logic_and_right(rest)),recovered=logic_and_right(logic_and_right(rest));
 Symbol a=view(get_thm(logic_and_left(numbers))->y,c.nat).x,b=view(get_thm(logic_and_right(numbers))->y,c.nat).x,
  mi=view(get_thm(logic_and_left(small))->y,matching).y,mo=view(get_thm(logic_and_right(small))->y,matching).y,
  j=term(c.at,m,boolean.False),jp=term(c.add,boolean.True,a),
  whole=joined_matching(&c,a,b,mi,mo,jp),witness=term(boolean.Pair,term(boolean.Pair,a,b),term(boolean.Pair,mi,mo));
 Theorem first=logic_and_left(sizes),length=logic_and_right(sizes);
 first=fol_align_conclusion(first,eq_value(j,jp));
 length=qchain(qchain(logic_eq_symmetry(normal),length),arg(c.add,map(succ,first),b,false));
 Theorem graphChange=fol_object_congruence(first,joined_matching(&c,ctx_lift(a),ctx_lift(b),ctx_lift(mi),ctx_lift(mo),context.Bvar0));
 graphChange=fol_align_conclusion(graphChange,eq_value(view(get_thm(recovered)->y,equality_axioms.Eq).x,whole));
 recovered=qchain(logic_eq_symmetry(graphChange),recovered);
 Theorem weights=use(named(&c,0,"color-matching-product-join",word,witness),
  bool_implications_conjoin(numbers,bool_implications_conjoin(small,length)));
 weights=qchain(logic_eq_symmetry(arg(product,recovered,word,true)),weights);
 Theorem head=fol_object_congruence(recovered,term(c.chord,term(boolean.Pair,ctx_lift(word),context.Bvar0),boolean.False));
 Theorem packed=chain(opened(c.chord,term(boolean.Pair,word,m),boolean.False),proof_symm(opened(c.chord,X,boolean.False)));
 head=qchain(head,under(g,packed));
 Symbol factors=view(view(get_thm(weights)->y,equality_axioms.Eq).y,boolean.And).y;
 weights=qchain(weights,arg(boolean.And,head,factors,false));
 Theorem conditions=bool_implications_conjoin(numbers,small),conclusion=bool_implications_conjoin(bool_implications_conjoin(first,length),weights);
 Theorem result=fol_exists_intro(statement.y,witness,bool_implications_conjoin(conditions,conclusion));
 fol_operators_end(scopes,15);return result;
}
