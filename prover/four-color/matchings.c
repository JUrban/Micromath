#include "internal.h"
#include "color-bits.h"
#include "graph-application-view.h"
#include "walkup-proof.h"
#include "definitions/auxiliary.h"
#include "definitions/functions.h"
#include "definitions/set-theory.h"
#include "definitions/four-color/matching-code.h"
#include "prover/arithmetic/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/context.h"
#include "prover/sets/graphs.h"
#include "prover/sets/algebra.h"
#include "prover/logic/boolean-prover.h"

static Theorem aligned(Theorem t,Symbol goal){return fol_align_conclusion(t,goal);}
static Theorem apply(Theorem law,Theorem premise) {
  ThmBody d=view(get_thm(law)->y,boolean.Impl);
  return logic_apply(law,aligned(premise,d.x));
}
static Theorem formula(Theorem law,Symbol x,Symbol y) {
  Symbol head=get_thm(law)->f;
  law=proof_trans(proof_equation(law),opened(head,X,Y));
  return proof_template_instantiate(law,x,y);
}
static Theorem set_fact(DefinitionState *s,const char *name,Symbol x,Symbol y) {
  return formula(require_set_theory_theorem(s,set_theory_challenge(name)),x,y);
}
static Theorem arithmetic_fact(DefinitionState *s,const char *name,Symbol x,Symbol y) {
  return formula(require_arithmetic_theorem(s,arithmetic_challenge(name)),x,y);
}
static size_t prepare(DefinitionState *s,FolFold *folds) {
  FolOperator ops[]={
    {require_select(s),2,2},{sets.Image,2,2},
    {require_to_nat(s),0,1},{require_natural(s),0,1},{require_ordinal(s),0,1},
    {require_graph_apply(s),0,2},{require_noncrossing_matching(s),0,2},
    {require_matching_selection(s),0,2}
  };
  size_t n=sizeof(ops)/sizeof(*ops);fol_operators_begin(folds,n,ops);return n;
}
typedef FourColorMatchingView Matching;
static Matching matching_parts_for(DefinitionState *s,Theorem matching,Symbol operation,Symbol carrier) {
  ThmBody arg=view(get_thm(matching)->y,operation);
  Matching p={.s=s,.guard=get_thm(matching)->x,.n=carrier,
    .m=arg.y,.at=require_graph_apply(s),.matching=matching};
  Theorem parts=fol_rewrite(matching,opened(operation,arg.x,arg.y));
  Theorem perm=logic_and_left(parts);
  perm=fol_rewrite(perm,opened(require_permutation_on(s),p.n,p.m));
  Theorem inj=logic_and_left(perm);
  p.injective=inj;
  inj=fol_rewrite(inj,opened(require_injective_function(s),p.m,p.m));
  p.function=aligned(logic_and_left(inj),fun_function(p.m));
  p.domain=aligned(logic_and_left(logic_and_right(perm)),eq_value(fun_domain(p.m),p.n));
  p.range=aligned(logic_and_right(logic_and_right(perm)),eq_value(fun_image(p.m),p.n));
  p.involution=logic_and_left(logic_and_right(parts));
  p.noncross=logic_and_right(logic_and_right(parts));return p;
}
static Matching matching_parts(DefinitionState *s,Theorem matching) {
  Symbol op=require_noncrossing_matching(s);
  ThmBody arg=view(get_thm(matching)->y,op);
  return matching_parts_for(s,matching,op,unary(require_to_nat(s),arg.x));
}
static Symbol mate(const Matching *p,Symbol x){return term(p->at,p->m,x);}
static Theorem in_carrier(const Matching *p,Theorem domain_member) {
  Symbol g=get_thm(domain_member)->x,x=view(get_thm(domain_member)->y,sets.In).x;
  Theorem change=logic_eq_argument(sets.In,logic_weaken(g,p->domain),x,true);
  return logic_eq_rewrite(domain_member,change);
}
static Theorem mate_member(const Matching *p,Theorem member) {
  Symbol g=get_thm(member)->x,x=view(get_thm(member)->y,sets.In).x;
  Theorem change=logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g,p->domain)),x,true);
  Theorem in_domain=logic_eq_rewrite(member,change);
  Theorem result=apply(logic_from_truth(g,proof_equation(fun_apply_range(p->m,x))),
    bool_implications_conjoin(logic_weaken(g,p->function),in_domain));
  /* A cached range recipe may predate registration of the named funImage
   * view. Align its conclusion explicitly before the exact guarded rewrite. */
  result=aligned(result,set_in(fun_apply(p->m,x),view(get_thm(p->range)->y,equality_axioms.Eq).x));
  result=logic_eq_rewrite(result,logic_eq_argument(sets.In,logic_weaken(g,p->range),fun_apply(p->m,x),true));
  Symbol raw_value=fun_apply(p->m,x);
  Theorem application=opened(p->at,p->m,x);
  application=proof_trans(application,fol_equal(get_thm(application)->f,raw_value));
  return logic_rewrite(result,proof_congruence(sets.In,proof_symm(application),proof_refl(p->n)));
}
static Theorem involution(const Matching *p,Theorem member) {
  Symbol g=get_thm(member)->x,x=view(get_thm(member)->y,sets.In).x;
  return logic_and_right(apply(fol_all_eliminate(logic_weaken(g,p->involution),x),member));
}
FourColorMatchingView four_color_matching_view(DefinitionState*s,Theorem matching){return matching_parts(s,matching);}
Theorem four_color_matching_mate_member(const FourColorMatchingView*p,Theorem member){return mate_member(p,member);}
Theorem four_color_matching_closure(DefinitionState *s,Symbol target) {
  FolFold folds[8];size_t nf=prepare(s,folds);
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x;
  Matching p=matching_parts(s,logic_and_left(logic_assume(g)));
  Theorem closed=logic_and_right(logic_assume(g));
  ThmBody arg=view(st.y,require_matching_selection(s));
  Theorem def=opened(require_matching_selection(s),arg.x,arg.y);
  Symbol q=get_thm(def)->f,i=fol_witness(q,false);
  Symbol local=get_thm(fol_evaluate(i,view(q,quantifiers.AllImpl).x))->f;
  Symbol h=both(g,local),j=mate(&p,i);
  Theorem member=in_carrier(&p,aligned(logic_and_right(logic_assume(h)),set_in(i,fun_domain(p.m))));
  Theorem jm=mate_member(&p,member);
  Symbol ci=set_in(i,arg.y),cj=set_in(j,arg.y);
  Symbol forward_guard=both(h,ci),backward_guard=both(h,cj);
  Theorem forward=apply(fol_all_eliminate(logic_weaken(forward_guard,closed),i),
    bool_implications_conjoin(logic_weaken(forward_guard,member),logic_and_right(logic_assume(forward_guard))));
  Theorem backward=apply(fol_all_eliminate(logic_weaken(backward_guard,closed),j),
    bool_implications_conjoin(logic_weaken(backward_guard,jm),logic_and_right(logic_assume(backward_guard))));
  Theorem twice=involution(&p,logic_weaken(backward_guard,member));
  backward=logic_eq_rewrite(backward,logic_eq_argument(sets.In,twice,arg.y,false));
  Theorem equivalence=logic_equivalence(logic_curry(forward),logic_curry(backward));
  Theorem all=fol_all_intro(q,logic_curry(equivalence));
  Theorem result=fol_rewrite_reverse(all,def);
  fol_operators_end(folds,nf);return result;
}

static Theorem ordinal_member(DefinitionState *s,Theorem ordinal,Theorem member,Symbol n,Symbol x) {
  Symbol g=get_thm(member)->x;
  return apply(logic_from_truth(g,set_fact(s,"ordinal-member",n,x)),
    bool_implications_conjoin(logic_weaken(g,ordinal),member));
}
static Theorem compare(DefinitionState *s,Theorem first,Theorem second,Symbol a,Symbol b) {
  return apply(logic_from_truth(get_thm(first)->x,set_fact(s,"ordinal-comparison",a,b)),
    bool_implications_conjoin(first,second));
}
static Theorem noncross(const Matching *p,Theorem first,Theorem second,Symbol a,Symbol b) {
  Symbol pair=term(boolean.Pair,a,b);
  return apply(fol_all_eliminate(logic_weaken(get_thm(first)->x,p->noncross),pair),
    bool_implications_conjoin(first,second));
}
static Theorem select_membership(Symbol x,Symbol set,Symbol body) {
  return proof_trans(set_select_membership(x,set,body),
    proof_congruence(boolean.And,proof_refl(set_in(x,set)),fol_evaluate(x,body)));
}
/* The open interval between the endpoints of a chord is closed under its
 * matching. Endpoint equalities use involution; an escaping chord on either
 * side contradicts the noncrossing axiom. No finite enumeration is used. */
Theorem four_color_matching_chord(DefinitionState *s,Symbol target) {
  const DefinitionChallenge *cl=four_color_finitary_challenge("matching-selection-closure");
  Theorem closure=require_four_color_finitary_theorem(s,cl);
  (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-closed"));
  const char *names[]={"ordinal-member","ordinal-comparison","membership-irreflexive"};
  for(size_t k=0;k<sizeof(names)/sizeof(*names);++k)
    (void)require_set_theory_theorem(s,set_theory_challenge(names[k]));
  FolFold folds[8];size_t nf=prepare(s,folds);
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x;
  Matching p=matching_parts(s,logic_and_left(logic_assume(g)));
  Symbol a=Y,b=mate(&p,a);
  Theorem am=aligned(logic_and_right(logic_assume(g)),set_in(a,p.n));
  ThmBody selected=view(st.y,require_matching_selection(s));Symbol interval=selected.y;
  ThmBody si=view(interval,require_select(s));
  Theorem law=formula(closure,X,interval);
  ThmBody implication=view(get_thm(law)->f,boolean.Impl);
  Symbol q=view(implication.x,boolean.And).y;
  Symbol i=fol_witness(q,false),j=mate(&p,i);
  Symbol premise=get_thm(fol_evaluate(i,view(q,quantifiers.AllImpl).x))->f;
  Symbol h=both(g,premise);
  Theorem local=logic_and_right(logic_assume(h)),im=aligned(logic_and_left(local),set_in(i,p.n));
  Theorem inside=fol_rewrite(logic_and_right(local),select_membership(i,si.x,si.y));
  Theorem ib=logic_and_left(inside),ai=logic_and_right(inside);
  Theorem jm=mate_member(&p,im),bm=mate_member(&p,logic_weaken(h,am));
  Symbol raw_count=view(get_thm(p.matching)->y,require_noncrossing_matching(s)).x;
  Theorem natural=logic_from_truth(h,arithmetic_fact(s,"to-nat-closed",raw_count,raw_count));
  natural=aligned(natural,unary(require_natural(s),p.n));
  Theorem ordinal=logic_and_left(fol_rewrite(natural,opened(require_natural(s),p.n,p.n)));
  Theorem oa=ordinal_member(s,ordinal,logic_weaken(h,am),p.n,a);
  Theorem ob=ordinal_member(s,ordinal,bm,p.n,b);
  Theorem oj=ordinal_member(s,ordinal,jm,p.n,j);
  Theorem inv_i=involution(&p,im),inv_a=involution(&p,logic_weaken(h,am));

  /* Upper boundary: j<b, j=b, or b<j. */
  Theorem order=compare(s,oj,ob,j,b);
  ThmBody cases=view(get_thm(order)->y,boolean.Or),tail=view(cases.y,boolean.Or);
  Symbol first=both(h,cases.x),rest=both(h,cases.y),equal=both(rest,tail.x),outside=both(rest,tail.y);
  Theorem yes=logic_and_right(logic_assume(first));
  Theorem images=fol_object_congruence(logic_and_right(logic_assume(equal)),term(p.at,ctx_lift(p.m),context.Bvar0));
  Theorem ia=logic_eq_transitive(logic_eq_symmetry(logic_weaken(equal,inv_i)),images);
  ia=logic_eq_transitive(ia,logic_weaken(equal,inv_a));
  Theorem self=logic_eq_rewrite(logic_weaken(equal,ai),logic_eq_argument(sets.In,ia,a,true));
  Theorem noeq=logic_contradiction(self,logic_from_truth(equal,set_fact(s,"membership-irreflexive",a,a)),cases.x);
  Theorem crossing=bool_implications_conjoin(logic_weaken(outside,ai),
    bool_implications_conjoin(logic_weaken(outside,ib),logic_and_right(logic_assume(outside))));
  Theorem forbidden=noncross(&p,logic_weaken(outside,am),logic_weaken(outside,im),a,i);
  Theorem noout=logic_contradiction(crossing,forbidden,cases.x);
  Theorem upper=logic_or_cases(order,yes,logic_or_cases(logic_and_right(logic_assume(rest)),noeq,noout));

  /* Lower boundary: a<j, a=j, or j<a. */
  order=compare(s,oa,oj,a,j);cases=view(get_thm(order)->y,boolean.Or);tail=view(cases.y,boolean.Or);
  first=both(h,cases.x);rest=both(h,cases.y);equal=both(rest,tail.x);outside=both(rest,tail.y);
  yes=logic_and_right(logic_assume(first));
  images=fol_object_congruence(logic_and_right(logic_assume(equal)),term(p.at,ctx_lift(p.m),context.Bvar0));
  Theorem bi=logic_eq_transitive(images,logic_weaken(equal,inv_i));
  self=logic_eq_rewrite(logic_weaken(equal,ib),logic_eq_argument(sets.In,bi,i,true));
  noeq=logic_contradiction(self,logic_from_truth(equal,set_fact(s,"membership-irreflexive",i,i)),cases.x);
  Theorem to_mate_j=logic_eq_symmetry(logic_weaken(outside,inv_i));
  Theorem left=logic_eq_rewrite(logic_weaken(outside,ai),logic_eq_argument(sets.In,to_mate_j,a,true));
  Theorem right=logic_eq_rewrite(logic_weaken(outside,ib),logic_eq_argument(sets.In,to_mate_j,b,false));
  crossing=bool_implications_conjoin(logic_and_right(logic_assume(outside)),bool_implications_conjoin(left,right));
  forbidden=noncross(&p,logic_weaken(outside,jm),logic_weaken(outside,am),j,a);
  noout=logic_contradiction(crossing,forbidden,cases.x);
  Theorem lower=logic_or_cases(order,yes,logic_or_cases(logic_and_right(logic_assume(rest)),noeq,noout));

  Theorem member=fol_rewrite_reverse(bool_implications_conjoin(upper,lower),select_membership(j,si.x,si.y));
  Theorem all=fol_all_intro(q,logic_curry(member));
  Theorem result=apply(logic_from_truth(g,law),bool_implications_conjoin(p.matching,all));
  fol_operators_end(folds,nf);return result;
}

/* Transport a selected set across complement within the carrier. The converse
 * is proved directly, so no S subset carrier hypothesis is introduced. */
static Theorem complement_direction(const Matching *p,Theorem closure,Symbol set,
                                    Symbol source,Symbol target,bool reverse) {
  Symbol g=p->guard,h=both(g,source);
  ThmBody target_args=view(target,require_matching_selection(p->s));
  Theorem law=formula(closure,X,target_args.y);
  Symbol q=view(view(get_thm(law)->f,boolean.Impl).x,boolean.And).y;
  Symbol i=fol_witness(q,false),j=mate(p,i);
  Symbol premise=get_thm(fol_evaluate(i,view(q,quantifiers.AllImpl).x))->f;
  Symbol local=both(h,premise);
  Theorem member=aligned(logic_and_left(logic_and_right(logic_assume(local))),set_in(i,p->n));
  Theorem in_set=logic_and_right(logic_and_right(logic_assume(local)));
  Theorem jm=mate_member(p,member);
  ThmBody source_args=view(source,require_matching_selection(p->s));
  Theorem selection=fol_rewrite(logic_weaken(local,logic_and_right(logic_assume(h))),
    opened(require_matching_selection(p->s),source_args.x,source_args.y));
  Theorem domain=logic_eq_rewrite(member,
    logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(local,p->domain)),i,true));
  Theorem same=apply(fol_all_eliminate(selection,i),domain);
  Theorem result;
  if(!reverse) {
    Theorem absent=logic_and_right(fol_rewrite(in_set,set_difference_membership(i,p->n,set)));
    Theorem not_same=logic_eq_argument(boolean.Not,same,boolean.False,false);
    absent=logic_eq_rewrite(absent,not_same);
    result=fol_rewrite_reverse(bool_implications_conjoin(jm,absent),set_difference_membership(j,p->n,set));
  } else {
    Symbol goal=set_in(j,set),bad=both(local,unary(boolean.Not,goal));
    Theorem in_complement=fol_rewrite_reverse(
      bool_implications_conjoin(logic_weaken(bad,jm),logic_and_right(logic_assume(bad))),
      set_difference_membership(j,p->n,set));
    in_complement=logic_eq_rewrite(in_complement,logic_eq_symmetry(logic_weaken(bad,same)));
    Theorem absent=logic_and_right(fol_rewrite(in_complement,set_difference_membership(i,p->n,set)));
    Theorem negated=logic_refute(logic_weaken(bad,in_set),absent);
    result=proof_trans(negated,proof_symm(bool_implies_not_and(local,goal)));
    result=proof_as_application(result,boolean.Impl,local,goal);
  }
  Theorem all=fol_all_intro(q,logic_curry(result));
  result=apply(logic_from_truth(h,law),bool_implications_conjoin(logic_weaken(h,p->matching),all));
  return logic_curry(aligned(result,target));
}
Theorem four_color_matching_complement(DefinitionState *s,Symbol target) {
  Theorem closure=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-selection-closure"));
  FolFold folds[8];size_t nf=prepare(s,folds);
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Matching p=matching_parts(s,logic_assume(st.x));
  ThmBody sides=view(st.y,equality_axioms.Eq);
  Theorem forward=complement_direction(&p,closure,Y,sides.x,sides.y,false);
  Theorem backward=complement_direction(&p,closure,Y,sides.y,sides.x,true);
  Theorem result=logic_equivalence(forward,backward);
  fol_operators_end(folds,nf);return result;
}

Theorem four_color_matching_carrier(DefinitionState *s,Symbol target) {
  (void)target;Symbol on=require_noncrossing_matching_on(s);
  FolFold folds[9];size_t nf=prepare(s,folds);
  FolOperator op={on,0,2};fol_operators_begin(folds+nf,1,&op);++nf;
  Symbol n=unary(require_to_nat(s),X);
  Theorem original=opened(require_noncrossing_matching(s),X,Y),carrier=opened(on,n,Y);
  Theorem body=fol_equal(get_thm(original)->f,get_thm(carrier)->f);
  Theorem result=proof_trans(original,body);result=proof_trans(result,proof_symm(carrier));
  result=proof_equation(eq_introduce(result));fol_operators_end(folds,nf);return result;
}
static Theorem matching_exact(Theorem t){
  t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));
}
Theorem four_color_matching_set_finite(DefinitionState*s){
  const char*deps[]={"natural-cardinality","finite-product","finite-powerset","finite-subset"};
  for(unsigned k=0;k<4;++k)require_cardinal_theorem(s,cardinal_challenge(deps[k]));
  (void)arithmetic_fact(s,"to-nat-closed",X,Y);
  FolFold folds[12];size_t nf=prepare(s,folds);
  Symbol finite=require_finite(s),nat=require_natural(s),op=require_color_matching_set(s),n=unary(require_to_nat(s),X),cart=term(sets.CartProd,n,n);
  Theorem cards=matching_exact(cardinal_truth(s,"natural-cardinality",X,Y));
  Theorem natural=arithmetic_fact(s,"to-nat-closed",X,Y);
  Theorem fn=logic_rewrite_reverse(logic_from_truth(boolean.True,natural),proof_diagonal_congruence(nat,cards));
  fn=aligned(fn,unary(finite,n));
  Theorem fc=logic_and_left(apply(logic_from_truth(boolean.True,cardinal_truth(s,"finite-product",n,n)),bool_implications_conjoin(fn,fn)));
  Theorem fp=apply(logic_from_truth(boolean.True,cardinal_truth(s,"finite-powerset",cart,Y)),fc);
  Theorem def=opened(op,X,X);ThmBody selected=view(get_thm(def)->f,require_select(s));
  Theorem sub=logic_from_truth(boolean.True,set_select_subset(selected.x,selected.y));
  Theorem result=apply(logic_from_truth(boolean.True,cardinal_truth(s,"finite-subset",get_thm(def)->f,selected.x)),bool_implications_conjoin(fp,sub));
  result=aligned(result,unary(finite,get_thm(def)->f));
  result=logic_rewrite_reverse(result,proof_diagonal_congruence(finite,def));
  fol_operators_end(folds,nf);return logic_close(result);
}
Theorem four_color_matching_set_membership(DefinitionState*s){
  Theorem carrier=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-carrier"));
  Theorem normal=arithmetic_fact(s,"to-nat-idempotent",X,Y);
  (void)fun_product_bound(X,Y,Y);
  FolFold folds[12];size_t nf=prepare(s,folds);Symbol op=require_color_matching_set(s),matching=require_noncrossing_matching(s),
    on=require_noncrossing_matching_on(s),n=unary(require_to_nat(s),X),g=term(matching,X,Y),index=unary(op,X);
  fol_fold_begin(folds+nf++,on);
  Theorem normalized=fol_object_congruence(logic_from_truth(boolean.True,normal),term(on,context.Bvar0,ctx_lift(Y)));
  normalized=matching_exact(logic_close(normalized));
  Theorem p=matching_exact(formula(carrier,n,Y));
  p=proof_trans(p,fol_equal(get_thm(p)->f,get_thm(normalized)->out));p=proof_trans(p,normalized);
  p=proof_trans(p,proof_symm(matching_exact(formula(carrier,X,Y))));
  Theorem def=opened(op,X,X);ThmBody selected=view(get_thm(def)->f,require_select(s));
  Theorem member=proof_trans(proof_congruence(sets.In,proof_refl(Y),def),select_membership(Y,selected.x,selected.y));
  Symbol expected=both(set_in(Y,selected.x),term(matching,n,Y));
  member=proof_trans(member,fol_equal(get_thm(member)->f,expected));
  member=proof_trans(member,proof_congruence(boolean.And,proof_refl(set_in(Y,selected.x)),p));
  Theorem forward=logic_and_right(logic_rewrite(logic_assume(set_in(Y,index)),member));
  Matching m=matching_parts(s,logic_assume(g));
  Theorem ds=fol_object_congruence(m.domain,set_subset(context.Bvar0,ctx_lift(n))),rs=fol_object_congruence(m.range,set_subset(context.Bvar0,ctx_lift(n)));
  Theorem reflex=logic_from_truth(g,set_subset_reflexive(n));
  ds=fol_eq_rewrite_bounded(reflex,logic_eq_symmetry(ds),NULL);rs=fol_eq_rewrite_bounded(reflex,logic_eq_symmetry(rs),NULL);
  Theorem bound=apply(logic_from_truth(g,proof_equation(fun_product_bound(Y,n,n))),bool_implications_conjoin(logic_and_left(m.function),bool_implications_conjoin(ds,rs)));
  bound=logic_rewrite(bound,set_powerset_membership(Y,term(sets.CartProd,n,n)));
  Theorem backward=logic_rewrite_reverse(bool_implications_conjoin(bound,logic_assume(g)),member);
  Theorem result=eq_introduce(bool_implies_antisymm(forward,backward));fol_operators_end(folds,nf);return result;
}
static Theorem matching_normal_zero(DefinitionState*s){
  Theorem number=logic_from_truth(boolean.True,set_fact(s,"nat-zero",X,Y));
  Theorem t=apply(logic_from_truth(boolean.True,arithmetic_fact(s,"to-nat-identity",boolean.False,Y)),number);
  return matching_exact(logic_close(t));
}
Theorem four_color_matching_empty(DefinitionState*s){
  Theorem properties=proof_equation(fun_empty_properties()),normal=matching_normal_zero(s);
  Theorem carrier=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-carrier"));
  (void)set_all_empty(Y);
  Symbol z=boolean.False,on=require_noncrossing_matching_on(s),perm=require_permutation_on(s);
  FolFold folds[12];size_t nf=prepare(s,folds);fol_fold_begin(folds+nf++,on);fol_fold_begin(folds+nf++,perm);
  Theorem permdef=opened(perm,z,z);
  properties=proof_trans(properties,fol_equal(get_thm(properties)->f,get_thm(permdef)->f));
  properties=proof_trans(properties,proof_symm(permdef));
  Theorem def=opened(on,z,z);ThmBody parts=view(get_thm(def)->f,boolean.And),rest=view(parts.y,boolean.And),
    inv=view(rest.x,quantifiers.AllImpl),cross=view(rest.y,quantifiers.AllImpl),cond=view(cross.x,boolean.And);
  Theorem vacuous=proof_congruence(boolean.And,set_empty(view(cond.x,sets.In).x),set_empty(view(cond.y,sets.In).x));
  vacuous=proof_trans(vacuous,bool_evaluate(both(z,z)));
  Theorem crossEq=proof_congruence(quantifiers.AllImpl,vacuous,proof_refl(cross.y));
  Theorem empty=proof_equation(set_all_empty(cross.y));
  Theorem emptyInput=proof_congruence(quantifiers.AllImpl,set_empty(context.Bvar0),proof_refl(cross.y));
  emptyInput=proof_trans(proof_symm(fol_equal(get_thm(emptyInput)->out,get_thm(empty)->out)),emptyInput);
  crossEq=proof_trans(crossEq,proof_trans(proof_symm(emptyInput),empty));
  Theorem inverse=proof_equation(set_all_empty(inv.y));
  inverse=proof_trans(fol_equal(rest.x,get_thm(inverse)->out),inverse);
  Theorem clauses=proof_congruence(boolean.And,proof_symm(properties),proof_congruence(boolean.And,inverse,crossEq));
  FolFold rawperm;fol_unfold_begin(&rawperm,perm);
  clauses=proof_trans(fol_equal(get_thm(def)->f,get_thm(clauses)->out),clauses);
  fol_fold_end(&rawperm);
  clauses=proof_trans(clauses,bool_evaluate(both(boolean.True,both(boolean.True,boolean.True))));
  Theorem truth=proof_symm(proof_trans(def,clauses));
  Theorem typed=matching_exact(formula(carrier,z,z));
  typed=proof_trans(typed,proof_congruence(on,normal,proof_refl(z)));
  Theorem result=proof_trans(truth,proof_symm(typed));fol_operators_end(folds,nf);return result;
}
Theorem four_color_matching_set_empty(DefinitionState*s){
  Theorem valid=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-empty")),
    characterization=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-set-membership"));
  Theorem normal=matching_normal_zero(s);(void)set_powerset_empty();(void)set_singleton_upper_equal(X,Y);
  FolFold folds[12];size_t nf=prepare(s,folds);Symbol z=boolean.False,op=require_color_matching_set(s),value=unary(op,z);
  Theorem def=opened(op,z,z);ThmBody select=view(get_thm(def)->f,require_select(s));
  Theorem bound=logic_from_truth(boolean.True,set_select_subset(select.x,select.y));
  Theorem cart=proof_congruence(sets.CartProd,normal,normal);cart=proof_trans(cart,set_product_empty(z));
  Theorem power=proof_trans(proof_diagonal_congruence(sets.Powerset,cart),set_powerset_empty());
  Theorem sub=proof_congruence(sets.Subset,def,proof_refl(select.x));
  bound=logic_rewrite_reverse(bound,sub);
  bound=logic_rewrite(bound,proof_congruence(sets.Subset,proof_refl(value),power));
  Theorem inside=logic_from_truth(boolean.True,formula(valid,X,Y));
  inside=logic_rewrite_reverse(inside,matching_exact(formula(characterization,z,z)));
  Theorem result=apply(logic_from_truth(boolean.True,proof_equation(set_singleton_upper_equal(value,z))),bool_implications_conjoin(bound,inside));
  fol_operators_end(folds,nf);return logic_close(result);
}

/* Ordinary graph interfaces use raw choice applications. Keep their checked
 * conversion to the named application at this boundary, not under every fold. */
static Theorem application_definition(Symbol at,Symbol graph,Symbol x) {
  Symbol raw=fun_apply(graph,x);Theorem t=opened(at,graph,x);
  return proof_trans(t,fol_equal(get_thm(t)->f,raw));
}
typedef struct {
  Matching original;Symbol mask,graph;
  Theorem selection;
} Restriction;
static Theorem restriction_parts(const Restriction *r,Theorem member) {
  Symbol x=view(get_thm(member)->y,sets.In).x;
  return fol_rewrite(member,fun_restrict_domain_membership(r->original.m,r->mask,x));
}
static Theorem restriction_value(const Restriction *r,Theorem member) {
  const Matching *p=&r->original;Symbol h=get_thm(member)->x;
  Symbol x=view(get_thm(member)->y,sets.In).x;
  Theorem parts=restriction_parts(r,member);
  Theorem value=apply(logic_from_truth(h,proof_equation(fun_restrict_value(p->m,r->mask,x))),
    bool_implications_conjoin(logic_weaken(h,p->function),parts));
  Theorem first=application_definition(p->at,r->graph,x),second=application_definition(p->at,p->m,x);
  return logic_rewrite(value,proof_congruence(equality_axioms.Eq,proof_symm(first),proof_symm(second)));
}
/* Produce the three pointwise properties together, then reuse their quantified
 * theorem for both the range proof and the matching's involution condition. */
static Theorem restriction_point(const Restriction *r,Theorem member) {
  const Matching *p=&r->original;Symbol h=get_thm(member)->x;
  Symbol x=view(get_thm(member)->y,sets.In).x,j=mate(p,x),rx=term(p->at,r->graph,x);
  Theorem parts=restriction_parts(r,member),old_domain=logic_and_left(parts);
  Theorem original_member=in_carrier(p,old_domain);
  Theorem value=restriction_value(r,member);
  Theorem invariant=apply(fol_all_eliminate(logic_weaken(h,r->selection),x),old_domain);
  Theorem js=logic_eq_rewrite(logic_and_right(parts),invariant);
  Theorem jn=mate_member(p,original_member);
  Theorem jd=logic_eq_rewrite(jn,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,p->domain)),j,true));
  Theorem jmember=fol_rewrite_reverse(bool_implications_conjoin(jd,js),fun_restrict_domain_membership(p->m,r->mask,j));
  Theorem closed=logic_eq_rewrite(jmember,logic_eq_argument(sets.In,logic_eq_symmetry(value),fun_domain(r->graph),false));
  Theorem old=apply(fol_all_eliminate(logic_weaken(h,p->involution),x),original_member);
  Theorem twice=fol_object_congruence(value,term(p->at,ctx_lift(r->graph),context.Bvar0));
  twice=logic_eq_transitive(twice,restriction_value(r,jmember));
  twice=logic_eq_transitive(twice,logic_and_right(old));
  Theorem equality=logic_eq_argument(equality_axioms.Eq,logic_eq_symmetry(value),x,false);
  equality=logic_eq_argument(boolean.Not,equality,boolean.False,false);
  Theorem free=logic_eq_rewrite(logic_and_left(old),equality);
  theory_require(get_thm(closed)->y==set_in(rx,fun_domain(r->graph)),"restricted matching preserves domain");
  return bool_implications_conjoin(closed,bool_implications_conjoin(free,twice));
}
Theorem four_color_matching_restriction(DefinitionState *s,Symbol target) {
  Symbol on=require_noncrossing_matching_on(s),at=require_graph_apply(s);
  FolFold folds[10];size_t nf=prepare(s,folds);
  FolOperator ops[]={{on,0,2},{require_intersection(s),0,2}};
  fol_operators_begin(folds+nf,2,ops);nf+=2;
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x;
  Theorem matching=logic_and_left(logic_assume(g));ThmBody args=view(get_thm(matching)->y,on);
  Matching p=matching_parts_for(s,matching,on,args.x);
  Symbol mask=Y,r=fun_restrict(p.m,mask),c=set_intersect2(p.n,mask),d=fun_domain(r);
  Theorem selection=logic_and_right(logic_assume(g));
  selection=fol_rewrite(selection,opened(require_matching_selection(s),p.m,mask));
  Theorem domain=logic_from_truth(g,proof_equation(eq_introduce(fun_restrict_domain_intersection(p.m,mask))));
  domain=aligned(domain,eq_value(d,set_intersect2(fun_domain(p.m),mask)));
  Theorem meet=fol_object_congruence(p.domain,set_intersect2(context.Bvar0,ctx_lift(mask)));
  domain=logic_eq_transitive(domain,meet);
  Theorem function=apply(logic_from_truth(g,proof_equation(fun_restrict_function(p.m,mask))),p.function);
  Restriction restriction={p,mask,r,selection};
  Symbol b=context.Bvar0,rb=term(at,ctx_lift(r),b);
  Symbol pointwise=quant_all_implies(set_in(b,ctx_lift(d)),
    both(set_in(rb,ctx_lift(d)),both(unary(boolean.Not,eq_value(rb,b)),eq_value(term(at,ctx_lift(r),rb),b))));
  Symbol x=fol_witness(pointwise,false),h=both(g,set_in(x,d));
  Theorem properties=restriction_point(&restriction,logic_and_right(logic_assume(h)));
  properties=fol_all_intro(pointwise,logic_curry(properties));

  /* Surjectivity is a general property of a domain-preserving involution. */
  Theorem range_law=proof_equation(fun_involution_range(r));
  Symbol range_all=view(view(get_thm(range_law)->f,boolean.Impl).x,boolean.And).y;
  x=fol_witness(range_all,false);h=both(g,set_in(x,d));
  Theorem at_x=apply(fol_all_eliminate(logic_weaken(h,properties),x),logic_and_right(logic_assume(h)));
  Theorem for_range=bool_implications_conjoin(logic_and_left(at_x),logic_and_right(logic_and_right(at_x)));
  /* This library boundary uses raw applications; unfold just graphApply. */
  FolFold raw_apply;fol_unfold_begin(&raw_apply,at);
  Theorem all_range=fol_all_intro(range_all,logic_curry(for_range));
  fol_fold_end(&raw_apply);
  Theorem range=apply(logic_from_truth(g,range_law),bool_implications_conjoin(function,all_range));
  range=aligned(range,eq_value(fun_image(r),d));
  range=logic_eq_transitive(range,domain);

  Theorem inj=apply(logic_from_truth(g,proof_equation(fun_restrict_injective(p.m,mask))),p.injective);
  Theorem perm=bool_implications_conjoin(inj,bool_implications_conjoin(domain,range));
  perm=aligned(perm,get_thm(opened(require_permutation_on(s),c,r))->f);
  perm=fol_rewrite_reverse(perm,opened(require_permutation_on(s),c,r));
  Theorem def=opened(on,c,r);ThmBody shape=view(get_thm(def)->f,boolean.And),extra=view(shape.y,boolean.And);

  x=fol_witness(extra.x,false);h=both(g,set_in(x,c));
  Theorem member=logic_eq_rewrite(logic_and_right(logic_assume(h)),
    logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,domain)),x,true));
  at_x=apply(fol_all_eliminate(logic_weaken(h,properties),x),member);
  Theorem inv=fol_all_intro(extra.x,logic_curry(logic_and_right(at_x)));

  Symbol pair=fol_witness(extra.y,false),i=unary(boolean.P0,pair),j=unary(boolean.P1,pair);
  Symbol premise=both(set_in(i,c),set_in(j,c));h=both(g,premise);
  Theorem given=logic_and_right(logic_assume(h));
  Theorem members[2]={logic_and_left(given),logic_and_right(given)},values[2],old_members[2];
  Symbol elements[2]={i,j};
  for(unsigned k=0;k<2;++k) {
    Theorem in_domain=logic_eq_rewrite(members[k],
      logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,domain)),elements[k],true));
    values[k]=restriction_value(&restriction,in_domain);
    old_members[k]=in_carrier(&p,logic_and_left(restriction_parts(&restriction,in_domain)));
  }
  Theorem forbidden=noncross(&p,old_members[0],old_members[1],i,j);
  /* Only the two mate values differ; the port-order comparisons are unchanged. */
  Theorem middle=logic_eq_argument(sets.In,values[0],j,true);
  Theorem last=logic_eq_congruence(sets.In,values[0],values[1]);
  Theorem crossing=logic_eq_congruence(boolean.And,middle,last);
  crossing=logic_eq_argument(boolean.And,crossing,set_in(i,j),true);
  crossing=logic_eq_argument(boolean.Not,crossing,boolean.False,false);
  forbidden=logic_eq_rewrite(forbidden,logic_eq_symmetry(crossing));
  Theorem nc=fol_all_intro(extra.y,logic_curry(forbidden));
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(perm,bool_implications_conjoin(inv,nc)),def);
  /* Restore the public graphRestrict and intersection application views. */
  ThmBody wanted=view(st.y,on);
  Theorem restrict_def=opened(require_graph_restrict(s),p.m,mask);
  restrict_def=proof_trans(restrict_def,fol_equal(get_thm(restrict_def)->f,r));
  Theorem carrier=fol_equal(wanted.x,c);
  Theorem wrapper=proof_congruence(on,carrier,restrict_def);
  result=fol_rewrite_reverse(result,wrapper);
  fol_operators_end(folds,nf);return result;
}

Theorem four_color_matching_chord_restriction(DefinitionState *s,Symbol target) {
  Theorem carrier=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-carrier"));
  Theorem selection=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-chord-selection"));
  Theorem restriction=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-restriction"));
  Symbol on=require_noncrossing_matching_on(s);
  FolFold folds[10];size_t nf=prepare(s,folds);
  FolOperator ops[]={{on,0,2},{require_intersection(s),0,2}};
  fol_operators_begin(folds+nf,2,ops);nf+=2;
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x;
  Theorem source=logic_and_left(logic_assume(g));
  ThmBody args=view(get_thm(source)->y,require_noncrossing_matching(s));
  ThmBody result_args=view(st.y,on);
  Symbol mask=view(result_args.y,require_graph_restrict(s)).y;
  Theorem same=logic_from_truth(g,formula(carrier,args.x,args.y));
  source=logic_eq_rewrite(source,same);
  Theorem chosen=apply(logic_from_truth(g,formula(selection,X,Y)),logic_assume(g));
  Symbol data=term(boolean.Pair,unary(require_to_nat(s),args.x),args.y);
  Theorem law=formula(restriction,data,mask);
  Theorem result=apply(logic_from_truth(g,law),bool_implications_conjoin(source,chosen));
  result=aligned(result,st.y);
  fol_operators_end(folds,nf);return result;
}

/* Evenness only needs the involution part; noncrossing remains for consumers. */
Theorem four_color_matching_even(DefinitionState *s,Symbol target) {
  Theorem raw=require_cardinal_theorem(s,cardinal_challenge("finite-involution-even"));
  FolFold folds[11];size_t nf=prepare(s,folds);
  Symbol on=require_noncrossing_matching_on(s),finite=require_finite(s),parity=require_set_parity(s);
  fol_fold_begin(folds+nf++,on);fol_fold_begin(folds+nf++,parity);fol_fold_begin(folds+nf++,finite);
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x;
  Theorem given=logic_assume(g);Matching p=matching_parts_for(s,logic_and_right(given),on,X);
  Symbol q=fun_involution_condition(p.m),x=fol_witness(q,false),h=both(g,set_in(x,fun_domain(p.m)));
  Theorem dm=logic_and_right(logic_assume(h)),member=in_carrier(&p,dm);
  Theorem mateIn=mate_member(&p,member);
  mateIn=logic_eq_rewrite(mateIn,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,p.domain)),mate(&p,x),true));
  Theorem inv=apply(fol_all_eliminate(logic_weaken(h,p.involution),x),member);
  Theorem at=bool_implications_conjoin(mateIn,bool_implications_conjoin(logic_and_right(inv),logic_and_left(inv)));
  /* The generic function recipe uses raw application; change this one boundary
   * under its quantified body, rather than unfolding the matching itself. */
  FolFold application;fol_unfold_begin(&application,p.at);
  Theorem all=fol_all_intro(q,logic_curry(at));fol_fold_end(&application);
  Theorem fin=fol_object_congruence(logic_eq_symmetry(p.domain),unary(finite,context.Bvar0));
  Symbol finiteCarrier=view(get_thm(fin)->y,equality_axioms.Eq).x;
  fin=logic_eq_rewrite(aligned(logic_and_left(given),finiteCarrier),fin);
  Theorem law=formula(raw,p.m,p.m);
  fol_unfold_begin(&application,p.at);
  Theorem result=apply(logic_from_truth(g,law),bool_implications_conjoin(fin,bool_implications_conjoin(p.function,all)));
  fol_fold_end(&application);
  result=aligned(result,eq_value(unary(parity,fun_domain(p.m)),boolean.False));
  Theorem change=fol_object_congruence(p.domain,unary(parity,context.Bvar0));
  result=logic_eq_transitive(logic_eq_symmetry(change),result);
  fol_operators_end(folds,nf);return result;
}


Theorem four_color_matching_union(DefinitionState *s,Symbol target) {
  FolFold folds[8];size_t nf=prepare(s,folds);Symbol selected=require_matching_selection(s);
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x;
  Theorem given=logic_assume(g),premises[2]={logic_and_left(given),logic_and_right(given)};
  ThmBody args=view(st.y,selected),join=view(args.y,sets.Union2);
  Theorem def=opened(selected,args.x,args.y);Symbol q=get_thm(def)->f,i=fol_witness(q,false),j=term(require_graph_apply(s),args.x,i);
  Symbol h=both(g,set_in(i,fun_domain(args.x)));Theorem member=logic_and_right(logic_assume(h)),laws[2];
  for(unsigned k=0;k<2;++k) {
    Symbol mask=k?join.y:join.x;
    Theorem all=fol_rewrite(logic_weaken(h,premises[k]),opened(selected,args.x,mask));
    laws[k]=apply(fol_all_eliminate(all,i),member);
    laws[k]=aligned(laws[k],eq_value(set_in(i,mask),set_in(j,mask)));
  }
  Theorem same=logic_eq_congruence(boolean.Or,laws[0],laws[1]);
  same=logic_rewrite(same,proof_congruence(equality_axioms.Eq,
    proof_symm(set_union2_membership(i,join.x,join.y)),proof_symm(set_union2_membership(j,join.x,join.y))));
  Theorem result=fol_rewrite_reverse(fol_all_intro(q,logic_curry(same)),def);
  fol_operators_end(folds,nf);return result;
}
Theorem four_color_matching_edge(DefinitionState *s,Symbol target) {
  Theorem closure=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-selection-closure"));
  FolFold folds[8];size_t nf=prepare(s,folds);
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x;
  Matching p=matching_parts(s,logic_and_left(logic_assume(g)));
  Symbol a=Y,b=mate(&p,a),mask=set_upair(a,b);
  Theorem am=logic_and_right(logic_assume(g)),twice=involution(&p,am);
  Theorem law=formula(closure,X,mask);
  Symbol q=view(view(get_thm(law)->f,boolean.Impl).x,boolean.And).y;
  Symbol i=fol_witness(q,false),j=mate(&p,i);
  Symbol premise=get_thm(fol_evaluate(i,view(q,quantifiers.AllImpl).x))->f,h=both(g,premise);
  Theorem member=logic_and_right(logic_and_right(logic_assume(h)));
  member=fol_rewrite(member,set_upair_membership(i,a,b));
  ThmBody options=view(get_thm(member)->y,boolean.Or);Theorem cases[2];
  for(unsigned k=0;k<2;++k) {
    Symbol c=both(h,k?options.y:options.x),value=k?a:b;
    Theorem changed=fol_object_congruence(logic_and_right(logic_assume(c)),term(p.at,ctx_lift(p.m),context.Bvar0));
    if(k)changed=logic_eq_transitive(changed,logic_weaken(c,twice));
    Theorem known=logic_from_truth(c,proof_equation(eq_reflexive(value)));
    known=logic_or_intro(known,k?eq_value(a,b):eq_value(b,a),!k);
    known=logic_rewrite_reverse(known,set_upair_membership(value,a,b));
    cases[k]=logic_eq_rewrite(known,logic_eq_argument(sets.In,logic_eq_symmetry(changed),mask,false));
    cases[k]=aligned(cases[k],set_in(j,mask));
  }
  Theorem all=fol_all_intro(q,logic_curry(logic_or_cases(member,cases[0],cases[1])));
  Theorem result=apply(logic_from_truth(g,law),bool_implications_conjoin(p.matching,all));
  fol_operators_end(folds,nf);return result;
}

static Theorem cardinal_fact(DefinitionState *s,const char *name,Symbol a,Symbol b) {
  return formula(require_cardinal_theorem(s,cardinal_challenge(name)),a,b);
}
/* Specialize the general restriction to a subset, eliminating its intersection
 * with the carrier by the set lattice law. */
static Theorem restrict_to_subset(DefinitionState *s,Theorem restriction,Theorem source,
                                  Theorem selection,Theorem subset,Symbol n,Symbol m,Symbol mask) {
  Symbol g=get_thm(source)->x,on=require_noncrossing_matching_on(s),r=term(require_graph_restrict(s),m,mask);
  Theorem law=formula(restriction,term(boolean.Pair,n,m),mask);
  Theorem result=apply(logic_from_truth(g,law),bool_implications_conjoin(source,selection));
  Theorem same=apply(logic_from_truth(g,proof_equation(set_lattice_selected(false,mask,n))),subset);
  same=logic_eq_transitive(logic_from_truth(g,proof_equation(eq_introduce(set_lattice_commutative(false,n,mask)))),same);
  Theorem change=fol_object_congruence(same,term(on,context.Bvar0,ctx_lift(r)));
  result=aligned(result,term(on,set_intersect2(n,mask),r));
  change=aligned(change,eq_value(term(on,set_intersect2(n,mask),r),term(on,mask,r)));
  return logic_eq_rewrite(result,change);
}
/* The same carrier identity is used by restriction and reconstruction. */
static Theorem chord_prefix(DefinitionState *s,Symbol inside,Symbol j,Theorem partition) {
  Symbol g=get_thm(partition)->x,z=boolean.False,succ=require_successor(s);
  Theorem regroup=proof_congruence(sets.Union2,proof_refl(inside),proof_symm(set_union_singletons(z,j)));
  regroup=proof_trans(regroup,proof_symm(set_lattice_associative(true,inside,set_singleton(z),set_singleton(j))));
  Theorem result=fol_object_congruence(partition,set_union2(context.Bvar0,ctx_lift(set_singleton(j))));
  result=logic_eq_transitive(logic_from_truth(g,proof_equation(eq_introduce(regroup))),result);
  Theorem succDef=opened(succ,j,j);succDef=proof_trans(succDef,fol_equal(get_thm(succDef)->f,set_union2(j,set_singleton(j))));
  result=logic_eq_transitive(result,logic_from_truth(g,proof_equation(eq_introduce(proof_symm(succDef)))));
  return aligned(result,eq_value(set_union2(inside,set_upair(z,j)),unary(succ,j)));
}
Theorem four_color_matching_first_split(DefinitionState *s,Symbol target) {
  const char *names[]={"matching-carrier","matching-chord-selection","matching-edge-selection",
    "matching-selection-union","matching-selection-complement","matching-restriction","matching-even"};
  Theorem laws[7];
  for(unsigned k=0;k<7;++k)laws[k]=require_four_color_finitary_theorem(s,four_color_finitary_challenge(names[k]));
  const char *setNames[]={"nat-member","ordinal-zero-partition"};
  for(unsigned k=0;k<2;++k)require_set_theory_theorem(s,set_theory_challenge(setNames[k]));
  const char *cardNames[]={"natural-cardinality","finite-subset","finite-parity-insert"};
  for(unsigned k=0;k<3;++k)require_cardinal_theorem(s,cardinal_challenge(cardNames[k]));
  require_arithmetic_theorem(s,arithmetic_challenge("to-nat-closed"));
  require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
  FolFold folds[16];size_t nf=prepare(s,folds);
  Symbol on=require_noncrossing_matching_on(s),finite=require_finite(s),sp=require_set_parity(s),
    np=require_natural_parity(s),card=require_cardinality(s),selected=require_matching_selection(s),succ=require_successor(s);
  FolOperator ops[]={{on,0,2},{finite,0,1},{sp,0,1},{np,0,1},{card,0,1},{require_intersection(s),0,2},{succ,0,1}};
  fol_operators_begin(folds+nf,7,ops);nf+=7;
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x,z=boolean.False;
  Theorem given=logic_assume(g);Matching p=matching_parts(s,logic_and_left(given));
  Theorem zeroIn=aligned(logic_and_right(given),set_in(z,p.n));
  Symbol j=mate(&p,z),pred=set_in(z,context.Bvar0),inside=set_select(j,pred),sj=unary(succ,j),outside=set_difference(p.n,sj);
  Symbol rawCount=view(get_thm(p.matching)->y,require_noncrossing_matching(s)).x;
  Theorem jm=mate_member(&p,zeroIn),numberN=logic_from_truth(g,arithmetic_fact(s,"to-nat-closed",rawCount,rawCount));
  numberN=aligned(numberN,unary(require_natural(s),p.n));
  Theorem numberJ=apply(logic_from_truth(g,set_fact(s,"nat-member",p.n,j)),bool_implications_conjoin(numberN,jm));
  Theorem ordN=logic_and_left(fol_rewrite(numberN,opened(require_natural(s),p.n,p.n)));
  Theorem ordJ=logic_and_left(fol_rewrite(numberJ,opened(require_natural(s),j,j)));
  Theorem nonzero=logic_and_left(apply(fol_all_eliminate(p.involution,z),zeroIn));
  Theorem partition=apply(logic_from_truth(g,set_fact(s,"ordinal-zero-partition",j,j)),bool_implications_conjoin(ordJ,nonzero));
  partition=aligned(partition,eq_value(set_union2(inside,set_singleton(z)),j));

  /* Both masks lie inside N. Establish the bound once; retain original labels. */
  Theorem transN=logic_and_left(fol_rewrite(ordN,opened(require_ordinal(s),p.n,p.n)));
  transN=aligned(transN,set_subset(set_bigunion(p.n),p.n));
  Symbol w=set_subset_witness(j,p.n),h=both(g,set_in(w,j));
  Theorem wm=set_theory_transitive_member(p.n,j,w,logic_weaken(h,transN),logic_weaken(h,jm),logic_and_right(logic_assume(h)));
  Theorem jSubset=set_subset_intro(j,p.n,logic_curry(wm));
  Theorem iSubsetJ=logic_from_truth(g,proof_equation(set_select_subset(j,pred)));
  Theorem iSubset=bool_implication_transitive(bool_implications_conjoin(iSubsetJ,jSubset),set_subset_transitive(inside,j,p.n));
  Theorem same=logic_from_truth(g,formula(laws[0],rawCount,p.m));
  Theorem carrier=logic_eq_rewrite(p.matching,same);
  Theorem iSelected=apply(logic_from_truth(g,formula(laws[1],X,z)),given);
  iSelected=aligned(iSelected,term(selected,p.m,inside));
  Theorem inner=restrict_to_subset(s,laws[5],carrier,iSelected,iSubset,p.n,p.m,inside);

  /* Even interior plus the fresh zero gives an odd partner. */
  Theorem cardJ=apply(logic_from_truth(g,proof_equation(cardinal_natural_value(s,j))),numberJ);
  Theorem change=fol_object_congruence(cardJ,unary(require_natural(s),context.Bvar0));
  Theorem finiteJ=logic_eq_rewrite(numberJ,logic_eq_symmetry(change));
  finiteJ=fol_rewrite_reverse(finiteJ,opened(finite,j,j));
  Theorem finiteI=apply(logic_from_truth(g,cardinal_fact(s,"finite-subset",inside,j)),bool_implications_conjoin(finiteJ,iSubsetJ));
  Theorem even=apply(logic_from_truth(g,formula(laws[6],inside,term(require_graph_restrict(s),p.m,inside))),bool_implications_conjoin(finiteI,inner));
  Theorem nozero=select_membership(z,j,pred);
  nozero=proof_trans(nozero,proof_congruence(boolean.And,proof_refl(set_in(z,j)),set_empty(z)));
  nozero=proof_trans(nozero,bool_and_false(set_in(z,j)));
  Theorem notfalse=boolean_equation(unary(boolean.Not,z),boolean.True,0,NULL);
  nozero=proof_symm(proof_trans(proof_diagonal_congruence(boolean.Not,nozero),notfalse));
  Theorem odd=apply(logic_from_truth(g,cardinal_fact(s,"finite-parity-insert",inside,z)),bool_implications_conjoin(finiteI,logic_from_truth(g,nozero)));
  change=fol_object_congruence(partition,unary(sp,context.Bvar0));
  odd=logic_eq_transitive(logic_eq_symmetry(change),odd);
  change=logic_eq_congruence(boolean.Not,even,even);
  odd=logic_eq_transitive(odd,change);
  odd=logic_eq_transitive(odd,logic_from_truth(g,proof_equation(eq_introduce(notfalse))));
  Theorem parityView=fol_object_congruence(cardJ,unary(np,context.Bvar0));
  parityView=logic_rewrite(parityView,proof_congruence(equality_axioms.Eq,proof_symm(opened(sp,j,j)),proof_refl(unary(np,j))));
  odd=logic_eq_transitive(logic_eq_symmetry(parityView),odd);

  /* I union {0,j} is the prefix through j; its complement is invariant too. */
  Symbol edge=set_upair(z,j),prefix=set_union2(inside,edge);
  Theorem edgeSelected=apply(logic_from_truth(g,formula(laws[2],X,z)),given);
  Theorem prefixSelected=apply(logic_from_truth(g,formula(laws[3],p.m,term(boolean.Pair,inside,edge))),bool_implications_conjoin(iSelected,edgeSelected));
  Theorem prefixEq=chord_prefix(s,inside,j,partition);
  change=fol_object_congruence(prefixEq,term(selected,ctx_lift(p.m),context.Bvar0));
  prefixSelected=logic_eq_rewrite(aligned(prefixSelected,term(selected,p.m,prefix)),change);
  Theorem complement=apply(logic_from_truth(g,formula(laws[4],X,sj)),p.matching);
  complement=aligned(complement,eq_value(term(selected,p.m,sj),term(selected,p.m,outside)));
  Theorem oSelected=logic_eq_rewrite(prefixSelected,complement);
  oSelected=aligned(oSelected,term(selected,p.m,outside));
  Theorem oSubset=logic_from_truth(g,proof_equation(set_difference_subset(p.n,sj)));
  Theorem outer=restrict_to_subset(s,laws[5],carrier,oSelected,oSubset,p.n,p.m,outside);
  Theorem result=bool_implications_conjoin(bool_implications_conjoin(jm,odd),bool_implications_conjoin(inner,outer));
  result=aligned(result,st.y);fol_operators_end(folds,nf);return result;
}

/* Order transport uses a single conjugate graph.  All points are pulled back
 * through the range witness of the relabeling, never through an enumeration. */
typedef struct {
  Matching source;Symbol f,q,guard;
  Theorem injective,function,order;
} Transport;
static Theorem raw_apply_congruence(Theorem equality,Symbol graph,Symbol a,Symbol b) {
  return aligned(fol_object_congruence(equality,fun_apply(ctx_lift(graph),context.Bvar0)),
                 eq_value(fun_apply(graph,a),fun_apply(graph,b)));
}
static Theorem source_point(const Transport *t,Theorem member,Symbol x) {
  const Matching *p=&t->source;
  member=aligned(member,set_in(x,p->n));
  Theorem closed=mate_member(p,member);
  Theorem inv=apply(fol_all_eliminate(logic_weaken(get_thm(member)->x,p->involution),x),member);
  Symbol mx=fun_apply(p->m,x);
  Theorem result=bool_implications_conjoin(closed,
    bool_implications_conjoin(logic_and_right(inv),logic_and_left(inv)));
  return aligned(result,both(set_in(mx,fun_domain(t->f)),
    both(eq_value(fun_apply(p->m,mx),x),unary(boolean.Not,eq_value(mx,x)))));
}
/* origin is u=f(x); x is accompanied by its domain membership. */
static Theorem transported_value(const Transport *t,Symbol u,Symbol x,Theorem member,Theorem origin) {
  Symbol h=get_thm(member)->x,fx=fun_apply(t->f,x);
  Theorem result=apply(logic_from_truth(h,proof_equation(fun_conjugate_value(t->f,t->source.m,x))),
    bool_implications_conjoin(logic_weaken(h,t->injective),member));
  result=aligned(result,eq_value(fun_apply(t->q,fx),fun_apply(t->f,fun_apply(t->source.m,x))));
  return logic_eq_transitive(raw_apply_congruence(origin,t->q,u,fx),result);
}
static Theorem transported_point(const Transport *t,Theorem member,Symbol u) {
  Symbol h=get_thm(member)->x,x;
  Theorem origin=fun_range_witness(t->f,u,logic_weaken(h,t->function),member,&x);
  origin=aligned(origin,both(set_in(x,fun_domain(t->f)),eq_value(u,fun_apply(t->f,x))));
  Theorem xm=logic_and_left(origin),ux=logic_and_right(origin),old=source_point(t,xm,x);
  Theorem mm=logic_and_left(old),twice=logic_and_left(logic_and_right(old)),free=logic_and_right(logic_and_right(old));
  Symbol m=t->source.m,mx=fun_apply(m,x),fx=fun_apply(t->f,x),fmx=fun_apply(t->f,mx),qu=fun_apply(t->q,u);
  Theorem value=transported_value(t,u,x,xm,ux);
  Theorem closed=apply(logic_from_truth(h,proof_equation(fun_apply_range(t->f,mx))),
    bool_implications_conjoin(logic_weaken(h,t->function),mm));
  closed=logic_eq_rewrite(closed,logic_eq_argument(sets.In,logic_eq_symmetry(value),fun_image(t->f),false));
  Theorem second=apply(logic_from_truth(h,proof_equation(fun_conjugate_value(t->f,m,mx))),
    bool_implications_conjoin(logic_weaken(h,t->injective),mm));
  Theorem qtwice=raw_apply_congruence(value,t->q,qu,fmx);
  qtwice=logic_eq_transitive(qtwice,second);
  qtwice=logic_eq_transitive(qtwice,raw_apply_congruence(twice,t->f,fun_apply(m,mx),x));
  qtwice=logic_eq_transitive(qtwice,logic_eq_symmetry(ux));
  Symbol equal=eq_value(qu,u),k=both(h,equal);
  Theorem image_equal=logic_eq_transitive(logic_eq_symmetry(logic_weaken(k,value)),logic_and_right(logic_assume(k)));
  image_equal=logic_eq_transitive(image_equal,logic_weaken(k,ux));
  image_equal=aligned(image_equal,eq_value(fmx,fx));
  Theorem injection=logic_from_truth(k,proof_equation(fun_injective_values(t->f,mx,x)));
  Theorem canceled=apply(injection,bool_implications_conjoin(logic_weaken(k,t->injective),
    bool_implications_conjoin(bool_implications_conjoin(logic_weaken(k,mm),logic_weaken(k,xm)),image_equal)));
  Theorem nofix=logic_curry(logic_contradiction(canceled,logic_weaken(k,free),boolean.False));
  nofix=logic_rewrite(nofix,boolean_equation(term(boolean.Impl,equal,boolean.False),unary(boolean.Not,equal),1,&equal));
  return bool_implications_conjoin(closed,bool_implications_conjoin(qtwice,nofix));
}
static Theorem transported_order(const Transport *t,Symbol a,Symbol b,Theorem am,Theorem bm) {
  Symbol h=get_thm(am)->x;
  Theorem result=apply(fol_all_eliminate(logic_weaken(h,t->order),term(boolean.Pair,a,b)),
    bool_implications_conjoin(am,bm));
  return aligned(result,eq_value(set_in(a,b),set_in(fun_apply(t->f,a),fun_apply(t->f,b))));
}
typedef struct {
  Theorem perm,involution,properties,domain;
} TransportedMatching;

static TransportedMatching transport_matching_structure(const Transport *t,Theorem definition) {
  DefinitionState *s=t->source.s;
  Symbol g=t->guard,f=t->f,m=t->source.m,q=t->q,range=fun_image(f),d=fun_domain(q);
  Theorem domain=aligned(logic_from_truth(g,fun_conjugate_domain(f,m)),eq_value(d,range));
  Theorem qfunction=aligned(logic_from_truth(g,fun_conjugate_function(f,m)),fun_function(q));
  Symbol condition=fun_involution_condition(q),u=fol_witness(condition,false),h=both(g,set_in(u,d));
  Theorem member=logic_eq_rewrite(logic_and_right(logic_assume(h)),
    logic_eq_argument(sets.In,logic_weaken(h,domain),u,true));
  Theorem point=transported_point(t,member,u);
  Theorem closed=logic_eq_rewrite(logic_and_left(point),
    logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,domain)),fun_apply(q,u),true));
  Theorem properties=fol_all_intro(condition,logic_curry(bool_implications_conjoin(closed,logic_and_right(point))));
  Theorem qinj=apply(logic_from_truth(g,proof_equation(fun_involution_injective(q))),
    bool_implications_conjoin(qfunction,properties));
  Theorem range_law=proof_equation(fun_involution_range(q));
  Symbol range_all=view(view(get_thm(range_law)->f,boolean.Impl).x,boolean.And).y;
  u=fol_witness(range_all,false);h=both(g,set_in(u,d));
  point=apply(fol_all_eliminate(logic_weaken(h,properties),u),logic_and_right(logic_assume(h)));
  Theorem range_properties=fol_all_intro(range_all,logic_curry(bool_implications_conjoin(logic_and_left(point),logic_and_left(logic_and_right(point)))));
  Theorem qrange=apply(logic_from_truth(g,range_law),bool_implications_conjoin(qfunction,range_properties));
  qrange=aligned(qrange,eq_value(fun_image(q),d));
  qrange=logic_eq_transitive(qrange,domain);
  Theorem perm=bool_implications_conjoin(qinj,bool_implications_conjoin(domain,qrange));
  perm=aligned(perm,get_thm(opened(require_permutation_on(s),range,q))->f);
  perm=fol_rewrite_reverse(perm,opened(require_permutation_on(s),range,q));
  ThmBody extra=view(view(get_thm(definition)->f,boolean.And).y,boolean.And);
  u=fol_witness(extra.x,false);h=both(g,set_in(u,range));
  member=logic_eq_rewrite(logic_and_right(logic_assume(h)),logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,domain)),u,true));
  point=logic_and_right(apply(fol_all_eliminate(logic_weaken(h,properties),u),member));
  Theorem inv=fol_all_intro(extra.x,logic_curry(bool_implications_conjoin(logic_and_right(point),logic_and_left(point))));
  return (TransportedMatching){.perm=perm,.involution=inv,.properties=properties,.domain=domain};
}

Theorem four_color_matching_transport(DefinitionState *s,Symbol target) {
  Symbol on=require_noncrossing_matching_on(s),at=require_graph_apply(s);
  FolFold folds[10];size_t nf=prepare(s,folds);fol_fold_begin(folds+nf++,on);
  /* General function recipes use raw application. Only this small named view
   * is unfolded at their boundary; matching and graph constructors stay named. */
  FolFold application;fol_unfold_begin(&application,at);
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x,f=X,m=Y;
  Theorem given=logic_assume(g),inj=logic_and_left(given),rest=logic_and_right(given);
  inj=fol_rewrite(inj,opened(require_injective_function(s),f,f));
  inj=aligned(inj,fun_injective(f));Theorem function=logic_and_left(inj);
  Matching p=matching_parts_for(s,logic_and_left(rest),on,fun_domain(f));
  Transport t={p,f,fun_conjugate(f,m),g,inj,function,logic_and_right(rest)};
  Symbol range=fun_image(f),q=t.q;
  Theorem def=opened(on,range,q);
  TransportedMatching structure=transport_matching_structure(&t,def);
  ThmBody extra=view(view(get_thm(def)->f,boolean.And).y,boolean.And);
  Symbol uv=fol_witness(extra.y,false),v=unary(boolean.P1,uv),u=unary(boolean.P0,uv);
  Symbol h=both(g,both(set_in(u,range),set_in(v,range)));
  Theorem members=logic_and_right(logic_assume(h));Symbol x,y;
  Theorem xo=fun_range_witness(f,u,logic_weaken(h,function),logic_and_left(members),&x);
  Theorem yo=fun_range_witness(f,v,logic_weaken(h,function),logic_and_right(members),&y);
  xo=aligned(xo,both(set_in(x,fun_domain(f)),eq_value(u,fun_apply(f,x))));
  yo=aligned(yo,both(set_in(y,fun_domain(f)),eq_value(v,fun_apply(f,y))));
  Theorem xm=logic_and_left(xo),ym=logic_and_left(yo),ux=logic_and_right(xo),vy=logic_and_right(yo);
  Symbol mx=fun_apply(m,x),my=fun_apply(m,y);
  Theorem mxm=logic_and_left(source_point(&t,xm,x)),mym=logic_and_left(source_point(&t,ym,y));
  Theorem qx=transported_value(&t,u,x,xm,ux),qy=transported_value(&t,v,y,ym,vy);
  Theorem comparisons[3];
  comparisons[0]=logic_eq_transitive(logic_eq_congruence(sets.In,ux,vy),logic_eq_symmetry(transported_order(&t,x,y,xm,ym)));
  comparisons[1]=logic_eq_transitive(logic_eq_congruence(sets.In,vy,qx),logic_eq_symmetry(transported_order(&t,y,mx,ym,mxm)));
  comparisons[2]=logic_eq_transitive(logic_eq_congruence(sets.In,qx,qy),logic_eq_symmetry(transported_order(&t,mx,my,mxm,mym)));
  Theorem crossing=logic_eq_congruence(boolean.And,comparisons[0],logic_eq_congruence(boolean.And,comparisons[1],comparisons[2]));
  crossing=logic_eq_argument(boolean.Not,crossing,boolean.False,false);
  Theorem forbidden=noncross(&p,xm,ym,x,y);
  forbidden=aligned(forbidden,unary(boolean.Not,both(set_in(x,y),both(set_in(y,mx),set_in(mx,my)))));
  forbidden=logic_eq_rewrite(forbidden,logic_eq_symmetry(crossing));
  Theorem nc=fol_all_intro(extra.y,logic_curry(forbidden));
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(structure.perm,bool_implications_conjoin(structure.involution,nc)),def);
  /* One final checked conversion restores graphConjugate and image aliases. */
  result=aligned(result,st.y);
  fol_fold_end(&application);fol_operators_end(folds,nf);return result;
}

#include "matching-cyclic.inc"
#include "matching-selection-edges.inc"
#include "matching-prepend-pair.inc"
#include "matching-leading-mates.inc"
#include "matching-smooth-interval.inc"
#include "matching-smooth-mask.inc"

static Symbol transport_pullback(const Transport *t,Symbol mask) {
  return set_select(fun_domain(t->f),set_in(fun_apply(ctx_lift(t->f),context.Bvar0),ctx_lift(mask)));
}
/* Under carrier membership, membership in a pulled-back mask is the image
 * point's membership. No subset restriction on the arbitrary mask is needed. */
static Theorem pullback_membership(const Transport *t,Symbol mask,Symbol x,Theorem member) {
  Symbol h=get_thm(member)->x,body=set_in(fun_apply(ctx_lift(t->f),context.Bvar0),ctx_lift(mask));
  Symbol a=set_in(x,transport_pullback(t,mask)),b=set_in(fun_apply(t->f,x),mask);
  Theorem law=select_membership(x,fun_domain(t->f),body);
  law=proof_trans(law,fol_equal(get_thm(law)->f,both(set_in(x,fun_domain(t->f)),b)));
  Theorem forward=logic_and_right(fol_rewrite(logic_and_right(logic_assume(both(h,a))),law));
  Theorem backward=bool_implications_conjoin(logic_weaken(both(h,b),member),logic_and_right(logic_assume(both(h,b))));
  backward=fol_rewrite_reverse(backward,law);
  return logic_equivalence(logic_curry(forward),logic_curry(backward));
}
static Theorem selection_transport_direction(const Transport *t,Symbol mask,bool reverse) {
  DefinitionState *s=t->source.s;Symbol selected=require_matching_selection(s),pulled=transport_pullback(t,mask);
  Symbol left=term(selected,t->q,mask),right=term(selected,t->source.m,pulled);
  Symbol from=reverse?right:left,to=reverse?left:right,h=both(t->guard,from);
  Theorem source=fol_rewrite(logic_and_right(logic_assume(h)),opened(selected,reverse?t->source.m:t->q,reverse?pulled:mask));
  Theorem target=opened(selected,reverse?t->q:t->source.m,reverse?mask:pulled);
  Symbol all=get_thm(target)->f,u=fol_witness(all,false),domain=fun_domain(reverse?t->q:t->source.m);
  Symbol k=both(h,set_in(u,domain)),f=t->f,m=t->source.m;
  Theorem member=logic_and_right(logic_assume(k));
  Theorem domain_q=logic_from_truth(k,fun_conjugate_domain(f,m)),result;
  domain_q=aligned(domain_q,eq_value(fun_domain(t->q),fun_image(f)));
  if(!reverse) {
    Symbol x=u,mx=fun_apply(m,x),fx=fun_apply(f,x);
    Theorem xm=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_weaken(k,t->source.domain),x,true));
    xm=aligned(xm,set_in(x,fun_domain(f)));
    Theorem mxm=logic_and_left(source_point(t,xm,x));
    Theorem range=apply(logic_from_truth(k,proof_equation(fun_apply_range(f,x))),
      bool_implications_conjoin(logic_weaken(k,t->function),xm));
    Theorem qm=logic_eq_rewrite(range,logic_eq_argument(sets.In,logic_eq_symmetry(domain_q),fx,true));
    Theorem same=apply(fol_all_eliminate(logic_weaken(k,source),fx),qm);
    Theorem cv=apply(logic_from_truth(k,proof_equation(fun_conjugate_value(f,m,x))),
      bool_implications_conjoin(logic_weaken(k,t->injective),xm));
    cv=aligned(cv,eq_value(fun_apply(t->q,fx),fun_apply(f,mx)));
    same=aligned(same,eq_value(set_in(fx,mask),set_in(fun_apply(t->q,fx),mask)));
    same=logic_eq_transitive(same,logic_eq_argument(sets.In,cv,mask,false));
    result=logic_eq_transitive(pullback_membership(t,mask,x,xm),same);
    result=logic_eq_transitive(result,logic_eq_symmetry(pullback_membership(t,mask,mx,mxm)));
  } else {
    Theorem in_image=logic_eq_rewrite(member,logic_eq_argument(sets.In,domain_q,u,true));
    Symbol x;Theorem origin=fun_range_witness(f,u,logic_weaken(k,t->function),in_image,&x);
    origin=aligned(origin,both(set_in(x,fun_domain(f)),eq_value(u,fun_apply(f,x))));
    Theorem xm=logic_and_left(origin),ux=logic_and_right(origin);
    Theorem md=logic_eq_rewrite(xm,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(k,t->source.domain)),x,true));
    Theorem same=apply(fol_all_eliminate(logic_weaken(k,source),x),md);
    Symbol mx=fun_apply(m,x);Theorem mxm=logic_and_left(source_point(t,xm,x));
    same=aligned(same,eq_value(set_in(x,pulled),set_in(mx,pulled)));
    same=logic_eq_transitive(logic_eq_symmetry(pullback_membership(t,mask,x,xm)),same);
    same=logic_eq_transitive(same,pullback_membership(t,mask,mx,mxm));
    result=logic_eq_transitive(logic_eq_argument(sets.In,ux,mask,false),same);
    Theorem value=transported_value(t,u,x,xm,ux);
    result=logic_eq_transitive(result,logic_eq_symmetry(logic_eq_argument(sets.In,value,mask,false)));
  }
  result=fol_all_intro(all,logic_curry(result));
  result=fol_rewrite_reverse(result,target);
  theory_require(get_thm(result)->y==to,"matching selection transport endpoint");
  return logic_curry(result);
}
Theorem four_color_matching_selection_transport(DefinitionState *s,Symbol target) {
  Symbol on=require_noncrossing_matching_on(s),at=require_graph_apply(s);
  FolFold folds[10];size_t nf=prepare(s,folds);fol_fold_begin(folds+nf++,on);
  FolFold application;fol_unfold_begin(&application,at);
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x,f=unary(boolean.P0,X),m=unary(boolean.P1,X);
  Theorem given=logic_assume(g),inj=logic_and_left(given);
  inj=aligned(fol_rewrite(inj,opened(require_injective_function(s),f,f)),fun_injective(f));
  Matching p=matching_parts_for(s,logic_and_right(given),on,fun_domain(f));
  Transport t={p,f,fun_conjugate(f,m),g,inj,logic_and_left(inj),0};
  Theorem forward=selection_transport_direction(&t,Y,false),backward=selection_transport_direction(&t,Y,true);
  Theorem result=aligned(logic_equivalence(forward,backward),st.y);
  fol_fold_end(&application);fol_operators_end(folds,nf);return result;
}

/* The same order isomorphism works backwards. Keep the inverse-domain/range
 * and pointwise inverse laws shared; no second matching argument is needed. */
Theorem four_color_matching_inverse_transport(DefinitionState *s,Symbol target) {
  Theorem transport=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-transport"));
  Symbol on=require_noncrossing_matching_on(s),at=require_graph_apply(s);
  FolFold folds[10];size_t nf=prepare(s,folds);fol_fold_begin(folds+nf++,on);
  FolFold application;fol_unfold_begin(&application,at);
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x,f=X,m=Y,inv=fun_inverse(f);
  Theorem given=logic_assume(g),inj=logic_and_left(given),rest=logic_and_right(given);
  inj=aligned(fol_rewrite(inj,opened(require_injective_function(s),f,f)),fun_injective(f));
  Theorem fn=logic_and_left(inj),order=logic_and_right(rest),source=logic_and_left(rest);
  Theorem projections=logic_from_truth(g,fun_inverse_projections(f));
  Theorem domain=logic_and_left(projections),range=logic_and_right(projections);
  domain=aligned(domain,eq_value(fun_domain(inv),fun_image(f)));
  range=aligned(range,eq_value(fun_image(inv),fun_domain(f)));
  Theorem ii=apply(logic_from_truth(g,proof_equation(fun_inverse_injective(f))),inj);
  Theorem law=formula(transport,inv,m);ThmBody parts=view(view(get_thm(law)->f,boolean.Impl).x,boolean.And);
  Symbol order_inv=view(parts.y,boolean.And).y,p=fol_witness(order_inv,false),a=unary(boolean.P0,p),b=unary(boolean.P1,p);
  Symbol members=both(set_in(a,fun_domain(inv)),set_in(b,fun_domain(inv))),h=both(g,members);
  Theorem originals[2]={logic_and_left(logic_and_right(logic_assume(h))),logic_and_right(logic_and_right(logic_assume(h)))};
  Symbol points[]={a,b},x[2];Theorem origins[2],domains[2],values[2];
  for(unsigned j=0;j<2;++j) {
    Theorem image=logic_eq_rewrite(originals[j],logic_eq_argument(sets.In,logic_weaken(h,domain),points[j],true));
    Theorem origin=fun_range_witness(f,points[j],logic_weaken(h,fn),image,&x[j]);
    origin=aligned(origin,both(set_in(x[j],fun_domain(f)),eq_value(points[j],fun_apply(f,x[j]))));
    domains[j]=logic_and_left(origin);origins[j]=logic_and_right(origin);
    Theorem value=apply(logic_from_truth(h,proof_equation(fun_inverse_value(f,x[j]))),
      bool_implications_conjoin(logic_weaken(h,inj),domains[j]));
    value=aligned(value,eq_value(fun_apply(inv,fun_apply(f,x[j])),x[j]));
    values[j]=logic_eq_transitive(raw_apply_congruence(origins[j],inv,points[j],fun_apply(f,x[j])),value);
  }
  Transport t={.f=f,.order=order};
  Theorem comparison=transported_order(&t,x[0],x[1],domains[0],domains[1]);
  comparison=logic_eq_transitive(logic_eq_congruence(sets.In,origins[0],origins[1]),logic_eq_symmetry(comparison));
  comparison=logic_eq_transitive(comparison,logic_eq_symmetry(logic_eq_congruence(sets.In,values[0],values[1])));
  Theorem ordered=fol_all_intro(order_inv,logic_curry(comparison));
  Theorem changed=fol_object_congruence(logic_eq_symmetry(domain),term(on,context.Bvar0,ctx_lift(m)));
  changed=aligned(changed,eq_value(term(on,fun_image(f),m),term(on,fun_domain(inv),m)));
  source=aligned(source,term(on,fun_image(f),m));
  source=logic_eq_rewrite(source,changed);
  Theorem result=apply(logic_from_truth(g,law),bool_implications_conjoin(ii,bool_implications_conjoin(source,ordered)));
  Symbol conj=term(require_graph_conjugate(s),inv,m);
  result=aligned(result,term(on,fun_image(inv),conj));
  changed=fol_object_congruence(range,term(on,context.Bvar0,ctx_lift(conj)));
  changed=aligned(changed,eq_value(term(on,fun_image(inv),conj),term(on,fun_domain(f),conj)));
  result=logic_eq_rewrite(result,changed);
  result=aligned(result,st.y);
  fol_fold_end(&application);fol_operators_end(folds,nf);return result;
}

/* Relabel any translated natural interval back to its initial segment. The
 * endpoint identities for a particular first chord belong to decomposition;
 * this consumer is uniform in both count and offset, including count zero. */
Theorem four_color_matching_shift_transport(DefinitionState *s,Symbol target) {
  Theorem transport=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-inverse-transport"));
  Theorem carrier=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-carrier"));
  Theorem properties=require_arithmetic_theorem(s,arithmetic_challenge("natural-shift-properties"));
  Symbol on=require_noncrossing_matching_on(s),shift=require_natural_shift(s),add=require_integer_add(s);
  FolFold folds[12];size_t nf=prepare(s,folds);
  fol_fold_begin(folds+nf++,on);fol_unfold_begin(folds+nf++,shift);fol_fold_begin(folds+nf++,add);
  Symbol count=unary(boolean.P0,X),offset=unary(boolean.P1,X),n=unary(require_to_nat(s),count),k=unary(require_to_nat(s),offset),f=term(shift,count,offset),m=Y;
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x;
  Theorem parts=logic_from_truth(g,formula(properties,count,offset));
  Theorem inj=logic_and_left(parts),rest=logic_and_right(parts),domain=logic_and_left(rest);
  Theorem range=logic_and_left(logic_and_right(rest)),order=logic_and_right(logic_and_right(rest));
  domain=aligned(domain,eq_value(fun_domain(f),n));
  Symbol interval=set_difference(term(add,k,n),k);
  range=aligned(range,eq_value(fun_image(f),interval));
  Theorem source=aligned(logic_assume(g),term(on,interval,m));
  Theorem changed=fol_object_congruence(logic_eq_symmetry(range),term(on,context.Bvar0,ctx_lift(m)));
  changed=aligned(changed,eq_value(term(on,interval,m),term(on,fun_image(f),m)));
  source=logic_eq_rewrite(source,changed);
  Theorem law=formula(transport,f,m);ThmBody antecedent=view(view(get_thm(law)->f,boolean.Impl).x,boolean.And);
  Symbol all=view(antecedent.y,boolean.And).y,p=fol_witness(all,false),a=unary(boolean.P0,p),b=unary(boolean.P1,p);
  Symbol h=both(g,both(set_in(a,fun_domain(f)),set_in(b,fun_domain(f))));
  Theorem members=logic_and_right(logic_assume(h)),converted[2];
  Symbol points[]={a,b};Theorem original[]={logic_and_left(members),logic_and_right(members)};
  for(unsigned j=0;j<2;++j)converted[j]=logic_eq_rewrite(original[j],logic_eq_argument(sets.In,logic_weaken(h,domain),points[j],true));
  Theorem at=apply(fol_all_eliminate(logic_weaken(h,order),p),bool_implications_conjoin(converted[0],converted[1]));
  Theorem ordered=fol_all_intro(all,logic_curry(at));
  Theorem result=apply(logic_from_truth(g,law),bool_implications_conjoin(inj,bool_implications_conjoin(source,ordered)));
  Symbol q=term(require_graph_conjugate(s),unary(require_inverse(s),f),m);
  result=aligned(result,term(on,fun_domain(f),q));
  changed=fol_object_congruence(domain,term(on,context.Bvar0,ctx_lift(q)));
  changed=aligned(changed,eq_value(term(on,fun_domain(f),q),term(on,n,q)));
  result=logic_eq_rewrite(result,changed);
  Theorem view_law=logic_from_truth(g,formula(carrier,count,q));
  result=logic_eq_rewrite(result,logic_eq_symmetry(view_law));
  result=aligned(result,st.y);fol_operators_end(folds,nf);return result;
}

Theorem four_color_matching_shift_forward(DefinitionState *s,Symbol target) {
  Theorem transport=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-transport"));
  Theorem carrier=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-carrier"));
  Theorem properties=require_arithmetic_theorem(s,arithmetic_challenge("natural-shift-properties"));
  Symbol on=require_noncrossing_matching_on(s),shift=require_natural_shift(s),add=require_integer_add(s);
  FolFold folds[12];size_t nf=prepare(s,folds);
  fol_fold_begin(folds+nf++,on);fol_unfold_begin(folds+nf++,shift);fol_fold_begin(folds+nf++,add);
  Symbol count=unary(boolean.P0,X),offset=unary(boolean.P1,X),n=unary(require_to_nat(s),count),k=unary(require_to_nat(s),offset),f=term(shift,count,offset),m=Y;
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x;
  Theorem parts=logic_from_truth(g,formula(properties,count,offset));
  Theorem inj=logic_and_left(parts),rest=logic_and_right(parts),domain=logic_and_left(rest);
  Theorem range=logic_and_left(logic_and_right(rest)),order=logic_and_right(logic_and_right(rest));
  domain=aligned(domain,eq_value(fun_domain(f),n));
  Symbol interval=set_difference(term(add,k,n),k);
  range=aligned(range,eq_value(fun_image(f),interval));
  Theorem source=logic_eq_rewrite(aligned(logic_assume(g),term(require_noncrossing_matching(s),count,m)),logic_from_truth(g,formula(carrier,count,m)));
  Theorem changed=fol_object_congruence(logic_eq_symmetry(domain),term(on,context.Bvar0,ctx_lift(m)));
  changed=aligned(changed,eq_value(term(on,n,m),term(on,fun_domain(f),m)));
  source=logic_eq_rewrite(aligned(source,term(on,n,m)),changed);
  Theorem law=formula(transport,f,m);ThmBody antecedent=view(view(get_thm(law)->f,boolean.Impl).x,boolean.And);
  Symbol all=view(antecedent.y,boolean.And).y,p=fol_witness(all,false),a=unary(boolean.P0,p),b=unary(boolean.P1,p);
  Symbol h=both(g,both(set_in(a,fun_domain(f)),set_in(b,fun_domain(f))));
  Theorem members=logic_and_right(logic_assume(h)),converted[2];
  Symbol points[]={a,b};Theorem original[]={logic_and_left(members),logic_and_right(members)};
  for(unsigned j=0;j<2;++j)converted[j]=logic_eq_rewrite(original[j],logic_eq_argument(sets.In,logic_weaken(h,domain),points[j],true));
  Theorem at=apply(fol_all_eliminate(logic_weaken(h,order),p),bool_implications_conjoin(converted[0],converted[1]));
  Theorem ordered=fol_all_intro(all,logic_curry(at));
  Theorem result=apply(logic_from_truth(g,law),bool_implications_conjoin(inj,bool_implications_conjoin(source,ordered)));
  Symbol q=term(require_graph_conjugate(s),f,m);
  result=aligned(result,term(on,fun_image(f),q));
  changed=fol_object_congruence(range,term(on,context.Bvar0,ctx_lift(q)));
  changed=aligned(changed,eq_value(term(on,fun_image(f),q),term(on,interval,q)));
  result=logic_eq_rewrite(result,changed);
  result=aligned(result,st.y);fol_operators_end(folds,nf);return result;
}

/* Get the additive size of [offset,end). Keep the bounded choice witness,
 * including its naturalness, instead of evaluating a subtraction expression. */
static Theorem interval_size(DefinitionState *s,Theorem endNat,Theorem offsetNat,
    Theorem notBefore,Symbol *size,Theorem *sizeNat) {
  Symbol g=get_thm(endNat)->x,nat=require_natural(s),succ=require_successor(s);
  Symbol end=view(get_thm(endNat)->y,nat).x,offset=view(get_thm(offsetNat)->y,nat).x;
  Theorem ex=apply(logic_from_truth(g,arithmetic_fact(s,"natural-add-remainder",end,offset)),
    bool_implications_conjoin(bool_implications_conjoin(endNat,offsetNat),notBefore));
  Theorem parts=fol_exists_eliminate(ex),bound=logic_and_left(parts);
  *size=view(get_thm(bound)->y,sets.In).x;
  Theorem next=apply(logic_from_truth(g,set_fact(s,"nat-successor",end,end)),endNat);
  next=aligned(next,unary(nat,unary(succ,end)));
  *sizeNat=apply(logic_from_truth(g,set_fact(s,"nat-member",unary(succ,end),*size)),
    bool_implications_conjoin(next,bound));
  *sizeNat=aligned(*sizeNat,unary(nat,*size));
  return aligned(logic_and_right(parts),eq_value(end,term(require_integer_add(s),offset,*size)));
}

/* Apply the same interval recipe to either side. All normalization evidence
 * is shared once per endpoint; no traversal of the restricted graph occurs. */
static Theorem normalized_interval(DefinitionState *s,Theorem countNat,Theorem offsetNat) {
  Symbol g=get_thm(countNat)->x,norm=require_to_nat(s),add=require_integer_add(s),nat=require_natural(s);
  Symbol count=view(get_thm(countNat)->y,nat).x,offset=view(get_thm(offsetNat)->y,nat).x;
  Theorem n=apply(logic_from_truth(g,arithmetic_fact(s,"to-nat-identity",count,count)),countNat);
  Theorem k=apply(logic_from_truth(g,arithmetic_fact(s,"to-nat-identity",offset,offset)),offsetNat);
  n=aligned(n,eq_value(unary(norm,count),count));k=aligned(k,eq_value(unary(norm,offset),offset));
  Theorem endpoints=fol_object_congruence(k,term(add,context.Bvar0,ctx_lift(unary(norm,count))));
  endpoints=aligned(endpoints,eq_value(term(add,unary(norm,offset),unary(norm,count)),term(add,offset,unary(norm,count))));
  Theorem end=fol_object_congruence(n,term(add,ctx_lift(offset),context.Bvar0));
  end=aligned(end,eq_value(term(add,offset,unary(norm,count)),term(add,offset,count)));
  endpoints=logic_eq_transitive(endpoints,end);
  Theorem interval=fol_object_congruence(endpoints,set_difference(context.Bvar0,ctx_lift(unary(norm,offset))));
  Theorem base=fol_object_congruence(k,set_difference(ctx_lift(term(add,offset,count)),context.Bvar0));
  Symbol raw=set_difference(term(add,unary(norm,offset),unary(norm,count)),unary(norm,offset));
  Symbol middle=set_difference(term(add,offset,count),unary(norm,offset)),last=set_difference(term(add,offset,count),offset);
  interval=aligned(interval,eq_value(raw,middle));base=aligned(base,eq_value(middle,last));
  return logic_eq_transitive(interval,base);
}
static Theorem relabel_interval(DefinitionState *s,Theorem law,Theorem source,
    Theorem countNat,Theorem offsetNat,Theorem carrierEq,Symbol count,Symbol offset,Symbol graph) {
  Symbol g=get_thm(source)->x,norm=require_to_nat(s),add=require_integer_add(s),on=require_noncrossing_matching_on(s);
  Theorem interval=normalized_interval(s,countNat,offsetNat);
  Symbol last=set_difference(term(add,offset,count),offset);
  carrierEq=aligned(carrierEq,eq_value(view(get_thm(carrierEq)->y,equality_axioms.Eq).x,last));
  interval=logic_eq_transitive(interval,logic_eq_symmetry(carrierEq));
  Theorem change=fol_object_congruence(logic_eq_symmetry(interval),term(on,context.Bvar0,ctx_lift(graph)));
  Symbol old=view(get_thm(carrierEq)->y,equality_axioms.Eq).x;
  change=aligned(change,eq_value(term(on,old,graph),term(on,set_difference(term(add,unary(norm,offset),unary(norm,count)),unary(norm,offset)),graph)));
  source=logic_eq_rewrite(aligned(source,term(on,old,graph)),change);
  return apply(logic_from_truth(g,formula(law,term(boolean.Pair,count,offset),graph)),source);
}

Theorem four_color_matching_first_decomposition(DefinitionState *s,Symbol target) {
  Theorem split=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-first-split"));
  Theorem transport=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-shift-transport"));
  const char *sn[]={"ordinal-positive-tail","nat-zero","nat-successor","nat-member","transitive-successor-subset","membership-irreflexive"};
  for(size_t i=0;i<sizeof sn/sizeof*sn;++i)(void)set_fact(s,sn[i],X,Y);
  const char *an[]={"natural-add-remainder","to-nat-closed","to-nat-identity"};
  for(size_t i=0;i<sizeof an/sizeof*an;++i)(void)arithmetic_fact(s,an[i],X,Y);
  Theorem succZero=arithmetic_successor_zero(s);
  FolFold folds[16];size_t nf=prepare(s,folds);
  Symbol nat=require_natural(s),succ=require_successor(s),on=require_noncrossing_matching_on(s),add=require_integer_add(s);
  fol_fold_begin(folds+nf++,succ);fol_fold_begin(folds+nf++,on);fol_fold_begin(folds+nf++,add);
  fol_fold_begin(folds+nf++,require_graph_conjugate(s));
  fol_fold_begin(folds+nf++,require_natural_shift(s));
  fol_fold_begin(folds+nf++,require_inverse(s));
  fol_fold_begin(folds+nf++,require_graph_restrict(s));
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x;
  Matching p=matching_parts(s,logic_and_left(logic_assume(g)));
  Symbol count=view(get_thm(p.matching)->y,require_noncrossing_matching(s)).x,j=mate(&p,boolean.False),sj=unary(succ,j);
  Theorem parts=apply(logic_from_truth(g,formula(split,X,Y)),logic_assume(g));
  Theorem jm=aligned(logic_and_left(logic_and_left(parts)),set_in(j,p.n));
  Theorem numberN=aligned(logic_from_truth(g,arithmetic_fact(s,"to-nat-closed",count,count)),unary(nat,p.n));
  Theorem numberJ=apply(logic_from_truth(g,set_fact(s,"nat-member",p.n,j)),bool_implications_conjoin(numberN,jm));
  numberJ=aligned(numberJ,unary(nat,j));
  Theorem numberSJ=aligned(apply(logic_from_truth(g,set_fact(s,"nat-successor",j,j)),numberJ),unary(nat,sj));
  Theorem one=apply(logic_from_truth(g,set_fact(s,"nat-successor",boolean.False,boolean.False)),logic_from_truth(g,set_fact(s,"nat-zero",X,Y)));
  one=aligned(one,unary(nat,unary(succ,boolean.False)));
  one=logic_rewrite(one,proof_diagonal_congruence(nat,succZero));
  Theorem nonzero=logic_and_left(apply(fol_all_eliminate(p.involution,boolean.False),logic_and_right(logic_assume(g))));
  nonzero=aligned(nonzero,unary(boolean.Not,eq_value(j,boolean.False)));
  Theorem inOne=proof_trans(proof_congruence(sets.In,proof_refl(j),set_truth()),set_singleton_membership(j,boolean.False));
  Theorem notBefore=logic_rewrite_reverse(nonzero,proof_diagonal_congruence(boolean.Not,inOne));
  Symbol a,b;Theorem na,nb;
  Theorem sizeA=interval_size(s,numberJ,one,notBefore,&a,&na);
  Theorem ordN=logic_and_left(fol_rewrite(numberN,opened(nat,p.n,p.n)));
  Theorem transN=logic_and_left(fol_rewrite(ordN,opened(require_ordinal(s),p.n,p.n)));
  Theorem subset=apply(logic_from_truth(g,set_fact(s,"transitive-successor-subset",j,p.n)),transN);
  subset=aligned(subset,eq_value(set_subset(sj,p.n),set_in(j,p.n)));
  subset=logic_eq_rewrite(jm,logic_eq_symmetry(subset));
  Symbol h=both(g,set_in(p.n,sj));
  Theorem self=apply(logic_from_truth(h,proof_equation(set_subset_eliminate(p.n,sj,p.n))),logic_weaken(h,subset));
  self=apply(self,logic_and_right(logic_assume(h)));
  Theorem impossible=logic_contradiction(self,logic_from_truth(h,set_fact(s,"membership-irreflexive",p.n,p.n)),boolean.False);
  Symbol forbidden=set_in(p.n,sj);
  notBefore=logic_rewrite(logic_curry(impossible),boolean_equation(term(boolean.Impl,forbidden,boolean.False),unary(boolean.Not,forbidden),1,&forbidden));
  Theorem sizeB=interval_size(s,numberN,numberSJ,notBefore,&b,&nb);
  Symbol inside=set_select(j,set_in(boolean.False,context.Bvar0)),outside=set_difference(p.n,sj);
  Symbol ri=term(require_graph_restrict(s),p.m,inside),ro=term(require_graph_restrict(s),p.m,outside);
  Theorem ordinalJ=logic_and_left(fol_rewrite(numberJ,opened(nat,j,j)));
  Theorem ci=apply(logic_from_truth(g,set_fact(s,"ordinal-positive-tail",j,j)),ordinalJ);
  ci=aligned(ci,eq_value(inside,set_difference(j,boolean.True)));
  Theorem shifted=fol_object_congruence(sizeA,set_difference(context.Bvar0,boolean.True));
  shifted=aligned(shifted,eq_value(set_difference(j,boolean.True),set_difference(term(add,boolean.True,a),boolean.True)));
  ci=logic_eq_transitive(ci,shifted);
  Theorem co=fol_object_congruence(sizeB,set_difference(context.Bvar0,ctx_lift(sj)));
  co=aligned(co,eq_value(outside,set_difference(term(add,sj,b),sj)));
  Theorem inner=relabel_interval(s,transport,logic_and_left(logic_and_right(parts)),na,one,ci,a,boolean.True,ri);
  Theorem outer=relabel_interval(s,transport,logic_and_right(logic_and_right(parts)),nb,numberSJ,co,b,sj,ro);
  Theorem result=bool_implications_conjoin(bool_implications_conjoin(na,nb),
    bool_implications_conjoin(bool_implications_conjoin(sizeA,sizeB),bool_implications_conjoin(inner,outer)));
  result=fol_exists_intro(st.y,term(boolean.Pair,a,b),result);
  fol_operators_end(folds,nf);return result;
}

static Theorem binary_object_eq(Symbol op,Theorem left,Theorem right) {
  ThmBody a=view(get_thm(left)->y,equality_axioms.Eq),b=view(get_thm(right)->y,equality_axioms.Eq);
  Theorem first=fol_object_congruence(left,term(op,context.Bvar0,ctx_lift(b.x)));
  first=aligned(first,eq_value(term(op,a.x,b.x),term(op,a.y,b.x)));
  Theorem second=fol_object_congruence(right,term(op,ctx_lift(a.y),context.Bvar0));
  second=aligned(second,eq_value(term(op,a.y,b.x),term(op,a.y,b.y)));
  return logic_eq_transitive(first,second);
}
typedef struct {
  Matching p[2];Symbol q,carrier;Theorem function,domain,range;
} MatchingUnion;
static Theorem union_member(const MatchingUnion *u,unsigned side,Theorem member,Symbol x) {
  member=logic_or_intro(member,set_in(x,u->p[1-side].n),side!=0);
  return logic_rewrite_reverse(member,set_union2_membership(x,u->p[0].n,u->p[1].n));
}
static Theorem union_value(const MatchingUnion *u,unsigned side,Theorem member,Symbol x) {
  const Matching *p=u->p+side;Symbol h=get_thm(member)->x,mx=fun_apply(p->m,x),edge=term(boolean.Pair,x,mx);
  Theorem dom=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,p->domain)),x,true));
  Theorem at=apply(logic_from_truth(h,proof_equation(fun_apply_edge(p->m,x))),bool_implications_conjoin(logic_weaken(h,p->function),dom));
  at=logic_or_intro(at,set_in(edge,u->p[1-side].m),side!=0);
  at=logic_rewrite_reverse(at,set_union2_membership(edge,u->p[0].m,u->p[1].m));
  return apply(logic_from_truth(h,proof_equation(fun_apply_value(u->q,x,mx))),bool_implications_conjoin(logic_weaken(h,u->function),at));
}
/* One branch supplies every pointwise obligation of the union involution. */
static Theorem union_point(const MatchingUnion *u,unsigned side,Theorem member,Symbol x) {
  const Matching *p=u->p+side;Symbol h=get_thm(member)->x,mx=fun_apply(p->m,x),qx=fun_apply(u->q,x);
  Theorem value=union_value(u,side,member,x);
  Theorem next=aligned(mate_member(p,member),set_in(mx,p->n));
  Theorem closed=union_member(u,side,next,mx);
  closed=logic_eq_rewrite(closed,logic_eq_argument(sets.In,logic_eq_symmetry(value),u->carrier,false));
  closed=logic_eq_rewrite(closed,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,u->domain)),qx,true));
  Theorem inv=apply(fol_all_eliminate(logic_weaken(h,p->involution),x),member);
  inv=aligned(inv,both(unary(boolean.Not,eq_value(mx,x)),eq_value(fun_apply(p->m,mx),x)));
  Theorem twice=logic_eq_transitive(raw_apply_congruence(value,u->q,qx,mx),union_value(u,side,next,mx));
  twice=logic_eq_transitive(twice,logic_and_right(inv));
  Theorem changed=logic_eq_argument(equality_axioms.Eq,value,x,false);
  changed=logic_eq_argument(boolean.Not,changed,boolean.False,false);
  Theorem free=logic_eq_rewrite(logic_and_left(inv),logic_eq_symmetry(changed));
  return bool_implications_conjoin(closed,bool_implications_conjoin(twice,free));
}

Theorem four_color_matching_disjoint_union(DefinitionState *s,Symbol target) {
  FolFold folds[10];size_t nf=prepare(s,folds);Symbol on=require_noncrossing_matching_on(s);
  fol_fold_begin(folds+nf++,on);
  fol_fold_begin(folds+nf++,sets.Disjoint);
  FolFold application;fol_unfold_begin(&application,require_graph_apply(s));
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x;
  Theorem given=logic_assume(g),matches=logic_and_left(given),rest=logic_and_right(given);
  Theorem left=logic_and_left(matches),right=logic_and_right(matches);
  MatchingUnion u={.p={matching_parts_for(s,left,on,view(get_thm(left)->y,on).x),
    matching_parts_for(s,right,on,view(get_thm(right)->y,on).x)}};
  u.q=set_union2(u.p[0].m,u.p[1].m);u.carrier=set_union2(u.p[0].n,u.p[1].n);
  Theorem change=binary_object_eq(sets.Disjoint,u.p[0].domain,u.p[1].domain);
  Theorem disjoint=aligned(logic_and_left(rest),view(get_thm(change)->y,equality_axioms.Eq).y);
  disjoint=logic_eq_rewrite(disjoint,logic_eq_symmetry(change));
  u.function=apply(logic_from_truth(g,proof_equation(fun_disjoint_union_function(u.p[0].m,u.p[1].m))),
    bool_implications_conjoin(bool_implications_conjoin(u.p[0].function,u.p[1].function),disjoint));
  Theorem dom=logic_from_truth(g,proof_equation(eq_introduce(fun_union_projection(u.p[0].m,u.p[1].m,false))));
  u.domain=logic_eq_transitive(dom,binary_object_eq(sets.Union2,u.p[0].domain,u.p[1].domain));
  Theorem range=logic_from_truth(g,proof_equation(eq_introduce(fun_union_projection(u.p[0].m,u.p[1].m,true))));
  u.range=logic_eq_transitive(range,binary_object_eq(sets.Union2,u.p[0].range,u.p[1].range));
  Symbol condition=fun_involution_condition(u.q),x=fol_witness(condition,false),h=both(g,set_in(x,fun_domain(u.q)));
  Theorem inside=logic_eq_rewrite(logic_and_right(logic_assume(h)),logic_eq_argument(sets.In,logic_weaken(h,u.domain),x,true));
  Theorem cases=logic_rewrite(inside,set_union2_membership(x,u.p[0].n,u.p[1].n)),branches[2];
  for(unsigned i=0;i<2;++i){Symbol k=both(h,set_in(x,u.p[i].n));branches[i]=union_point(&u,i,logic_and_right(logic_assume(k)),x);}
  Theorem points=fol_all_intro(condition,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  Theorem inj=apply(logic_from_truth(g,proof_equation(fun_involution_injective(u.q))),bool_implications_conjoin(u.function,points));
  Theorem perm=bool_implications_conjoin(inj,bool_implications_conjoin(u.domain,u.range));
  Symbol permOp=require_permutation_on(s);perm=aligned(perm,get_thm(opened(permOp,u.carrier,u.q))->f);
  perm=fol_rewrite_reverse(perm,opened(permOp,u.carrier,u.q));
  Theorem def=opened(on,u.carrier,u.q);ThmBody extra=view(view(get_thm(def)->f,boolean.And).y,boolean.And);
  x=fol_witness(extra.x,false);h=both(g,set_in(x,u.carrier));
  inside=logic_eq_rewrite(logic_and_right(logic_assume(h)),logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,u.domain)),x,true));
  Theorem inv=logic_and_right(apply(fol_all_eliminate(logic_weaken(h,points),x),inside));
  inv=fol_all_intro(extra.x,logic_curry(bool_implications_conjoin(logic_and_right(inv),logic_and_left(inv))));
  Symbol w=fol_witness(extra.y,false),y=unary(boolean.P1,w);x=unary(boolean.P0,w);
  h=both(g,both(set_in(x,u.carrier),set_in(y,u.carrier)));
  for(unsigned i=0;i<2;++i){
    Symbol k=both(h,set_in(x,u.p[i].n));Theorem inner[2];
    for(unsigned j=0;j<2;++j){
      Symbol l=both(k,set_in(y,u.p[j].n));Theorem xm=logic_extract(l,set_in(x,u.p[i].n)),ym=logic_and_right(logic_assume(l)),nc;
      if(i==j)nc=noncross(u.p+i,xm,ym,x,y);
      else{
        Symbol pair=i?term(boolean.Pair,y,x):term(boolean.Pair,x,y);
        Theorem pairMembers=i?bool_implications_conjoin(ym,xm):bool_implications_conjoin(xm,ym);
        nc=apply(fol_all_eliminate(logic_weaken(l,logic_and_right(rest)),pair),pairMembers);
        nc=i?logic_and_right(nc):logic_and_left(nc);
      }
      Symbol a=fun_apply(u.p[i].m,x),b=fun_apply(u.p[j].m,y),qx=fun_apply(u.q,x),qy=fun_apply(u.q,y);
      Theorem vx=union_value(&u,i,xm,x),vy=union_value(&u,j,ym,y);
      Theorem middle=logic_eq_argument(sets.In,vx,y,true),last=logic_eq_congruence(sets.In,vx,vy);
      Theorem tail=logic_eq_congruence(boolean.And,middle,last);
      Theorem all=logic_eq_argument(boolean.And,tail,set_in(x,y),true);
      all=logic_eq_argument(boolean.Not,all,boolean.False,false);
      all=aligned(all,eq_value(unary(boolean.Not,both(set_in(x,y),both(set_in(y,qx),set_in(qx,qy)))),unary(boolean.Not,both(set_in(x,y),both(set_in(y,a),set_in(a,b))))));
      nc=aligned(nc,view(get_thm(all)->y,equality_axioms.Eq).y);
      inner[j]=logic_eq_rewrite(nc,logic_eq_symmetry(all));
    }
    cases=logic_rewrite(logic_extract(k,set_in(y,u.carrier)),set_union2_membership(y,u.p[0].n,u.p[1].n));
    branches[i]=logic_or_cases(cases,inner[0],inner[1]);
  }
  cases=logic_rewrite(logic_extract(h,set_in(x,u.carrier)),set_union2_membership(x,u.p[0].n,u.p[1].n));
  Theorem nc=fol_all_intro(extra.y,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(perm,bool_implications_conjoin(inv,nc)),def);
  result=aligned(result,st.y);fol_fold_end(&application);fol_operators_end(folds,nf);return result;
}

static Theorem opposite_order(DefinitionState *s,Theorem before,Symbol a,Symbol b) {
  Symbol g=get_thm(before)->x,atoms[]={set_in(a,b),set_in(b,a)};
  Theorem asymmetric=logic_from_truth(g,set_fact(s,"membership-asymmetric",a,b));
  Theorem law=boolean_tautology(term(boolean.Impl,both(unary(boolean.Not,both(atoms[0],atoms[1])),atoms[0]),unary(boolean.Not,atoms[1])),2,atoms);
  return apply(logic_from_truth(g,law),bool_implications_conjoin(asymmetric,before));
}
static Theorem deny_crossing(Theorem absent,Symbol a,Symbol b,Symbol c,unsigned position) {
  Symbol atoms[]={a,b,c},target=unary(boolean.Not,both(a,both(b,c))),g=get_thm(absent)->x;
  Theorem law=boolean_tautology(term(boolean.Impl,unary(boolean.Not,atoms[position]),target),3,atoms);
  return apply(logic_from_truth(g,law),absent);
}
Theorem four_color_matching_separated_union(DefinitionState *s,Symbol target) {
  Theorem join=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-disjoint-union"));
  (void)set_fact(s,"membership-irreflexive",X,Y);(void)set_fact(s,"membership-asymmetric",X,Y);
  FolFold folds[10];size_t nf=prepare(s,folds);Symbol on=require_noncrossing_matching_on(s);
  fol_fold_begin(folds+nf++,on);fol_fold_begin(folds+nf++,sets.Disjoint);
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x;
  Theorem given=logic_assume(g),matches=logic_and_left(given),order=logic_and_right(given);
  Theorem first=logic_and_left(matches),second=logic_and_right(matches);
  Matching a=matching_parts_for(s,first,on,view(get_thm(first)->y,on).x),b=matching_parts_for(s,second,on,view(get_thm(second)->y,on).x);
  Theorem def=set_disjoint_definition(a.n,b.n);Symbol all=get_thm(def)->f,w=fol_witness(all,false);
  Symbol h=both(g,set_in(w,a.n)),k=both(h,set_in(w,b.n));
  Theorem self=apply(fol_all_eliminate(logic_weaken(k,order),term(boolean.Pair,w,w)),
    bool_implications_conjoin(logic_extract(k,set_in(w,a.n)),logic_and_right(logic_assume(k))));
  Theorem impossible=logic_contradiction(self,logic_from_truth(k,set_fact(s,"membership-irreflexive",w,w)),boolean.False);
  Symbol atom=set_in(w,b.n);
  Theorem notMember=logic_rewrite(logic_curry(impossible),boolean_equation(term(boolean.Impl,atom,boolean.False),unary(boolean.Not,atom),1,&atom));
  Theorem disjoint=fol_rewrite_reverse(fol_all_intro(all,logic_curry(notMember)),def);
  Theorem law=formula(join,X,Y);ThmBody prem=view(view(get_thm(law)->f,boolean.Impl).x,boolean.And);
  Symbol cross=view(prem.y,boolean.And).y;w=fol_witness(cross,false);
  Symbol x=unary(boolean.P0,w),y=unary(boolean.P1,w),fx=mate(&a,x),gy=mate(&b,y);
  h=both(g,both(set_in(x,a.n),set_in(y,b.n)));
  Theorem xm=logic_and_left(logic_and_right(logic_assume(h))),ym=logic_and_right(logic_and_right(logic_assume(h)));
  Theorem fm=mate_member(&a,xm);
  Theorem xy=apply(fol_all_eliminate(logic_weaken(h,order),term(boolean.Pair,x,y)),bool_implications_conjoin(xm,ym));
  Theorem fy=apply(fol_all_eliminate(logic_weaken(h,order),term(boolean.Pair,fx,y)),bool_implications_conjoin(fm,ym));
  Theorem left=deny_crossing(opposite_order(s,fy,fx,y),set_in(x,y),set_in(y,fx),set_in(fx,gy),1);
  Theorem right=deny_crossing(opposite_order(s,xy,x,y),set_in(y,x),set_in(x,gy),set_in(gy,fx),0);
  Theorem separated=fol_all_intro(cross,logic_curry(bool_implications_conjoin(left,right)));
  Theorem result=apply(logic_from_truth(g,law),bool_implications_conjoin(matches,bool_implications_conjoin(disjoint,separated)));
  result=aligned(result,st.y);fol_operators_end(folds,nf);return result;
}

static Symbol chord_graph(Symbol a,Symbol b) {
  return fun_insert(set_singleton(term(boolean.Pair,a,b)),b,a);
}
Theorem four_color_matching_single_chord(DefinitionState *s,Symbol target) {
  (void)set_fact(s,"membership-irreflexive",X,Y);
  FolFold folds[9];size_t nf=prepare(s,folds);Symbol on=require_noncrossing_matching_on(s);
  fol_fold_begin(folds+nf++,on);FolFold application;fol_unfold_begin(&application,require_graph_apply(s));
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x,a=X,b=Y,carrier=set_upair(a,b);
  Symbol single=set_singleton(term(boolean.Pair,a,b)),q=chord_graph(a,b),pts[]={a,b};
  Theorem props=logic_from_truth(g,proof_equation(fun_singleton_properties(a,b))),inj=logic_and_left(props);
  Theorem dom=logic_and_left(logic_and_right(props)),range=logic_and_right(logic_and_right(props));
  Theorem denied[2];Symbol indices[]={b,a};Theorem projections[]={dom,range};
  for(unsigned i=0;i<2;++i){
    Theorem eq=logic_eq_argument(sets.In,projections[i],indices[i],true);
    Theorem singleMember=set_singleton_membership(indices[i],pts[i]);
    Theorem changed=logic_rewrite(eq,proof_congruence(equality_axioms.Eq,proof_refl(set_in(indices[i],i?fun_image(single):fun_domain(single))),singleMember));
    changed=logic_eq_argument(boolean.Not,changed,boolean.False,false);
    Theorem ne=logic_assume(g);
    if(!i)ne=logic_rewrite(ne,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(a,b)));
    denied[i]=logic_eq_rewrite(ne,logic_eq_symmetry(changed));
  }
  inj=apply(logic_from_truth(g,proof_equation(fun_insert_injective(single,b,a))),bool_implications_conjoin(inj,bool_implications_conjoin(denied[0],denied[1])));
  Theorem inserted=logic_from_truth(g,proof_equation(fun_insert_projections(single,b,a)));
  Theorem moved=fol_object_congruence(dom,set_union2(context.Bvar0,ctx_lift(set_singleton(b))));
  moved=aligned(moved,eq_value(set_union2(fun_domain(single),set_singleton(b)),set_union2(set_singleton(a),set_singleton(b))));
  dom=logic_eq_transitive(logic_and_left(inserted),moved);
  dom=logic_eq_transitive(dom,logic_from_truth(g,proof_equation(eq_introduce(set_union_singletons(a,b)))));
  moved=fol_object_congruence(range,set_union2(context.Bvar0,ctx_lift(set_singleton(a))));
  moved=aligned(moved,eq_value(set_union2(fun_image(single),set_singleton(a)),set_union2(set_singleton(b),set_singleton(a))));
  range=logic_eq_transitive(logic_and_right(inserted),moved);
  Theorem rangeEnd=proof_trans(set_union_singletons(b,a),set_upair_commutative(b,a));
  range=logic_eq_transitive(range,logic_from_truth(g,proof_equation(eq_introduce(rangeEnd))));
  Theorem function=logic_and_left(inj),values[2];
  for(unsigned i=0;i<2;++i){
    Symbol edge=term(boolean.Pair,pts[i],pts[1-i]);
    Theorem member=logic_from_truth(g,proof_equation(eq_reflexive(edge)));
    member=logic_rewrite_reverse(member,set_singleton_membership(edge,edge));
    member=logic_or_intro(member,set_in(edge,set_singleton(term(boolean.Pair,pts[1-i],pts[i]))),i!=0);
    member=logic_rewrite_reverse(member,set_union2_membership(edge,single,set_singleton(term(boolean.Pair,b,a))));
    values[i]=apply(logic_from_truth(g,proof_equation(fun_apply_value(q,pts[i],pts[1-i]))),bool_implications_conjoin(function,member));
  }
  Theorem perm=bool_implications_conjoin(inj,bool_implications_conjoin(dom,range));
  Symbol permOp=require_permutation_on(s);perm=aligned(perm,get_thm(opened(permOp,carrier,q))->f);
  perm=fol_rewrite_reverse(perm,opened(permOp,carrier,q));
  Theorem def=opened(on,carrier,q);ThmBody extra=view(view(get_thm(def)->f,boolean.And).y,boolean.And);
  Symbol x=fol_witness(extra.x,false),h=both(g,set_in(x,carrier));Theorem branches[2];
  for(unsigned i=0;i<2;++i){
    Symbol k=both(h,eq_value(x,pts[i]));Theorem e=logic_and_right(logic_assume(k));
    Theorem value=logic_eq_transitive(raw_apply_congruence(e,q,x,pts[i]),logic_weaken(k,values[i]));
    Theorem twice=logic_eq_transitive(raw_apply_congruence(value,q,fun_apply(q,x),pts[1-i]),logic_weaken(k,values[1-i]));
    twice=logic_eq_transitive(twice,logic_eq_symmetry(e));
    Theorem changed=logic_eq_congruence(equality_axioms.Eq,value,e);
    changed=logic_eq_argument(boolean.Not,changed,boolean.False,false);
    Theorem ne=logic_extract(k,g);
    if(!i)ne=logic_rewrite(ne,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(a,b)));
    branches[i]=bool_implications_conjoin(logic_eq_rewrite(ne,logic_eq_symmetry(changed)),twice);
  }
  Theorem cases=logic_rewrite(logic_and_right(logic_assume(h)),set_upair_membership(x,a,b));
  Theorem inv=fol_all_intro(extra.x,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  Symbol w=fol_witness(extra.y,false),y=unary(boolean.P1,w);x=unary(boolean.P0,w);
  h=both(g,both(set_in(x,carrier),set_in(y,carrier)));
  for(unsigned i=0;i<2;++i){
    Symbol k=both(h,eq_value(x,pts[i]));Theorem inner[2];
    for(unsigned j=0;j<2;++j){
      Symbol l=both(k,eq_value(y,pts[j]));
      Theorem xe=logic_extract(l,eq_value(x,pts[i])),ye=logic_and_right(logic_assume(l)),changed;
      Symbol z=pts[j];
      if(i==j)changed=logic_eq_congruence(sets.In,xe,ye);
      else{
        Theorem value=logic_eq_transitive(raw_apply_congruence(xe,q,x,pts[i]),logic_weaken(l,values[i]));
        changed=logic_eq_congruence(sets.In,ye,value);
      }
      changed=logic_eq_argument(boolean.Not,changed,boolean.False,false);
      Theorem absent=logic_eq_rewrite(logic_from_truth(l,set_fact(s,"membership-irreflexive",z,z)),logic_eq_symmetry(changed));
      inner[j]=deny_crossing(absent,set_in(x,y),set_in(y,fun_apply(q,x)),set_in(fun_apply(q,x),fun_apply(q,y)),i==j?0:1);
    }
    cases=logic_rewrite(logic_extract(k,set_in(y,carrier)),set_upair_membership(y,a,b));
    branches[i]=logic_or_cases(cases,inner[0],inner[1]);
  }
  cases=logic_rewrite(logic_extract(h,set_in(x,carrier)),set_upair_membership(x,a,b));
  Theorem nc=fol_all_intro(extra.y,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(perm,bool_implications_conjoin(inv,nc)),def);
  result=aligned(result,st.y);fol_fold_end(&application);fol_operators_end(folds,nf);return result;
}

static Theorem member_distinct(DefinitionState *s,Theorem member,Symbol a,Symbol b) {
  Symbol g=get_thm(member)->x,equal=eq_value(a,b),h=both(g,equal);
  Theorem self=logic_eq_rewrite(logic_weaken(h,member),logic_eq_argument(sets.In,logic_and_right(logic_assume(h)),b,false));
  Theorem impossible=logic_contradiction(self,logic_from_truth(h,set_fact(s,"membership-irreflexive",b,b)),boolean.False);
  return logic_rewrite(logic_curry(impossible),boolean_equation(term(boolean.Impl,equal,boolean.False),unary(boolean.Not,equal),1,&equal));
}
static Theorem rewrite_absence(Theorem absent,Theorem comparison) {
  return logic_eq_rewrite(absent,logic_eq_symmetry(logic_eq_argument(boolean.Not,comparison,boolean.False,false)));
}
Theorem four_color_matching_enclosed_union(DefinitionState *s,Symbol target) {
  Theorem single=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-single-chord"));
  Theorem join=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-disjoint-union"));
  (void)set_fact(s,"membership-asymmetric",X,Y);
  FolFold folds[10];size_t nf=prepare(s,folds);Symbol on=require_noncrossing_matching_on(s),at=require_graph_apply(s);
  fol_fold_begin(folds+nf++,on);fol_fold_begin(folds+nf++,sets.Disjoint);
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x;
  Theorem given=logic_assume(g),source=logic_and_left(given),order=logic_and_right(given);
  Matching p=matching_parts_for(s,source,on,view(get_thm(source)->y,on).x);
  Theorem ab=logic_and_left(order),bounds=logic_and_right(order);ThmBody endpoints=view(get_thm(ab)->y,sets.In);
  Symbol a=endpoints.x,b=endpoints.y,edge=set_upair(a,b),q=chord_graph(a,b);
  Theorem chord=apply(logic_from_truth(g,formula(single,a,b)),member_distinct(s,ab,a,b));
  chord=aligned(chord,term(on,edge,q));Matching c=matching_parts_for(s,chord,on,edge);
  /* The endpoint set is disjoint from the strictly intermediate carrier. */
  Theorem disjointDef=set_disjoint_definition(p.n,edge);Symbol all=get_thm(disjointDef)->f,x=fol_witness(all,false);
  Symbol h=both(g,set_in(x,p.n)),k=both(h,set_in(x,edge));
  Theorem bx=apply(fol_all_eliminate(logic_weaken(k,bounds),x),logic_extract(k,set_in(x,p.n)));
  Symbol ends[]={a,b};Theorem branches[2];
  for(unsigned i=0;i<2;++i){
    Symbol l=both(k,eq_value(x,ends[i]));Theorem e=logic_and_right(logic_assume(l));
    Theorem self=i?logic_weaken(l,logic_and_right(bx)):logic_weaken(l,logic_and_left(bx));
    self=logic_eq_rewrite(self,logic_eq_argument(sets.In,e,ends[i],i==0));
    branches[i]=logic_contradiction(self,logic_from_truth(l,set_fact(s,"membership-irreflexive",ends[i],ends[i])),boolean.False);
  }
  Theorem cases=logic_rewrite(logic_and_right(logic_assume(k)),set_upair_membership(x,a,b));
  Theorem impossible=logic_curry(logic_or_cases(cases,branches[0],branches[1]));Symbol atom=set_in(x,edge);
  Theorem absent=logic_rewrite(impossible,boolean_equation(term(boolean.Impl,atom,boolean.False),unary(boolean.Not,atom),1,&atom));
  Theorem disjoint=fol_rewrite_reverse(fol_all_intro(all,logic_curry(absent)),disjointDef);
  disjoint=logic_rewrite(disjoint,set_disjoint_symmetric(p.n,edge));
  Theorem law=formula(join,term(boolean.Pair,edge,q),term(boolean.Pair,p.n,p.m));
  Symbol cross=view(view(view(get_thm(law)->f,boolean.Impl).x,boolean.And).y,boolean.And).y;
  Symbol w=fol_witness(cross,false),y=unary(boolean.P1,w);x=unary(boolean.P0,w);
  h=both(g,both(set_in(x,edge),set_in(y,p.n)));
  Theorem ym=logic_and_right(logic_and_right(logic_assume(h)));
  Theorem by=apply(fol_all_eliminate(logic_weaken(h,bounds),y),ym);
  Symbol fy=mate(&p,y),qx=mate(&c,x);
  Theorem bf=apply(fol_all_eliminate(logic_weaken(h,bounds),fy),mate_member(&p,ym));
  /* Only the a-endpoint needs its value: q(a)=b is a graph-edge evaluation. */
  Symbol abEdge=term(boolean.Pair,a,b);
  Theorem hit=logic_from_truth(h,proof_equation(eq_reflexive(abEdge)));
  hit=logic_rewrite_reverse(hit,set_singleton_membership(abEdge,abEdge));
  hit=logic_or_intro(hit,set_in(abEdge,set_singleton(term(boolean.Pair,b,a))),false);
  hit=logic_rewrite_reverse(hit,set_union2_membership(abEdge,set_singleton(abEdge),set_singleton(term(boolean.Pair,b,a))));
  Theorem value=apply(logic_from_truth(h,proof_equation(fun_apply_value(q,a,b))),bool_implications_conjoin(logic_weaken(h,c.function),hit));
  Theorem app=opened(at,q,a);app=proof_trans(app,fol_equal(get_thm(app)->f,fun_apply(q,a)));
  value=logic_rewrite(value,proof_congruence(equality_axioms.Eq,proof_symm(app),proof_refl(b)));
  for(unsigned i=0;i<2;++i){
    k=both(h,eq_value(x,ends[i]));Theorem e=logic_and_right(logic_assume(k)),left,right;
    if(!i){
      Theorem qxEq=fol_object_congruence(e,term(at,ctx_lift(q),context.Bvar0));
      qxEq=aligned(qxEq,eq_value(qx,term(at,q,a)));qxEq=logic_eq_transitive(qxEq,logic_weaken(k,value));
      left=opposite_order(s,logic_weaken(k,logic_and_right(bf)),fy,b);
      left=rewrite_absence(left,logic_eq_argument(sets.In,qxEq,fy,false));
      left=deny_crossing(left,set_in(x,y),set_in(y,qx),set_in(qx,fy),2);
      right=opposite_order(s,logic_weaken(k,logic_and_left(by)),a,y);
      right=rewrite_absence(right,logic_eq_argument(sets.In,e,y,true));
      right=deny_crossing(right,set_in(y,x),set_in(x,fy),set_in(fy,qx),0);
    }else{
      left=opposite_order(s,logic_weaken(k,logic_and_right(by)),y,b);
      left=rewrite_absence(left,logic_eq_argument(sets.In,e,y,false));
      left=deny_crossing(left,set_in(x,y),set_in(y,qx),set_in(qx,fy),0);
      right=opposite_order(s,logic_weaken(k,logic_and_right(bf)),fy,b);
      right=rewrite_absence(right,logic_eq_argument(sets.In,e,fy,false));
      right=deny_crossing(right,set_in(y,x),set_in(x,fy),set_in(fy,qx),1);
    }
    branches[i]=bool_implications_conjoin(left,right);
  }
  cases=logic_rewrite(logic_extract(h,set_in(x,edge)),set_upair_membership(x,a,b));
  Theorem nc=fol_all_intro(cross,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  Theorem result=apply(logic_from_truth(g,law),bool_implications_conjoin(bool_implications_conjoin(chord,source),bool_implications_conjoin(disjoint,nc)));
  result=aligned(result,st.y);fol_operators_end(folds,nf);return result;
}

Theorem four_color_matching_first_reconstruction(DefinitionState *s,Symbol target) {
  Theorem enclose=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-enclosed-union"));
  Theorem separate=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-separated-union"));
  Theorem carrier=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-carrier"));
  const char *sn[]={"nat-member","ordinal-successor","ordinal-zero-partition","ordinal-difference-separation","transitive-successor-subset"};
  for(size_t i=0;i<sizeof sn/sizeof*sn;++i)(void)set_fact(s,sn[i],X,Y);
  (void)arithmetic_fact(s,"to-nat-closed",X,Y);
  FolFold folds[10];size_t nf=prepare(s,folds);Symbol on=require_noncrossing_matching_on(s),succ=require_successor(s);
  fol_fold_begin(folds+nf++,on);fol_fold_begin(folds+nf++,succ);
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x;
  Theorem given=logic_assume(g),bounds=logic_and_left(given),matches=logic_and_right(given),inner=logic_and_left(matches),outer=logic_and_right(matches);
  ThmBody jm=view(get_thm(logic_and_left(bounds))->y,sets.In),mi=view(get_thm(inner)->y,on),mo=view(get_thm(outer)->y,on);
  Symbol j=jm.x,n=jm.y,sj=unary(succ,j),z=boolean.False,c=chord_graph(z,j),q=set_union2(c,mi.y),resultGraph=set_union2(q,mo.y);
  Symbol count=view(n,require_to_nat(s)).x;
  Theorem nn=aligned(logic_from_truth(g,arithmetic_fact(s,"to-nat-closed",count,count)),unary(require_natural(s),n));
  Theorem nj=apply(logic_from_truth(g,set_fact(s,"nat-member",n,j)),bool_implications_conjoin(nn,logic_and_left(bounds)));
  Theorem oj=logic_and_left(fol_rewrite(nj,opened(require_natural(s),j,j)));
  Theorem onat=logic_and_left(fol_rewrite(nn,opened(require_natural(s),n,n)));
  Theorem osj=apply(logic_from_truth(g,set_fact(s,"ordinal-successor",j,j)),oj);
  osj=aligned(osj,unary(require_ordinal(s),sj));
  Theorem encl=formula(enclose,term(boolean.Pair,mi.x,mi.y),term(boolean.Pair,z,j));
  Symbol all=view(view(view(get_thm(encl)->f,boolean.Impl).x,boolean.And).y,boolean.And).y;
  Symbol w=fol_witness(all,false),h=both(g,set_in(w,mi.x));
  Theorem each=fol_rewrite(logic_and_right(logic_assume(h)),select_membership(w,j,set_in(z,context.Bvar0)));
  each=bool_implications_conjoin(logic_and_right(each),logic_and_left(each));
  Theorem intermediate=fol_all_intro(all,logic_curry(each));
  Theorem prefix=apply(logic_from_truth(g,encl),bool_implications_conjoin(inner,bool_implications_conjoin(logic_and_right(bounds),intermediate)));
  Theorem nonzero=member_distinct(s,logic_and_right(bounds),z,j);
  nonzero=logic_rewrite(nonzero,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(z,j)));
  Theorem partition=apply(logic_from_truth(g,set_fact(s,"ordinal-zero-partition",j,j)),bool_implications_conjoin(oj,nonzero));
  partition=aligned(partition,eq_value(set_union2(mi.x,set_singleton(z)),j));
  Theorem prefEq=chord_prefix(s,mi.x,j,partition);
  prefEq=logic_eq_transitive(logic_from_truth(g,proof_equation(eq_introduce(set_lattice_commutative(true,set_upair(z,j),mi.x)))),prefEq);
  Theorem changed=fol_object_congruence(prefEq,term(on,context.Bvar0,ctx_lift(q)));
  changed=aligned(changed,eq_value(term(on,set_union2(set_upair(z,j),mi.x),q),term(on,sj,q)));
  prefix=logic_eq_rewrite(aligned(prefix,view(get_thm(changed)->y,equality_axioms.Eq).x),changed);
  Theorem order=apply(logic_from_truth(g,set_fact(s,"ordinal-difference-separation",sj,n)),bool_implications_conjoin(osj,onat));
  Theorem law=formula(separate,term(boolean.Pair,sj,q),term(boolean.Pair,mo.x,mo.y));
  Theorem result=apply(logic_from_truth(g,law),bool_implications_conjoin(bool_implications_conjoin(prefix,outer),order));
  Theorem trans=logic_and_left(fol_rewrite(onat,opened(require_ordinal(s),n,n)));
  Theorem subset=apply(logic_from_truth(g,set_fact(s,"transitive-successor-subset",j,n)),trans);
  subset=aligned(subset,eq_value(set_subset(sj,n),set_in(j,n)));
  subset=logic_eq_rewrite(logic_and_left(bounds),logic_eq_symmetry(subset));
  Theorem cover=logic_from_truth(g,proof_equation(eq_introduce(set_union_difference(sj,n))));
  Theorem selected=apply(logic_from_truth(g,proof_equation(set_lattice_selected(true,sj,n))),subset);
  cover=logic_eq_transitive(cover,selected);
  cover=aligned(cover,eq_value(set_union2(sj,mo.x),n));
  changed=fol_object_congruence(cover,term(on,context.Bvar0,ctx_lift(resultGraph)));
  changed=aligned(changed,eq_value(term(on,set_union2(sj,mo.x),resultGraph),term(on,n,resultGraph)));
  result=logic_eq_rewrite(aligned(result,view(get_thm(changed)->y,equality_axioms.Eq).x),changed);
  result=logic_eq_rewrite(result,logic_eq_symmetry(logic_from_truth(g,formula(carrier,count,resultGraph))));
  result=aligned(result,st.y);fol_operators_end(folds,nf);return result;
}

static Theorem restriction_carrier_eq(Symbol graph,Theorem equality) {
  ThmBody e=view(get_thm(equality)->y,equality_axioms.Eq);
  Theorem t=fol_object_congruence(equality,fun_restrict(ctx_lift(graph),context.Bvar0));
  return aligned(t,eq_value(fun_restrict(graph,e.x),fun_restrict(graph,e.y)));
}
Theorem four_color_matching_first_recovery(DefinitionState *s,Symbol target) {
  const char *sn[]={"nat-member","ordinal-zero-partition","transitive-successor-subset"};
  for(size_t i=0;i<sizeof sn/sizeof*sn;++i)(void)set_fact(s,sn[i],X,Y);
  (void)arithmetic_fact(s,"to-nat-closed",X,Y);
  FolFold folds[9];size_t nf=prepare(s,folds);Symbol succ=require_successor(s);fol_fold_begin(folds+nf++,succ);
  FolFold application;fol_unfold_begin(&application,require_graph_apply(s));
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x,z=boolean.False;
  Matching p=matching_parts(s,logic_and_left(logic_assume(g)));Theorem zero=logic_and_right(logic_assume(g));
  Symbol j=mate(&p,z),sj=unary(succ,j),inside=set_select(j,set_in(z,context.Bvar0)),outside=set_difference(p.n,sj),edge=set_upair(z,j);
  Theorem jm=mate_member(&p,zero),twice=involution(&p,zero);
  Symbol count=view(get_thm(p.matching)->y,require_noncrossing_matching(s)).x;
  Theorem nn=aligned(logic_from_truth(g,arithmetic_fact(s,"to-nat-closed",count,count)),unary(require_natural(s),p.n));
  Theorem nj=apply(logic_from_truth(g,set_fact(s,"nat-member",p.n,j)),bool_implications_conjoin(nn,jm));
  Theorem oj=logic_and_left(fol_rewrite(nj,opened(require_natural(s),j,j)));
  Theorem on=logic_and_left(fol_rewrite(nn,opened(require_natural(s),p.n,p.n)));
  Theorem nozero=logic_and_left(apply(fol_all_eliminate(p.involution,z),zero));
  Theorem partition=apply(logic_from_truth(g,set_fact(s,"ordinal-zero-partition",j,j)),bool_implications_conjoin(oj,nozero));
  partition=aligned(partition,eq_value(set_union2(inside,set_singleton(z)),j));
  Theorem prefix=chord_prefix(s,inside,j,partition);
  prefix=logic_eq_transitive(logic_from_truth(g,proof_equation(eq_introduce(set_lattice_commutative(true,edge,inside)))),prefix);
  Theorem trans=logic_and_left(fol_rewrite(on,opened(require_ordinal(s),p.n,p.n)));
  Theorem subset=apply(logic_from_truth(g,set_fact(s,"transitive-successor-subset",j,p.n)),trans);
  subset=aligned(subset,eq_value(set_subset(sj,p.n),set_in(j,p.n)));
  subset=logic_eq_rewrite(jm,logic_eq_symmetry(subset));
  Theorem cover=logic_from_truth(g,proof_equation(eq_introduce(set_union_difference(sj,p.n))));
  cover=logic_eq_transitive(cover,apply(logic_from_truth(g,proof_equation(set_lattice_selected(true,sj,p.n))),subset));
  Theorem prefCover=fol_object_congruence(prefix,set_union2(context.Bvar0,ctx_lift(outside)));
  prefCover=aligned(prefCover,eq_value(set_union2(set_union2(edge,inside),outside),set_union2(sj,outside)));
  cover=logic_eq_transitive(prefCover,cover);
  Symbol points[]={z,j};Theorem members[]={zero,jm},single[2];
  for(unsigned i=0;i<2;++i){
    Theorem dm=logic_eq_rewrite(members[i],logic_eq_argument(sets.In,logic_eq_symmetry(p.domain),points[i],true));
    single[i]=apply(logic_from_truth(g,proof_equation(fun_restrict_singleton(p.m,points[i]))),bool_implications_conjoin(p.function,dm));
    Symbol value=mate(&p,points[i]);
    single[i]=aligned(single[i],eq_value(fun_restrict(p.m,set_singleton(points[i])),set_singleton(term(boolean.Pair,points[i],value))));
    if(i){
      Theorem change=fol_object_congruence(twice,set_singleton(term(boolean.Pair,ctx_lift(j),context.Bvar0)));
      change=aligned(change,eq_value(set_singleton(term(boolean.Pair,j,value)),set_singleton(term(boolean.Pair,j,z))));
      single[i]=logic_eq_transitive(single[i],change);
    }
  }
  Theorem chord=restriction_carrier_eq(p.m,logic_from_truth(g,proof_equation(eq_introduce(proof_symm(set_union_singletons(z,j))))));
  chord=logic_eq_transitive(chord,logic_from_truth(g,proof_equation(eq_introduce(fun_restrict_union(p.m,set_singleton(z),set_singleton(j))))));
  chord=logic_eq_transitive(chord,binary_object_eq(sets.Union2,single[0],single[1]));
  Symbol ri=fun_restrict(p.m,inside),ro=fun_restrict(p.m,outside);
  Theorem regroup=binary_object_eq(sets.Union2,logic_eq_symmetry(chord),logic_from_truth(g,proof_equation(eq_reflexive(ri))));
  regroup=logic_eq_transitive(regroup,logic_from_truth(g,proof_equation(eq_introduce(proof_symm(fun_restrict_union(p.m,edge,inside))))));
  regroup=binary_object_eq(sets.Union2,regroup,logic_from_truth(g,proof_equation(eq_reflexive(ro))));
  regroup=logic_eq_transitive(regroup,logic_from_truth(g,proof_equation(eq_introduce(proof_symm(fun_restrict_union(p.m,set_union2(edge,inside),outside))))));
  regroup=logic_eq_transitive(regroup,restriction_carrier_eq(p.m,cover));
  regroup=logic_eq_transitive(regroup,restriction_carrier_eq(p.m,logic_eq_symmetry(p.domain)));
  Theorem full=logic_from_truth(g,proof_equation(eq_introduce(fun_restrict_full(p.m))));
  full=aligned(full,eq_value(fun_restrict(p.m,fun_domain(p.m)),p.m));
  regroup=logic_eq_transitive(regroup,full);
  regroup=aligned(regroup,st.y);fol_fold_end(&application);fol_operators_end(folds,nf);return regroup;
}

/* Transport a member of the first summand through the interval partition;
 * avoid manufacturing a separate universal subset proof. */
static Theorem sum_prefix_member(Theorem interval,Theorem member) {
  Theorem equation=logic_and_left(logic_and_right(interval));
  ThmBody e=view(get_thm(equation)->y,equality_axioms.Eq),u=view(e.x,sets.Union2);
  Symbol x=view(get_thm(member)->y,sets.In).x;
  member=logic_or_intro(aligned(member,set_in(x,u.x)),set_in(x,u.y),false);
  member=logic_rewrite_reverse(member,set_union2_membership(x,u.x,u.y));
  return logic_eq_rewrite(member,logic_eq_argument(sets.In,equation,x,true));
}
/* A loaded arithmetic recipe can retain the defining view of intAdd.
 * Close that one wrapper before using the interval's three conclusions. */
static Theorem sum_interval(DefinitionState *s,Theorem left,Theorem right) {
  Symbol nat=require_natural(s),add=require_integer_add(s),g=get_thm(left)->x;
  Symbol a=view(get_thm(left)->y,nat).x,b=view(get_thm(right)->y,nat).x;
  Theorem result=apply(logic_from_truth(g,arithmetic_fact(s,"natural-add-interval",a,b)),bool_implications_conjoin(left,right));
  Symbol image=set_image(b,term(add,ctx_lift(a),context.Bvar0)),sum=term(add,a,b);
  Symbol expected=both(unary(nat,sum),both(eq_value(set_union2(a,image),sum),set_disjoint(a,image)));
  FolFold wrapper;fol_unfold_begin(&wrapper,add);
  result=aligned(result,expected);fol_fold_end(&wrapper);return result;
}
static Theorem matching_carrier_eq(DefinitionState *s,Theorem matching,Theorem equation,Symbol graph) {
  Symbol on=require_noncrossing_matching_on(s);ThmBody e=view(get_thm(equation)->y,equality_axioms.Eq);
  Theorem changed=fol_object_congruence(equation,term(on,context.Bvar0,ctx_lift(graph)));
  changed=aligned(changed,eq_value(term(on,e.x,graph),term(on,e.y,graph)));
  return logic_eq_rewrite(aligned(matching,term(on,e.x,graph)),changed);
}
#include "matching-smooth-leading.inc"

Theorem four_color_matching_pair_reconstruction(DefinitionState *s,Symbol target) {
  Theorem shiftLaw=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-shift-forward"));
  Theorem reconstruct=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-first-reconstruction"));
  const char *sn[]={"nat-zero","nat-successor","successor-membership","ordinal-positive-tail"};
  for(size_t i=0;i<sizeof sn/sizeof*sn;++i)(void)set_fact(s,sn[i],X,Y);
  (void)arithmetic_fact(s,"natural-add-interval",X,Y);(void)arithmetic_fact(s,"to-nat-identity",X,Y);
  Theorem zeroSuccessor=arithmetic_successor_zero(s);
  FolFold folds[14];size_t nf=prepare(s,folds);Symbol nat=require_natural(s),add=require_integer_add(s),succ=require_successor(s),on=require_noncrossing_matching_on(s),
    conj=require_graph_conjugate(s),shift=require_natural_shift(s),norm=require_to_nat(s);
  fol_fold_begin(folds+nf++,add);fol_fold_begin(folds+nf++,succ);fol_fold_begin(folds+nf++,on);fol_fold_begin(folds+nf++,conj);fol_fold_begin(folds+nf++,shift);
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x;
  Theorem given=logic_assume(g),numbers=logic_and_left(given),matches=logic_and_right(given),na=logic_and_left(numbers),nb=logic_and_right(numbers);
  Symbol a=view(get_thm(na)->y,nat).x,b=view(get_thm(nb)->y,nat).x,z=boolean.False,one=boolean.True;
  Theorem ma=logic_and_left(matches),mb=logic_and_right(matches);
  Symbol mi=view(get_thm(ma)->y,require_noncrossing_matching(s)).y,mo=view(get_thm(mb)->y,require_noncrossing_matching(s)).y;
  Symbol j=term(add,one,a),sj=unary(succ,j),n=term(add,sj,b),ni=unary(norm,n);
  Theorem nOne=apply(logic_from_truth(g,set_fact(s,"nat-successor",z,z)),logic_from_truth(g,set_fact(s,"nat-zero",X,Y)));
  nOne=aligned(nOne,unary(nat,unary(succ,z)));nOne=logic_rewrite(nOne,proof_diagonal_congruence(nat,zeroSuccessor));
  Theorem first=sum_interval(s,nOne,na);
  Theorem nj=aligned(logic_and_left(first),unary(nat,j));
  Theorem zeroIn=logic_from_truth(g,proof_equation(eq_reflexive(z)));
  zeroIn=logic_rewrite_reverse(zeroIn,set_singleton_membership(z,z));
  zeroIn=logic_rewrite_reverse(zeroIn,proof_congruence(sets.In,proof_refl(z),set_truth()));
  zeroIn=sum_prefix_member(first,zeroIn);
  Theorem nsj=aligned(apply(logic_from_truth(g,set_fact(s,"nat-successor",j,j)),nj),unary(nat,sj));
  Theorem second=sum_interval(s,nsj,nb);
  Theorem nn=aligned(logic_and_left(second),unary(nat,n));
  Theorem inSucc=logic_or_intro(logic_from_truth(g,proof_equation(eq_reflexive(j))),set_in(j,j),true);
  inSucc=logic_eq_rewrite(inSucc,logic_eq_symmetry(logic_from_truth(g,set_fact(s,"successor-membership",j,j))));
  inSucc=aligned(inSucc,set_in(j,sj));
  Theorem jIn=sum_prefix_member(second,inSucc);
  Theorem normN=apply(logic_from_truth(g,arithmetic_fact(s,"to-nat-identity",n,n)),nn);
  normN=aligned(normN,eq_value(ni,n));
  jIn=logic_eq_rewrite(jIn,logic_eq_argument(sets.In,logic_eq_symmetry(normN),j,true));
  Symbol inner=term(conj,term(shift,a,one),mi),outer=term(conj,term(shift,b,sj),mo);
  Theorem innerMatch=apply(logic_from_truth(g,formula(shiftLaw,term(boolean.Pair,a,one),mi)),ma);
  Theorem ci=normalized_interval(s,na,nOne);
  Theorem oj=logic_and_left(fol_rewrite(nj,opened(nat,j,j)));
  Theorem positive=apply(logic_from_truth(g,set_fact(s,"ordinal-positive-tail",j,j)),oj);
  Symbol inside=set_select(j,set_in(z,context.Bvar0));positive=aligned(positive,eq_value(inside,set_difference(j,one)));
  ci=logic_eq_transitive(ci,logic_eq_symmetry(positive));innerMatch=matching_carrier_eq(s,innerMatch,ci,inner);
  Theorem outerMatch=apply(logic_from_truth(g,formula(shiftLaw,term(boolean.Pair,b,sj),mo)),mb);
  Theorem co=normalized_interval(s,nb,nsj);
  Theorem change=fol_object_congruence(logic_eq_symmetry(normN),set_difference(context.Bvar0,ctx_lift(sj)));
  change=aligned(change,eq_value(set_difference(n,sj),set_difference(ni,sj)));
  co=logic_eq_transitive(co,change);outerMatch=matching_carrier_eq(s,outerMatch,co,outer);
  Theorem result=apply(logic_from_truth(g,formula(reconstruct,term(boolean.Pair,n,j),term(boolean.Pair,inner,outer))),
    bool_implications_conjoin(bool_implications_conjoin(jIn,zeroIn),bool_implications_conjoin(innerMatch,outerMatch)));
  result=aligned(result,st.y);fol_operators_end(folds,nf);return result;
}

/* Recover an endomatching from its inverse-shift relabeling. carrierEq is
 * range(shift)=the source carrier, already obtained from size identities. */
static Theorem recover_shift(DefinitionState *s,Theorem properties,Theorem matching,
    Symbol count,Symbol offset,Theorem carrierEq) {
  FolFold views[4];fol_unfold_begin(views,require_natural_shift(s));
  fol_unfold_begin(views+1,require_graph_conjugate(s));fol_unfold_begin(views+2,require_inverse(s));
  fol_unfold_begin(views+3,require_graph_apply(s));
  Symbol g=get_thm(matching)->x,on=require_noncrossing_matching_on(s),f=term(require_natural_shift(s),count,offset);
  Matching p=matching_parts_for(s,matching,on,view(get_thm(matching)->y,on).x);
  Theorem props=logic_from_truth(g,formula(properties,count,offset)),inj=logic_and_left(props);
  Theorem range=logic_and_left(logic_and_right(logic_and_right(props)));
  Symbol interval=view(get_thm(carrierEq)->y,equality_axioms.Eq).x;
  range=aligned(range,eq_value(fun_image(f),interval));range=logic_eq_transitive(range,carrierEq);
  Theorem domain=logic_eq_transitive(p.domain,logic_eq_symmetry(range));
  Theorem image=logic_eq_transitive(p.range,logic_eq_symmetry(range));
  Theorem subset=fol_object_congruence(image,set_subset(ctx_lift(fun_image(p.m)),context.Bvar0));
  subset=aligned(subset,eq_value(set_subset(fun_image(p.m),fun_image(p.m)),set_subset(fun_image(p.m),fun_image(f))));
  Theorem self=logic_from_truth(g,proof_equation(set_subset_reflexive(fun_image(p.m))));
  subset=logic_eq_rewrite(self,subset);
  Theorem premise=bool_implications_conjoin(inj,bool_implications_conjoin(p.function,bool_implications_conjoin(domain,subset)));
  Theorem result=apply(logic_from_truth(g,proof_equation(fun_conjugate_image_round_trip(f,p.m))),premise);
  Symbol conj=require_graph_conjugate(s),inv=require_inverse(s),inner=term(conj,unary(inv,f),p.m);
  result=aligned(result,eq_value(term(conj,f,inner),p.m));
  fol_operators_end(views,4);return result;
}
Theorem four_color_matching_first_round_trip(DefinitionState *s,Symbol target) {
  Theorem decomposition=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-first-decomposition"));
  Theorem split=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-first-split"));
  Theorem recover=require_four_color_finitary_theorem(s,four_color_finitary_challenge("matching-first-recovery"));
  Theorem properties=require_arithmetic_theorem(s,arithmetic_challenge("natural-shift-properties"));
  (void)set_fact(s,"ordinal-positive-tail",X,Y);
  (void)fun_conjugate_image_round_trip(X,Y);
  FolFold folds[16];size_t nf=prepare(s,folds);Symbol nat=require_natural(s),succ=require_successor(s),on=require_noncrossing_matching_on(s),
    add=require_integer_add(s),conj=require_graph_conjugate(s),shift=require_natural_shift(s),inv=require_inverse(s),res=require_graph_restrict(s);
  fol_fold_begin(folds+nf++,succ);fol_fold_begin(folds+nf++,on);fol_fold_begin(folds+nf++,add);
  fol_fold_begin(folds+nf++,conj);fol_fold_begin(folds+nf++,shift);fol_fold_begin(folds+nf++,inv);fol_fold_begin(folds+nf++,res);
  ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x,z=boolean.False,one=boolean.True;
  Theorem ex=apply(logic_from_truth(g,formula(decomposition,X,Y)),logic_assume(g));
  Symbol pair=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);
  Theorem numbers=logic_and_left(parts),na=logic_and_left(numbers),nb=logic_and_right(numbers);
  Theorem rest=logic_and_right(parts),sizes=logic_and_left(rest),small=logic_and_right(rest);
  Symbol a=view(get_thm(na)->y,nat).x,b=view(get_thm(nb)->y,nat).x;
  ThmBody ea=view(get_thm(logic_and_left(sizes))->y,equality_axioms.Eq),eb=view(get_thm(logic_and_right(sizes))->y,equality_axioms.Eq);
  Symbol j=ea.x,n=eb.x,sj=unary(succ,j);
  Matching original=matching_parts(s,logic_and_left(logic_assume(g)));
  Theorem nn=aligned(logic_from_truth(g,arithmetic_fact(s,"to-nat-closed",view(get_thm(original.matching)->y,require_noncrossing_matching(s)).x,Y)),unary(nat,n));
  Theorem source=apply(logic_from_truth(g,formula(split,X,Y)),logic_assume(g));
  Theorem jm=logic_and_left(logic_and_left(source)),ri=logic_and_left(logic_and_right(source)),ro=logic_and_right(logic_and_right(source));
  Theorem nj=aligned(apply(logic_from_truth(g,set_fact(s,"nat-member",n,j)),bool_implications_conjoin(nn,jm)),unary(nat,j));
  Theorem nsj=aligned(apply(logic_from_truth(g,set_fact(s,"nat-successor",j,j)),nj),unary(nat,sj));
  Theorem nOne=apply(logic_from_truth(g,set_fact(s,"nat-successor",z,z)),logic_from_truth(g,set_fact(s,"nat-zero",X,Y)));
  nOne=aligned(nOne,unary(nat,unary(succ,z)));nOne=logic_rewrite(nOne,proof_diagonal_congruence(nat,arithmetic_successor_zero(s)));
  Symbol inside=view(get_thm(ri)->y,on).x,outside=view(get_thm(ro)->y,on).x;
  Theorem positive=apply(logic_from_truth(g,set_fact(s,"ordinal-positive-tail",j,j)),logic_and_left(fol_rewrite(nj,opened(nat,j,j))));
  positive=aligned(positive,eq_value(inside,set_difference(j,one)));
  Theorem ca=fol_object_congruence(logic_eq_symmetry(logic_and_left(sizes)),set_difference(context.Bvar0,one));
  ca=aligned(ca,eq_value(set_difference(term(add,one,a),one),set_difference(j,one)));
  ca=logic_eq_transitive(normalized_interval(s,na,nOne),ca);ca=logic_eq_transitive(ca,logic_eq_symmetry(positive));
  Theorem cb=fol_object_congruence(logic_eq_symmetry(logic_and_right(sizes)),set_difference(context.Bvar0,ctx_lift(sj)));
  cb=aligned(cb,eq_value(set_difference(term(add,sj,b),sj),outside));
  cb=logic_eq_transitive(normalized_interval(s,nb,nsj),cb);
  Theorem left=recover_shift(s,properties,ri,a,one,ca),right=recover_shift(s,properties,ro,b,sj,cb);
  Theorem chord=logic_from_truth(g,proof_equation(eq_reflexive(chord_graph(z,j))));
  Theorem restored=binary_object_eq(sets.Union2,binary_object_eq(sets.Union2,chord,left),right);
  Theorem old=apply(logic_from_truth(g,formula(recover,X,Y)),logic_assume(g));
  restored=logic_eq_transitive(restored,aligned(old,eq_value(view(get_thm(restored)->y,equality_axioms.Eq).y,original.m)));
  Theorem result=bool_implications_conjoin(numbers,bool_implications_conjoin(sizes,bool_implications_conjoin(small,restored)));
  result=fol_exists_intro(st.y,pair,result);
  fol_operators_end(folds,nf);return result;
}

/* A fixed-point-free involution is determined by its smaller endpoints.
 * Reuse this order argument for mate equality and for selection compatibility. */
Theorem four_color_matching_oriented(DefinitionState*s,Symbol target,bool equality){
 (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-closed"));
 (void)require_set_theory_theorem(s,set_theory_challenge("ordinal-member"));
 (void)require_set_theory_theorem(s,set_theory_challenge("ordinal-comparison"));
 if(equality)(void)fun_extensionality(boolean.P1,Y);
 FolFold folds[8];size_t nf=prepare(s,folds);
 ThmBody st=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=st.x;
 Theorem given=logic_assume(g);Matching p=matching_parts(s,logic_and_left(given)),q={0};
 Theorem forward=logic_and_right(given);
 if(equality){q=matching_parts(s,logic_and_left(forward));forward=logic_and_right(forward);}
 Theorem finish=equality?proof_equation(fun_extensionality(p.m,q.m)):opened(require_matching_selection(s),p.m,Y);
 Symbol all;
 if(equality){
  ThmBody rule=view(get_thm(finish)->f,boolean.Impl);
  all=view(view(rule.x,boolean.And).y,boolean.And).y;
 }else all=get_thm(finish)->f;
 Symbol i=fol_witness(all,false),bound=get_thm(fol_evaluate(i,view(all,quantifiers.AllImpl).x))->f,
  h=both(g,bound),j=mate(&p,i);
 Theorem im=in_carrier(&p,aligned(logic_extract(h,bound),set_in(i,fun_domain(p.m)))),jm=mate_member(&p,im);
 Symbol raw=view(get_thm(p.matching)->y,require_noncrossing_matching(s)).x;
 Theorem nn=logic_from_truth(h,arithmetic_fact(s,"to-nat-closed",raw,Y));
 Theorem on=logic_and_left(fol_rewrite(nn,opened(require_natural(s),p.n,p.n)));
 Theorem oi=ordinal_member(s,on,im,p.n,i),oj=ordinal_member(s,on,jm,p.n,j),order=compare(s,oi,oj,i,j);
 ThmBody cases=view(get_thm(order)->y,boolean.Or),rest=view(cases.y,boolean.Or);
 Symbol small=both(h,cases.x),other=both(h,cases.y),same=both(other,rest.x),large=both(other,rest.y);
 Theorem first=apply(apply(fol_all_eliminate(logic_weaken(small,forward),i),logic_weaken(small,im)),logic_extract(small,cases.x));
 Symbol point=equality?eq_value(j,mate(&q,i)):eq_value(set_in(i,Y),set_in(j,Y));
 first=aligned(first,point);
 Theorem nofixed=logic_and_left(apply(fol_all_eliminate(logic_weaken(same,p.involution),i),logic_weaken(same,im)));
 Theorem impossible=logic_contradiction(logic_eq_symmetry(logic_extract(same,rest.x)),nofixed,point);
 Theorem twice=involution(&p,logic_weaken(large,im));
 Theorem direction=logic_eq_rewrite(logic_extract(large,rest.y),logic_eq_argument(sets.In,logic_eq_symmetry(twice),j,true));
 Theorem last=apply(apply(fol_all_eliminate(logic_weaken(large,forward),j),logic_weaken(large,jm)),direction);
 if(equality){
  last=logic_eq_transitive(logic_eq_symmetry(twice),last); /* i = q(j) */
  last=fol_object_congruence(last,term(q.at,ctx_lift(q.m),context.Bvar0));
  last=logic_eq_transitive(last,involution(&q,logic_weaken(large,jm)));
  last=logic_eq_symmetry(last);
 }else{
  Theorem member=logic_eq_argument(sets.In,twice,Y,false);
  last=logic_eq_symmetry(logic_eq_transitive(last,member));
 }
 last=aligned(last,point);
 Theorem at=logic_or_cases(order,first,logic_or_cases(logic_extract(other,cases.y),impossible,last));
 /* graphApply is a named view of the ordinary function application used by
  * extensionality. Open only that view at the final API boundary. */
 FolFold application;fol_unfold_begin(&application,p.at);
 Symbol actual=get_thm(fol_evaluate(i,view(all,quantifiers.AllImpl).y))->f;
 at=aligned(at,actual);Theorem points=fol_all_intro(all,logic_curry(at));
 Theorem result;
 if(equality){
  Theorem domains=logic_eq_transitive(p.domain,logic_eq_symmetry(q.domain));
  result=apply(logic_from_truth(g,finish),bool_implications_conjoin(bool_implications_conjoin(p.function,q.function),bool_implications_conjoin(domains,points)));
 }else result=fol_rewrite_reverse(points,finish);
 fol_fold_end(&application);fol_operators_end(folds,nf);return result;
}
