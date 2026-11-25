#include "internal.h"
#include "definitions/auxiliary.h"
#include "definitions/functions.h"
#include "definitions/set-theory.h"
#include "prover/arithmetic/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/sets/cardinals.h"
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
typedef struct {
  DefinitionState *s;Symbol guard,n,m,at;
  Theorem matching,injective,function,domain,range,involution,noncross;
} Matching;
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
  fin=logic_eq_rewrite(logic_and_left(given),fin);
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
  Theorem regroup=proof_congruence(sets.Union2,proof_refl(inside),proof_symm(set_union_singletons(z,j)));
  regroup=proof_trans(regroup,proof_symm(set_lattice_associative(true,inside,set_singleton(z),set_singleton(j))));
  Theorem prefixEq=fol_object_congruence(partition,set_union2(context.Bvar0,ctx_lift(set_singleton(j))));
  prefixEq=logic_eq_transitive(logic_from_truth(g,proof_equation(eq_introduce(regroup))),prefixEq);
  Theorem succDef=opened(succ,j,j);succDef=proof_trans(succDef,fol_equal(get_thm(succDef)->f,set_union2(j,set_singleton(j))));
  prefixEq=logic_eq_transitive(prefixEq,logic_from_truth(g,proof_equation(eq_introduce(proof_symm(succDef)))));
  prefixEq=aligned(prefixEq,eq_value(prefix,sj));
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
