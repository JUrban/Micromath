/* Degree intervals use a zero upper bound for infinity. All order arguments
 * below concern the normalized endpoints and observation. */
#include <string.h>
#include "internal.h"
#include "degree-ranges.h"
#include "order-internal.h"
#include "structural-laws.h"
#include "definitions/four-color/parts.h"
#include "definitions/four-color/structure.h"
#include "prover/arithmetic/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/core/lemma-store.h"
#include "prover/sets/algebra.h"
#include "prover/sets/theorems.h"

typedef struct {
  DefinitionState *s;
  Symbol norm, natural, lt, empty, contains, subset, disjoint;
} Ranges;

static Symbol no(Symbol p) { return unary(boolean.Not,p); }
static Symbol either(Symbol a,Symbol b) { return term(boolean.Or,a,b); }
static Symbol imp(Symbol a,Symbol b) { return term(boolean.Impl,a,b); }
static Symbol pair(Symbol a,Symbol b) { return term(boolean.Pair,a,b); }
static Symbol lo(const Ranges *r,Symbol range) { return unary(r->norm,unary(boolean.P0,range)); }
static Symbol hi(const Ranges *r,Symbol range) { return unary(r->norm,unary(boolean.P1,range)); }
static Symbol infinity(const Ranges *r,Symbol range) { return eq_value(hi(r,range),boolean.False); }

static Theorem then(Theorem fact,Theorem rule) {
  ThmBody statement=view(get_thm(rule)->f,boolean.Impl);
  return bool_implication_transitive(fol_align_conclusion(fact,statement.x),
    proof_as_application(rule,boolean.Impl,statement.x,statement.y));
}

static Theorem named(const Ranges *r,const char *name,Symbol a,Symbol b,bool arith) {
  const DefinitionChallenge *c=arith?arithmetic_challenge(name):set_theory_challenge(name);
  Theorem result=arith?require_arithmetic_theorem(r->s,c):require_set_theory_theorem(r->s,c);
  result=proof_trans(proof_equation(result),opened(definition_require(r->s,&c->recipe),X,Y));
  return proof_equation(proof_template_instantiate(result,a,b));
}

static Theorem natural(const Ranges *r,Symbol normalized,Symbol g) {
  ThmBody term=view(normalized,r->norm);
  Theorem t=logic_from_truth(g,named(r,"to-nat-closed",term.x,Y,true));
  return fol_align_conclusion(t,unary(r->natural,normalized));
}

static Theorem ordinal(const Ranges *r,Symbol normalized,Symbol g) {
  return logic_and_left(fol_rewrite(natural(r,normalized,g),opened(r->natural,normalized,normalized)));
}

/* As all operands here are normalized, the right clamp can be removed. */
static Theorem less_membership(const Ranges *r,Symbol a,Symbol b) {
  Theorem left=opened(r->lt,a,b);
  Theorem denominator=then(natural(r,b,boolean.True),named(r,"to-nat-identity",b,Y,true));
  denominator=proof_equation(logic_close(denominator));
  ThmBody equality=view(get_thm(denominator)->f,equality_axioms.Eq);
  denominator=eq_eliminate(proof_as_application(denominator,equality_axioms.Eq,equality.x,equality.y));
  Theorem right=proof_congruence(sets.In,proof_refl(a),denominator);
  return proof_trans(proof_trans(left,fol_equal(get_thm(left)->f,get_thm(right)->out)),right);
}

static Theorem less_transitive(const Ranges *r,Symbol a,Symbol b,Symbol c,Theorem p,Theorem q) {
  Theorem rule=four_color_natural_order_rule(r->s,r->lt,pair(a,pair(b,c)),true);
  return then(bool_implications_conjoin(p,q),rule);
}

/* The non-strict order is the complement of reverse strict order. On
 * naturals it is equivalently the strict forward order or equality. */
static Theorem weak_cases(const Ranges *r,Symbol a,Symbol b,Theorem weak) {
  Symbol g=get_thm(weak)->x;
  Theorem order=then(bool_implications_conjoin(ordinal(r,a,g),ordinal(r,b,g)),
    named(r,"ordinal-comparison",a,b,false));
  Theorem lt=less_membership(r,a,b),gt=less_membership(r,b,a);
  Symbol lt_value=get_thm(lt)->out,gt_value=get_thm(gt)->out,equal=eq_value(a,b);
  Theorem restore=proof_congruence(boolean.Or,proof_symm(lt),
    proof_congruence(boolean.Or,proof_refl(equal),proof_symm(gt)));
  order=fol_rewrite(order,restore);
  Symbol alternatives=either(lt_value,either(equal,gt_value));
  const Symbol atoms[]={lt_value,equal,gt_value};
  Theorem rule=boolean_tautology(imp(both(alternatives,no(gt_value)),either(lt_value,equal)),3,atoms);
  return then(bool_implications_conjoin(order,weak),proof_equation(rule));
}

/* a<b<=c or a<=b<c, distinguished by which input is non-strict. */
static Theorem mixed_transitive(const Ranges *r,Symbol a,Symbol b,Symbol c,
                                Theorem first,Theorem second,bool weak_first) {
  Theorem weak=weak_first?first:second,strong=weak_first?second:first;
  Symbol left=weak_first?a:b,right=weak_first?b:c;
  Theorem alternatives=weak_cases(r,left,right,weak);
  Symbol g=get_thm(weak)->x,lt=term(r->lt,left,right),eq=eq_value(left,right);
  Symbol strict_guard=both(g,lt),equal_guard=both(g,eq);
  Theorem strict=less_transitive(r,a,b,c,
    weak_first?logic_extract(strict_guard,lt):logic_weaken(strict_guard,strong),
    weak_first?logic_weaken(strict_guard,strong):logic_extract(strict_guard,lt));
  Theorem equality=logic_extract(equal_guard,eq);
  if(weak_first)equality=logic_eq_symmetry(equality);
  Symbol body=weak_first?term(r->lt,context.Bvar0,ctx_lift(c)):
    term(r->lt,ctx_lift(a),context.Bvar0);
  FolFold fold;fol_fold_begin(&fold,r->lt);
  Theorem rewrite=fol_object_congruence(equality,body);
  fol_fold_end(&fold);
  Theorem same=logic_eq_rewrite(logic_weaken(equal_guard,strong),rewrite);
  return fol_align_conclusion(logic_or_cases(alternatives,strict,same),term(r->lt,a,c));
}

static Theorem contrary_to(Theorem affirmative,Theorem contrary) {
  return fol_align_conclusion(contrary,no(get_thm(affirmative)->y));
}

static Theorem negative(Theorem affirmative,Theorem contrary) {
  Symbol bad=get_thm(affirmative)->x;
  ThmBody guard=view(bad,boolean.And);
  const Symbol atoms[]={guard.x,guard.y};
  Theorem rule=boolean_equation(no(bad),imp(guard.x,no(guard.y)),2,atoms);
  contrary=contrary_to(affirmative,contrary);
  return proof_as_application(proof_trans(proof_equation(logic_refute(affirmative,contrary)),rule),
    boolean.Impl,guard.x,no(guard.y));
}

static Theorem weak_transitive(const Ranges *r,Symbol a,Symbol b,Symbol c,Theorem first,Theorem second) {
  Symbol g=get_thm(first)->x,reversed=term(r->lt,c,a),bad=both(g,reversed);
  Theorem ca=logic_extract(bad,reversed),ab=logic_weaken(bad,first),bc=logic_weaken(bad,second);
  return negative(mixed_transitive(r,c,a,b,ca,ab,false),bc);
}

/* Given the observation's lower-bound proof, a finite upper endpoint
 * supplies a strict upper-bound proof. */
static Theorem finite_upper(const Ranges *r,Symbol box,Symbol value,Theorem fit,Theorem finite) {
  Symbol inf=infinity(r,box),upper=term(r->lt,unary(r->norm,value),hi(r,box));
  const Symbol atoms[]={inf,upper};
  Theorem rule=boolean_tautology(imp(both(either(inf,upper),no(inf)),upper),2,atoms);
  Theorem bounds=fol_rewrite(fit,opened(r->contains,box,value));
  return then(bool_implications_conjoin(logic_and_right(bounds),finite),proof_equation(rule));
}

static Theorem separated(const Ranges *r,Symbol left,Symbol right,Symbol value,
                         Theorem fit_left,Theorem fit_right,Theorem finite,Theorem gap,Symbol goal) {
  Symbol v=unary(r->norm,value);
  Theorem upper=finite_upper(r,left,value,fit_left,finite);
  Theorem lower=logic_and_left(fol_rewrite(fit_right,opened(r->contains,right,value)));
  Theorem violates=mixed_transitive(r,v,hi(r,left),lo(r,right),upper,gap,false);
  return logic_contradiction(violates,contrary_to(violates,lower),goal);
}

static Theorem empty_range(const Ranges *r,Symbol box,Symbol value) {
  Symbol empty=unary(r->empty,box),fit=term(r->contains,box,value),g=both(empty,fit);
  Theorem bounds=fol_rewrite(logic_extract(g,empty),opened(r->empty,box,box));
  Theorem observation=logic_extract(g,fit);
  Symbol v=unary(r->norm,value);
  Theorem upper=finite_upper(r,box,value,observation,logic_and_left(bounds));
  Theorem violates=mixed_transitive(r,v,hi(r,box),lo(r,box),upper,logic_and_right(bounds),false);
  Theorem lower=logic_and_left(fol_rewrite(observation,opened(r->contains,box,value)));
  return negative(violates,lower);
}

static Theorem contained_range(const Ranges *r,Symbol inner,Symbol outer,Symbol value) {
  Symbol sub=term(r->subset,inner,outer),fit=term(r->contains,inner,value),g=both(sub,fit);
  Symbol goal=term(r->contains,outer,value),v=unary(r->norm,value);
  Theorem cases=fol_rewrite(logic_extract(g,sub),opened(r->subset,inner,outer));
  ThmBody c=view(get_thm(cases)->y,boolean.Or);
  Symbol empty_guard=both(g,c.x),included_guard=both(g,c.y);
  Theorem empty=then(logic_extract(empty_guard,c.x),four_color_finitary_fact(r->s,"degree-range-empty-fits",inner,value));
  Theorem empty_fit=logic_extract(empty_guard,fit);
  Theorem impossible=logic_contradiction(empty_fit,contrary_to(empty_fit,empty),goal);

  Theorem included=logic_extract(included_guard,c.y),fitting=logic_extract(included_guard,fit);
  Theorem bounds=fol_rewrite(fitting,opened(r->contains,inner,value));
  Theorem lower=weak_transitive(r,lo(r,outer),lo(r,inner),v,logic_and_left(included),logic_and_left(bounds));
  Theorem upper_cases=logic_and_right(included);
  ThmBody c2=view(get_thm(upper_cases)->y,boolean.Or);
  Symbol outer_inf=both(included_guard,c2.x),finite_guard=both(included_guard,c2.y);
  Symbol upper_goal=term(r->lt,v,hi(r,outer));
  Theorem unlimited=logic_or_intro(logic_extract(outer_inf,c2.x),upper_goal,false);
  Theorem finite=logic_extract(finite_guard,c2.y);
  Theorem inner_upper=finite_upper(r,inner,value,logic_weaken(finite_guard,fitting),logic_and_left(finite));
  Theorem outer_upper=mixed_transitive(r,v,hi(r,inner),hi(r,outer),inner_upper,logic_and_right(finite),false);
  Theorem upper=logic_or_cases(upper_cases,unlimited,logic_or_intro(outer_upper,c2.x,true));
  Theorem included_fit=fol_rewrite_reverse(bool_implications_conjoin(lower,upper),opened(r->contains,outer,value));
  return logic_or_cases(cases,impossible,included_fit);
}

static Theorem disjoint_ranges(const Ranges *r,Symbol left,Symbol right,Symbol value) {
  Symbol apart=term(r->disjoint,left,right),lf=term(r->contains,left,value),rf=term(r->contains,right,value);
  Symbol fits=both(lf,rf),g=both(apart,fits);
  Theorem alternatives=fol_rewrite(logic_extract(g,apart),opened(r->disjoint,left,right));
  ThmBody groups=view(get_thm(alternatives)->y,boolean.Or);
  const Symbol boxes[]={left,right},claims[]={lf,rf};
  Theorem groups_proved[2];
  for(unsigned group=0;group<2;++group) {
    Symbol group_symbol=group?groups.y:groups.x,group_guard=both(g,group_symbol);
    ThmBody options=view(group_symbol,boolean.Or);
    const Symbol branch[]={options.x,options.y};
    Theorem proved[2];
    for(unsigned side=0;side<2;++side) {
      Symbol local=both(group_guard,branch[side]);
      Theorem premise=logic_extract(local,branch[side]);
      Theorem fit=logic_extract(local,claims[side]);
      if(group) {
        Theorem other_fit=logic_extract(local,claims[1-side]);
        proved[side]=separated(r,boxes[side],boxes[1-side],value,fit,other_fit,
          logic_and_left(premise),logic_and_right(premise),boolean.False);
      } else {
        Theorem empty=then(premise,four_color_finitary_fact(r->s,"degree-range-empty-fits",boxes[side],value));
        proved[side]=logic_contradiction(fit,contrary_to(fit,empty),boolean.False);
      }
    }
    groups_proved[group]=logic_or_cases(logic_extract(group_guard,group_symbol),proved[0],proved[1]);
  }
  Theorem contradiction=logic_or_cases(alternatives,groups_proved[0],groups_proved[1]);
  const Symbol atoms[]={apart,fits};
  Theorem curry=boolean_equation(imp(g,boolean.False),imp(apart,no(fits)),2,atoms);
  return proof_trans(proof_equation(contradiction),curry);
}

#include "degree-range-meet.inc"
#include "degree-range-universal.inc"
#include "degree-range-cut.inc"
#include "degree-range-containment.inc"

Theorem four_color_degree_successor_membership(DefinitionState *s,Symbol degree,Symbol endpoint) {
  Ranges r={.s=s,.norm=require_to_nat(s),.natural=require_natural(s),
    .lt=four_color_structure_require(s,SC_LT)};
  Symbol next=require_natural_successor(s);
  Symbol lower=unary(r.norm,degree),cut=unary(r.norm,endpoint),end=unary(next,endpoint);
  Theorem normal=proof_equation(proof_template_instantiate(cut_successor_normal(&r),X,endpoint));
  Theorem normalized_bound=proof_congruence(r.lt,proof_refl(lower),normal);
  return range_chain(normalized_bound,cut_successor_membership(&r,lower,cut,end,normal));
}

static Theorem prove_range_meet(const Ranges *r,Symbol left,Symbol right,bool cut) {
  DefinitionState *s=r->s;
  if(cut) (void)four_color_finitary_fact(s,"degree-range-meet-fits",X,Y);
  else {
    (void)named(r,"to-nat-identity",X,Y,true);
    (void)named(r,"to-nat-idempotent",X,Y,true);
    (void)named(r,"to-nat-closed",X,Y,true);
    (void)named(r,"ordinal-comparison",X,Y,false);
    (void)named(r,"membership-asymmetric",X,Y,false);
  }
  Symbol meet=four_color_parts_require(s,PT_MEET);
  FolOperator ops[]={{r->norm,0,1},{r->natural,0,1},{r->lt,0,2},{r->contains,0,2},
    {meet,0,2},{require_natural_successor(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(folds)/sizeof(*folds),ops);
  Theorem rule=cut?cut_coverage(r,left,right,Y):proof_equation(eq_introduce(range_meet_fits(r,meet,left,right,Y)));
  fol_operators_end(folds,sizeof(folds)/sizeof(*folds));
  return rule;
}

Theorem four_color_degree_range_theorem(DefinitionState *s,const char *name,Symbol target) {
  (void)target;
  Ranges r={s,require_to_nat(s),require_natural(s),four_color_structure_require(s,SC_LT),
    four_color_parts_require(s,PT_EMPTY),four_color_parts_require(s,PT_CONTAINS),
    four_color_parts_require(s,PT_SUBSET),four_color_parts_require(s,PT_DISJOINT)};
  fol_prove_unary(r.norm);
  fol_prove_unary(r.natural);
  if(!strcmp(name,"degree-range-empty-fits"))return empty_range(&r,X,Y);
  if(!strcmp(name,"degree-range-meet-universal"))return meet_universal(&r,X);
  if(!strcmp(name,"degree-range-cut-order"))return degree_range_cut_order(&r,target);
  if(!strcmp(name,"degree-range-strict-split"))return degree_range_strict_split(&r,target);
  bool floor_cut=!strcmp(name,"degree-range-cut-with-floor");
  if(floor_cut||!strcmp(name,"degree-range-cut-bounds")) {
    FolOperator ops[]={{r.norm,0,1},{r.lt,0,2},{r.contains,0,2},{require_natural_successor(s),0,1}};
    FolFold folds[sizeof(ops)/sizeof(*ops)];
    fol_operators_begin(folds,sizeof(folds)/sizeof(*folds),ops);
    if(floor_cut){
      Theorem range=cut_interval_with_floor(&r,unary(boolean.P1,X),Y,true,unary(boolean.P0,X));
      fol_operators_end(folds,sizeof(folds)/sizeof(*folds));
      return proof_equation(eq_introduce(range));
    }
    Theorem low=proof_equation(eq_introduce(cut_interval(&r,X,Y,true)));
    Theorem high=proof_equation(eq_introduce(cut_interval(&r,X,Y,false)));
    Theorem bounds=bool_implications_conjoin(logic_from_truth(boolean.True,low),logic_from_truth(boolean.True,high));
    bounds=logic_close(bounds);
    fol_operators_end(folds,sizeof(folds)/sizeof(*folds));
    return proof_equation(bounds);
  }
  Symbol left=unary(boolean.P0,X),right=unary(boolean.P1,X);
  if(!strcmp(name,"degree-range-subset-fits"))return contained_range(&r,left,right,Y);
  bool cut=!strcmp(name,"degree-range-cut-cover");
  if(cut||!strcmp(name,"degree-range-meet-fits"))return prove_range_meet(&r,left,right,cut);
  theory_require(!strcmp(name,"degree-range-disjoint-fits"),"unknown degree range theorem");
  return disjoint_ranges(&r,left,right,Y);
}
