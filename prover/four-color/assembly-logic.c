#include <string.h>
#include "internal.h"
#include "degree-ranges.h"
#include "definitions/four-color/assembly.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/hubcap-assembly.h"
#include "definitions/four-color/presentation-root.h"
#include "definitions/four-color/structure.h"
#include "prover/arithmetic/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/cardinals.h"

typedef struct {
  DefinitionState *s;
  Symbol interval, outside, excluded, valid_hub, all, none, positive;
  Symbol nat, less, next, minimal, darts, orbit, card, charge, int_le;
} Assembly;

static Symbol neg(Symbol p) { return unary(boolean.Not,p); }
static Symbol either(Symbol a,Symbol b) { return term(boolean.Or,a,b); }

static ThmBody universal_row(Symbol all,Symbol witness) {
  return view(get_thm(fol_evaluate(witness,fol_body(all,false)))->f,boolean.Impl);
}

static Theorem at(Theorem given,Theorem definition,Symbol witness) {
  return fol_all_eliminate(fol_rewrite(given,definition),witness);
}

static Theorem unconditionally_at(Theorem given,Theorem definition,Symbol witness) {
  Theorem row=at(given,definition,witness);
  ThmBody h=*get_thm(row);
  ThmBody implication=view(h.y,boolean.Impl);
  return fol_rewrite(row,bool_implies_true(implication.y));
}

static Theorem universal(Theorem definition,Theorem row) {
  Symbol all=get_thm(definition)->f;
  return fol_rewrite_reverse(fol_all_intro(all,row),definition);
}

static Theorem universal_true_row(Theorem definition,Theorem point) {
  return universal(definition,fol_rewrite_reverse(point,bool_implies_true(get_thm(point)->y)));
}

static Theorem deny(Theorem positive,Theorem negative,Symbol guard,Symbol premise) {
  Theorem impossible=logic_contradiction(positive,fol_align_conclusion(negative,neg(get_thm(positive)->y)),
    boolean.False);
  Theorem curried=proof_equation(logic_curry(impossible));
  Symbol denied=neg(premise),formula=term(boolean.Impl,guard,denied);
  const Symbol atoms[]={guard,premise};
  Theorem result=proof_trans(curried,boolean_equation(get_thm(curried)->f,formula,2,atoms));
  return proof_as_application(result,boolean.Impl,guard,denied);
}

static Theorem empty_interval(const Assembly *a) {
  Theorem definition=opened(a->interval,X,X);
  Symbol all=get_thm(definition)->f,w=fol_witness(all,false);
  ThmBody row=view(universal_row(all,w).y,boolean.Impl);
  Theorem given=logic_assume(row.x);
  Theorem impossible=logic_contradiction(logic_and_right(given),logic_and_left(given),row.y);
  return logic_close(universal_true_row(definition,logic_curry(logic_weaken(both(boolean.True,row.x),impossible))));
}

/* The degree parameter occurs in the hub predicate through toNat. This
 * transports the arity equality while preserving the map and live dart. */
static Theorem excluded_at_equal_degree(const Assembly *a,Symbol d,Symbol e,
                                        Theorem excluded,Theorem same) {
  Symbol g=get_thm(excluded)->x;
  Theorem definition=opened(a->excluded,d,d);
  Symbol all=get_thm(definition)->f,w=fol_witness(all,false);
  ThmBody row=universal_row(all,w);
  Symbol live=view(row.y,boolean.Not).x,h=both(g,live);
  Theorem facts=fol_rewrite(logic_extract(h,live),opened(a->valid_hub,d,w));
  Theorem tail=logic_and_right(facts),arity_charge=logic_and_right(tail);
  Theorem arity=logic_and_left(arity_charge);
  ThmBody match=view(get_thm(arity)->y,equality_axioms.Eq);
  Theorem other_arity=logic_eq_transitive(arity,fol_align_conclusion(logic_weaken(h,same),
    eq_value(match.y,unary(a->nat,e))));
  Theorem other=bool_implications_conjoin(logic_and_left(facts),bool_implications_conjoin(logic_and_left(tail),
    bool_implications_conjoin(other_arity,logic_and_right(arity_charge))));
  Theorem valid=opened(a->valid_hub,e,w);
  other=fol_rewrite_reverse(fol_align_conclusion(other,get_thm(valid)->f),valid);
  Theorem denied=unconditionally_at(logic_weaken(h,excluded),opened(a->excluded,e,e),w);
  return universal_true_row(definition,deny(other,denied,g,live));
}

static Theorem extend_interval(const Assembly *a,ThmBody goal) {
  Symbol high=unary(a->next,Y);
  Theorem definition=opened(a->interval,X,high);
  Symbol all=get_thm(definition)->f,w=fol_witness(all,false);
  ThmBody row=view(universal_row(all,w).y,boolean.Impl);
  Symbol g=both(goal.x,row.x);
  Theorem tests=logic_assume(g),given=logic_and_left(tests),inside=logic_and_right(tests);
  Theorem successor=four_color_degree_successor_membership(a->s,w,Y);
  Theorem cases=fol_rewrite(logic_and_right(inside),successor);
  ThmBody options=view(get_thm(cases)->y,boolean.Or);
  Symbol before=both(g,options.x),endpoint=both(g,options.y);
  Theorem old=at(logic_weaken(before,logic_and_left(given)),opened(a->interval,X,Y),w);
  Theorem old_bounds=bool_implications_conjoin(logic_weaken(before,logic_and_left(inside)),
    logic_extract(before,options.x));
  old=fol_apply_bounded(fol_rewrite(old,bool_implies_true(view(get_thm(old)->y,boolean.Impl).y)),old_bounds,NULL);
  Theorem last=excluded_at_equal_degree(a,w,Y,logic_weaken(endpoint,logic_and_right(given)),
    logic_extract(endpoint,options.y));
  Theorem point=logic_or_cases(cases,fol_align_conclusion(old,row.y),fol_align_conclusion(last,row.y));
  return universal_true_row(definition,logic_curry(point));
}

static Theorem cover_degrees(const Assembly *a,ThmBody goal) {
  Theorem definition=opened(a->all,X,Y);
  Symbol all=get_thm(definition)->f,w=fol_witness(all,false),degree=unary(a->nat,w);
  Symbol lo=term(a->less,degree,unary(a->nat,X)),hi=term(a->less,degree,unary(a->nat,Y));
  Symbol outside=either(lo,neg(hi)),inside=both(neg(lo),hi);
  const Symbol atoms[]={lo,hi};
  Theorem cases=logic_from_truth(goal.x,boolean_tautology(either(outside,inside),2,atoms));
  Symbol out_guard=both(goal.x,outside),in_guard=both(goal.x,inside);
  Theorem out=unconditionally_at(logic_weaken(out_guard,logic_and_left(logic_assume(goal.x))),
    opened(a->outside,X,Y),w);
  Theorem in=unconditionally_at(logic_weaken(in_guard,logic_and_right(logic_assume(goal.x))),
    opened(a->interval,X,Y),w);
  out=fol_apply_bounded(out,logic_extract(out_guard,outside),NULL);
  in=fol_apply_bounded(in,logic_extract(in_guard,inside),NULL);
  return universal_true_row(definition,logic_or_cases(cases,out,fol_align_conclusion(in,get_thm(out)->y)));
}

static Theorem eliminate_positive(const Assembly *a,ThmBody goal,Theorem nat_identity) {
  Theorem definition=opened(a->none,X,Y);
  Symbol all=get_thm(definition)->f,map=fol_witness(all,false);
  ThmBody row=universal_row(all,map);
  Symbol minimal=view(row.y,boolean.Not).x,g=both(goal.x,minimal);
  Theorem given=logic_extract(g,goal.x);
  Theorem exists=at(logic_and_left(given),opened(a->positive,X,Y),map);
  exists=fol_apply_bounded(exists,logic_extract(g,minimal),NULL);
  Symbol dart=fol_witness(get_thm(exists)->y,true);
  Theorem positive=fol_exists_eliminate(exists);
  Symbol face=term(a->orbit,map,dart),degree=unary(a->card,face);
  Theorem natural=logic_from_truth(g,cardinal_truth(a->s,"nat-cardinality-natural",face,Y));
  Theorem identity=proof_equation(proof_template_instantiate(nat_identity,degree,Y));
  Theorem normal=fol_apply_bounded(logic_from_truth(g,identity),natural,NULL);
  Symbol hub=term(boolean.Pair,map,dart);
  Theorem valid=opened(a->valid_hub,degree,hub);
  Theorem facts=bool_implications_conjoin(logic_extract(g,minimal),bool_implications_conjoin(logic_and_left(positive),
    bool_implications_conjoin(logic_eq_symmetry(normal),logic_and_right(positive))));
  facts=fol_rewrite_reverse(fol_align_conclusion(facts,get_thm(valid)->f),valid);
  Theorem excluded=unconditionally_at(logic_and_right(given),opened(a->all,X,Y),degree);
  Theorem denied=unconditionally_at(fol_align_conclusion(excluded,unary(a->excluded,degree)),
    opened(a->excluded,degree,degree),hub);
  return universal_true_row(definition,deny(facts,denied,goal.x,minimal));
}

Theorem four_color_assembly_law(DefinitionState *s,const char *name,Symbol target) {
  Assembly a={.s=s,.interval=require_excluded_degree_interval(s),.outside=require_excluded_degree_outside(s),
    .excluded=four_color_presentation_root_require(s,PR_EXCLUDED_ARITY),
    .valid_hub=four_color_presentation_root_require(s,PS_VALID),.all=require_all_degrees_excluded(s),
    .none=require_no_minimal_map(s),.positive=require_minimal_positive_charge(s),
    .nat=require_to_nat(s),.less=four_color_structure_require(s,SC_LT),.next=require_natural_successor(s),
    .minimal=require_map_minimal_counterexample(s),.darts=require_map_darts(s),.orbit=require_map_face_orbit(s),
    .card=require_nat_cardinality(s),.charge=require_map_discharge_charge(s),.int_le=require_integer_le(s)};
  bool empty=!strcmp(name,"excluded-degree-interval-empty"),step=!strcmp(name,"excluded-degree-interval-step"),
    cover=!strcmp(name,"excluded-degree-cover"),eliminate=!strcmp(name,"excluded-degree-eliminate");
  theory_require(empty||step||cover||eliminate,"unknown final assembly law");
  Theorem identity=0;
  if(eliminate){
    const DefinitionChallenge *c=arithmetic_challenge("to-nat-identity");
    identity=proof_equation(require_arithmetic_theorem(s,c));
    identity=proof_trans(identity,opened(definition_require(s,&c->recipe),X,Y));
    (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
  }
  FolOperator operators[]={{a.interval,0,2},{a.outside,0,2},{a.excluded,0,1},{a.valid_hub,0,2},
    {a.all,0,0},{a.none,0,0},{a.positive,0,0},{a.nat,0,1},{a.less,0,2},{a.next,0,1},
    {a.minimal,0,1},{a.darts,0,1},{a.orbit,0,2},{a.card,0,1},{a.charge,0,2},{a.int_le,0,2}};
  FolFold folds[sizeof operators/sizeof *operators];
  fol_operators_begin(folds,sizeof folds/sizeof *folds,operators);
  Theorem result;
  if(empty) result=empty_interval(&a);
  else {
    ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
    result=step?extend_interval(&a,goal):cover?cover_degrees(&a,goal):eliminate_positive(&a,goal,identity);
  }
  fol_operators_end(folds,sizeof folds/sizeof *folds);
  return result;
}
