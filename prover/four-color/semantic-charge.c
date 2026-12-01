/* Combine bounds at one observation. The count theorem supplies natural
 * multiplicities and integer order handles the signed allowances. */
#include <string.h>
#include "internal.h"
#include "semantic-charge.h"
#include "semantic-bounds.h"
#include "order-internal.h"
#include "structural-laws.h"
#include "bounded-rows.h"
#include "presentation-logic.h"
#include "definitions/cardinals.h"
#include "definitions/functions.h"
#include "definitions/four-color/semantic-bound.h"
#include "definitions/four-color/source-bound.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/part-map.h"
#include "definitions/four-color/quiz-support.h"
#include "definitions/four-color/scalar-count.h"
#include "definitions/four-color/structure.h"
#include "prover/arithmetic/linear.h"
#include "prover/core/lemma-store.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/sets/theorems.h"

typedef struct {
  DefinitionState *s;
  Symbol nat, norm, add, lt, int_add, int_le, int_lt;
  Symbol data_bound, charge, instance, allows, refines, upper, lower;
  Symbol targets, sources, length, count, fit;
} Charge;

static Symbol p0(Symbol a) { return unary(boolean.P0,a); }
static Symbol p1(Symbol a) { return unary(boolean.P1,a); }
static Symbol pair(Symbol a,Symbol b) { return term(boolean.Pair,a,b); }
static Symbol no(Symbol a) { return unary(boolean.Not,a); }

static Theorem chain(Theorem a,Theorem b) {
  ThmBody x=*get_thm(a),y=*get_thm(b);
  if(x.f!=y.out)a=proof_trans(a,fol_equal(x.f,y.out));
  return proof_trans(a,b);
}
static Theorem exact(Theorem truth) {
  truth=proof_equation(truth);ThmBody t=view(get_thm(truth)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(truth,equality_axioms.Eq,t.x,t.y));
}
static Theorem use(Theorem law,Theorem premise) {
  law=proof_equation(law);ThmBody t=view(get_thm(law)->f,boolean.Impl);
  return bool_implication_transitive(fol_align_conclusion(premise,t.x),
    proof_as_application(law,boolean.Impl,t.x,t.y));
}
static Theorem apply(Theorem law,Theorem premise) {
  return fol_apply_bounded(law,premise,NULL);
}
static Theorem under(Symbol guard,Theorem equality) {
  return logic_from_truth(guard,proof_equation(eq_introduce(equality)));
}
static Theorem named(const Charge *c,const char *name,Symbol a,Symbol b,bool arithmetic) {
  const DefinitionChallenge *q=arithmetic?arithmetic_challenge(name):set_theory_challenge(name);
  Theorem t=arithmetic?require_arithmetic_theorem(c->s,q):require_set_theory_theorem(c->s,q);
  t=chain(proof_equation(t),opened(definition_require(c->s,&q->recipe),X,Y));
  return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem sum_natural(const Charge *c,Symbol a,Symbol b,Theorem na,Theorem nb) {
  return logic_and_left(use(named(c,"natural-add-interval",a,b,true),bool_implications_conjoin(na,nb)));
}
static Theorem norm_natural(const Charge *c,Symbol raw,Symbol guard) {
  return fol_align_conclusion(logic_from_truth(guard,named(c,"to-nat-closed",raw,Y,true)),
    unary(c->nat,unary(c->norm,raw)));
}
static Theorem counted_natural(const Charge *c,Symbol list,Symbol obs,Symbol guard) {
  return logic_from_truth(guard,four_color_finitary_fact(c->s,"local-fit-count-natural",list,obs));
}
static Theorem normalize(const Charge *c,Symbol a,Theorem natural) {
  return use(named(c,"to-nat-identity",a,Y,true),natural);
}
/* Structure addition already clamps its second operand. Use a natural left
 * operand and remove only the right operand's normalization when it is typed. */
static Theorem sum_view(const Charge *c,Symbol a,Symbol b,Theorem na,Theorem nb) {
  Theorem sum=use(four_color_add_natural(c->s,a,b),na);
  if(!nb)return sum;
  Symbol body=term(c->int_add,ctx_lift(a),context.Bvar0);
  Theorem normalized=fol_object_congruence(normalize(c,b,nb),body);
  ThmBody from=view(get_thm(sum)->y,equality_axioms.Eq),to=view(get_thm(normalized)->y,equality_axioms.Eq);
  if(from.y!=to.x)normalized=fol_align_conclusion(normalized,eq_value(from.y,to.y));
  return logic_eq_transitive(sum,normalized);
}
static Theorem native_le(const Charge *c,Symbol a,Symbol b,Theorem na,Theorem nb) {
  Symbol guard=get_thm(na)->x;
  Theorem compare=under(guard,opened(c->lt,b,a));
  compare=logic_eq_transitive(compare,logic_eq_argument(sets.In,normalize(c,a,na),b,true));
  Theorem integer=use(named(c,"int-less-natural",b,a,true),bool_implications_conjoin(nb,na));
  compare=logic_eq_transitive(compare,logic_eq_symmetry(integer));
  compare=logic_eq_argument(boolean.Not,compare,boolean.False,false);
  return logic_eq_transitive(compare,under(guard,proof_symm(opened(c->int_le,a,b))));
}
static Theorem integer_bound(const Charge *c,Symbol a,Symbol b,Theorem na,Theorem nb,Theorem bound) {
  return fol_eq_rewrite_bounded(bound,native_le(c,a,b,na,nb),NULL);
}
static Theorem shifted(const Charge *c,Symbol a,Symbol b,Symbol shift,Theorem inequality) {
  Theorem law=integer_le_translate(c->s,a,b,shift);
  return fol_rewrite_reverse(inequality,law);
}

static Theorem rounded(const Charge *c,Symbol state,Symbol obs) {
  Theorem definition=opened(c->allows,state,obs);
  ThmBody allow=view(get_thm(definition)->f,boolean.And),conditions=view(allow.y,boolean.And);
  Theorem fit=exact(four_color_finitary_fact(c->s,"part-fit-rows",p0(state),obs));
  Theorem semantic=proof_congruence(boolean.And,proof_refl(allow.x),
    proof_congruence(boolean.And,fit,proof_refl(conditions.y)));
  semantic=chain(definition,semantic);
  return chain(semantic,proof_symm(logic_round_result(semantic)));
}

static Theorem state_at(Symbol op,Symbol first,Symbol data,Symbol obs,
                        Theorem bound,Theorem allowed,Theorem state_round) {
  Theorem law=fol_rewrite(bound,opened(op,first,data));
  law=fol_all_eliminate(law,obs);
  Symbol expects=view(get_thm(law)->y,boolean.Impl).x;
  Theorem direct=fol_match(get_thm(allowed)->y,expects);
  if(!direct)allowed=fol_rewrite(allowed,state_round);
  return apply(law,allowed);
}

static Theorem inst_round(Theorem definition,Theorem guard_round) {
  ThmBody meaning=view(get_thm(definition)->f,boolean.Impl);
  Theorem choose=proof_congruence(boolean.Impl,guard_round,logic_proposition(meaning.y));
  choose=chain(choose,proof_symm(ite_round_boolean(boolean.Impl,meaning.x,meaning.y)));
  choose=chain(choose,proof_congruence(conditional.Ite,proof_symm(definition),
    proof_refl(pair(boolean.True,boolean.False))));
  return chain(definition,choose);
}

static Theorem equal_sum_compare(const Charge *c,Symbol a,Symbol b,Theorem left,Theorem right,
                                 Theorem na,Theorem nb) {
  ThmBody ra=view(get_thm(right)->y,equality_axioms.Eq);
  Theorem change_left=fol_object_congruence(left,term(c->lt,ctx_lift(ra.x),context.Bvar0));
  Theorem change_right=fol_object_congruence(right,term(c->lt,context.Bvar0,ctx_lift(a)));
  Theorem transform=logic_eq_transitive(change_left,change_right);
  transform=logic_eq_argument(boolean.Not,transform,boolean.False,false);
  return logic_eq_transitive(transform,native_le(c,a,b,na,nb));
}

static Theorem arithmetic_bounds(const Charge *c,Symbol data,Symbol node,Symbol obs,
                                  Theorem allowed,Theorem assumptions,bool upper_only) {
  Symbol g=get_thm(allowed)->x,state=p0(node),limit=p1(node),pos=p0(limit),neg=p1(limit);
  Symbol ts=unary(c->targets,data),ss=unary(c->sources,data),round_pos=unary(c->norm,pos),round_neg=unary(c->norm,neg);
  Symbol tc=term(c->count,unary(c->length,ts),pair(ts,obs)),sc=term(c->count,unary(c->length,ss),pair(ss,obs));
  Symbol raw_up=upper_only?Y:p0(Y),raw_low=upper_only?boolean.False:p1(Y);
  Symbol up=unary(c->norm,raw_up),low=upper_only?boolean.False:unary(c->norm,raw_low);
  Theorem count_t=counted_natural(c,ts,obs,g),count_s=counted_natural(c,ss,obs,g);
  Theorem nat_up=norm_natural(c,raw_up,g),nat_low=upper_only?logic_from_truth(g,named(c,"nat-zero",X,Y,false)):
    norm_natural(c,raw_low,g);
  Theorem nat_pos=norm_natural(c,pos,g),nat_neg=norm_natural(c,neg,g);
  Theorem allowed_round=rounded(c,state,obs);
  Theorem upper=state_at(c->upper,state,pair(ts,raw_up),obs,logic_and_left(assumptions),allowed,allowed_round);
  upper=integer_bound(c,tc,up,count_t,nat_up,upper);
  Theorem lower,calculation;
  if(upper_only) {
    Theorem zero_lt=opened(c->lt,sc,boolean.False);
    Theorem norm_zero=exact(logic_close(normalize(c,boolean.False,
      logic_from_truth(boolean.True,named(c,"nat-zero",X,Y,false)))));
    zero_lt=chain(zero_lt,proof_congruence(sets.In,proof_refl(sc),norm_zero));
    zero_lt=chain(zero_lt,set_empty(sc));
    Theorem le=chain(proof_diagonal_congruence(boolean.Not,zero_lt),bool_evaluate(no(boolean.False)));
    lower=integer_bound(c,boolean.False,sc,nat_low,count_s,logic_from_truth(g,proof_symm(le)));
    calculation=logic_and_right(assumptions);
  } else {
    Theorem rest=logic_and_right(assumptions);
    lower=state_at(c->lower,state,pair(ss,raw_low),obs,logic_and_left(rest),allowed,allowed_round);
    lower=integer_bound(c,low,sc,nat_low,count_s,lower);
    calculation=logic_and_right(rest);
  }

  Symbol a=term(c->int_add,tc,round_neg),b=term(c->int_add,up,round_neg);
  Symbol d=term(c->int_add,sc,round_pos),middle=term(c->int_add,low,round_pos);
  Theorem bound_left=shifted(c,tc,up,round_neg,upper),bound_right=shifted(c,low,sc,round_pos,lower);
  Theorem b_nat=sum_natural(c,up,round_neg,nat_up,nat_neg);
  Theorem c_nat=sum_natural(c,low,round_pos,nat_low,nat_pos);
  Theorem arithmetic_right;
  if(upper_only) {
    /* The scalar premise's right endpoint is the normalized positive allowance. */
    Theorem integer=use(named(c,"int-natural",round_pos,Y,true),nat_pos);
    Theorem normal=use(named(c,"to-int-identity",round_pos,Y,true),integer);
    Theorem zero=under(g,exact(named(c,"int-add-zero-left",round_pos,Y,true)));
    arithmetic_right=logic_eq_symmetry(logic_eq_transitive(zero,normal));
  } else arithmetic_right=sum_view(c,low,pos,nat_low,0);
  Theorem arithmetic_left=sum_view(c,up,neg,nat_up,0);
  Theorem arithmetic=equal_sum_compare(c,b,middle,arithmetic_left,arithmetic_right,b_nat,c_nat);
  calculation=fol_eq_rewrite_bounded(calculation,arithmetic,NULL);
  const Symbol ends[]={a,b,middle,d};
  const Theorem pieces[]={fol_align_conclusion(bound_left,term(c->int_le,a,b)),
    fol_align_conclusion(calculation,term(c->int_le,b,middle)),fol_align_conclusion(bound_right,term(c->int_le,middle,d))};
  Theorem total=integer_le_chain_many(c->s,3,ends,pieces);
  Theorem t_sum=sum_view(c,tc,round_neg,count_t,nat_neg),s_sum=sum_view(c,sc,round_pos,count_s,nat_pos);
  Theorem a_nat=sum_natural(c,tc,round_neg,count_t,nat_neg),d_nat=sum_natural(c,sc,round_pos,count_s,nat_pos);
  return fol_eq_rewrite_bounded(total,logic_eq_symmetry(equal_sum_compare(c,a,d,t_sum,s_sum,a_nat,d_nat)),NULL);
}

static Theorem charge_at(const Charge *c,Symbol data,Symbol node,Symbol obs,Theorem bound,Theorem allowed) {
  Theorem d=opened(c->data_bound,data,node);
  ThmBody actual=view(get_thm(d)->f,c->charge);
  bound=fol_rewrite(bound,d);
  Theorem quantified=fol_rewrite(bound,opened(c->charge,actual.x,actual.y));
  Theorem instance=fol_all_eliminate(quantified,obs);
  Symbol guard=get_thm(bound)->x;
  instance=apply(instance,logic_from_truth(guard,proof_refl(boolean.True)));
  Theorem opened_instance=opened(c->instance,actual.x,pair(actual.y,obs));
  Theorem state_round=rounded(c,p0(node),obs);
  if(!fol_match(get_thm(instance)->y,get_thm(opened_instance)->out))
    instance=fol_rewrite_reverse(instance,inst_round(opened_instance,state_round));
  instance=fol_rewrite(instance,opened_instance);
  if(!fol_match(get_thm(allowed)->y,view(get_thm(instance)->y,boolean.Impl).x))
    allowed=fol_rewrite_reverse(allowed,state_round);
  return apply(instance,allowed);
}

#include "semantic-count-compose.inc"
#include "semantic-charge-closure.inc"
#include "semantic-mixed-charge.inc"
#include "semantic-source-subtable.inc"
#include "semantic-guarded.inc"
#include "semantic-source-bound.inc"
#include "native-scalar-bounds.inc"
#include "native-count-close.inc"
#include "native-miss-count.inc"

static Theorem prove_charge(const Charge *c,Symbol formula,const char *name) {
  bool refine=!strcmp(name,"semantic-charge-refine"),upper_only=!strcmp(name,"semantic-charge-upper-only");
  ThmBody rule=view(formula,boolean.Impl),target=view(rule.y,c->data_bound);
  Symbol data=target.x,node=target.y;
  Theorem data_bound=opened(c->data_bound,data,node);
  ThmBody charge=view(get_thm(data_bound)->f,c->charge);
  Theorem bound=opened(c->charge,charge.x,charge.y);
  Symbol all=get_thm(bound)->f,obs=fol_witness(all,false);
  Theorem instance=opened(c->instance,charge.x,pair(charge.y,obs));
  ThmBody point=view(get_thm(instance)->f,boolean.Impl);
  Symbol local=both(rule.x,point.x);
  Theorem assumptions=logic_extract(local,rule.x),allowed=logic_extract(local,point.x),result;
  LocalBoundPoint bound_point={p0(node),p1(node),obs,data,false};
  if(refine) {
    Symbol old=p1(X),next=p0(node),previous=pair(old,p1(node));
    Theorem previous_allowed=state_at(c->refines,old,next,obs,logic_and_left(assumptions),allowed,rounded(c,next,obs));
    result=charge_at(c,data,previous,obs,logic_and_right(assumptions),previous_allowed);
  } else if(!strcmp(name,"semantic-charge-empty"))result=empty_state(c,p0(node),obs,allowed,assumptions,point.y);
  else if(!strcmp(name,"semantic-charge-excluded"))result=excluded_state(c,p0(node),obs,allowed,assumptions,point.y);
  else if(!strcmp(name,"semantic-charge-coordinate"))result=coordinate_bound(c,bound_point,allowed,assumptions);
  else if(!strcmp(name,"semantic-charge-skip-excluded"))result=skip_excluded_charge(c,data,node,obs,allowed,assumptions);
  else if(!strcmp(name,"semantic-charge-split"))result=split_bound(c,bound_point,allowed,assumptions);
  else if(!strcmp(name,"semantic-charge-mixed"))result=mixed_charge(c,data,node,obs,allowed,assumptions);
  else result=arithmetic_bounds(c,data,node,obs,allowed,assumptions,upper_only);
  result=fol_align_conclusion(result,point.y);
  result=intro_instance(all,obs,instance,rounded(c,p0(node),obs),result);
  result=fol_rewrite_reverse(result,bound);
  return fol_rewrite_reverse(result,data_bound);
}

bool four_color_semantic_charge_available(const char *name) {
  return upper_branch_rule(name)||!strcmp(name,"semantic-source-root")||!strcmp(name,"semantic-source-map")||
    !strcmp(name,"semantic-charge-refine")||!strcmp(name,"semantic-charge-arithmetic")||
    !strcmp(name,"semantic-charge-upper-only")||!strcmp(name,"semantic-charge-empty")||
    !strcmp(name,"semantic-charge-excluded")||!strcmp(name,"semantic-root")||
    !strcmp(name,"semantic-guarded-root")||!strcmp(name,"semantic-map-root")||!strcmp(name,"guarded-match-boxes-avoid")||
    !strcmp(name,"semantic-charge-coordinate")||!strcmp(name,"semantic-charge-skip-excluded")||!strcmp(name,"semantic-charge-split")||
    !strcmp(name,"semantic-charge-mixed")||
    !strcmp(name,"semantic-count-upper")||!strcmp(name,"semantic-count-drop-separated")||count_composition(name)||source_subtable_rule(name);
}

Theorem four_color_semantic_charge(DefinitionState *s,const char *name,Symbol target) {
  ScratchMark mark=theory_scratch_mark();
  Charge c={s,require_natural(s),require_to_nat(s),four_color_structure_require(s,SC_ADD),
    four_color_structure_require(s,SC_LT),require_integer_add(s),require_integer_le(s),require_integer_less(s),
    require_local_data_bound(s),require_local_charge_bound(s),require_local_charge_instance(s),
    require_local_state_allows(s),require_local_state_refines(s),require_local_count_upper(s),require_local_count_lower(s),
    four_color_local_bound_require(s,LB_TARGETS),four_color_local_bound_require(s,LB_SOURCES),
    require_list_length(s),four_color_local_bound_require(s,LB_FIT_COUNT),four_color_parts_require(s,PT_FIT)};
  if(!strcmp(name,"semantic-guarded-root")||!strcmp(name,"semantic-map-root")||!strcmp(name,"guarded-match-boxes-avoid"))
    return theory_scratch_return(mark,guarded_semantics(&c,name,target));
  if(!strcmp(name,"semantic-source-root"))
    return theory_scratch_return(mark,source_root(&c,target));
  if(!strcmp(name,"semantic-source-map"))
    return theory_scratch_return(mark,source_map(&c,target));
  bool upper_branch=upper_branch_rule(name);
  bool subtable=source_subtable_rule(name);
  bool subtable_empty=!strcmp(name,"source-subtable-empty");
  bool subtable_sum=subtable&&!subtable_empty&&strcmp(name,"source-subtable-identity");
  if(!subtable)(void)four_color_finitary_fact(s,"part-fit-rows",X,Y);
  bool compose=count_composition(name);
  bool root=!strcmp(name,"semantic-root"),empty=!strcmp(name,"semantic-charge-empty")||!strcmp(name,"semantic-upper-empty"),
    excluded=!strcmp(name,"semantic-charge-excluded")||!strcmp(name,"semantic-upper-impossible"),drop=!strcmp(name,"semantic-count-drop");
  bool split=!strcmp(name,"semantic-charge-split")||!strcmp(name,"semantic-upper-split"),mixed=!strcmp(name,"semantic-charge-mixed");
  bool count_upper=!strcmp(name,"semantic-count-upper"),fused=!strcmp(name,"semantic-count-drop-separated");
  if(count_upper||fused) {
    if(count_upper) {
      (void)four_color_finitary_fact(s,"semantic-upper-default",X,Y);
    } else {
      (void)four_color_finitary_fact(s,"semantic-count-drop",X,Y);
      (void)four_color_finitary_fact(s,"semantic-upper-disjoint",X,Y);
    }
    FolOperator ops[]={{c.length,0,1},{c.upper,0,2},{require_local_count_equivalent(s),0,2},
      {c.allows,0,2},{c.lt,0,2},{c.count,0,2},{c.norm,0,1},{c.fit,0,2}};
    FolFold folds[sizeof(ops)/sizeof(*ops)];
    fol_operators_begin(folds,sizeof(folds)/sizeof(*folds),ops);
    Theorem result=derived_count(&c,get_thm(opened(target,X,Y))->f,name);
    fol_operators_end(folds,sizeof(folds)/sizeof(*folds));
    return theory_scratch_return(mark,result);
  }
  bool arithmetic=mixed||subtable_sum||!strcmp(name,"semantic-charge-arithmetic")||!strcmp(name,"semantic-charge-upper-only")||
    (compose&&strncmp(name,"semantic-count-",15));
  if(arithmetic) {
    (void)four_color_finitary_fact(s,"local-fit-count-natural",X,Y);
    (void)four_color_add_natural(s,X,Y);
    const char *dependencies[]={"to-nat-identity","to-nat-closed","int-less-natural","natural-add-interval",
      "int-natural","to-int-identity","int-add-zero-left"};
    for(size_t i=0;i<sizeof(dependencies)/sizeof(*dependencies);++i)
      (void)named(&c,dependencies[i],X,Y,true);
    (void)named(&c,"nat-zero",X,Y,false);
  }
  if(!strcmp(name,"semantic-upper-weaken")) {
    (void)four_color_finitary_fact(s,"local-fit-count-natural",X,Y);
    (void)named(&c,"to-nat-identity",X,Y,true);
    (void)named(&c,"to-nat-closed",X,Y,true);
    (void)named(&c,"int-less-natural",X,Y,true);
    (void)named(&c,"int-not-less-transitive",X,Y,true);
  }
  if(excluded||drop) {
    (void)four_color_finitary_fact(s,"local-fit-count-natural",X,Y);
    (void)named(&c,"to-nat-identity",X,Y,true);
    (void)named(&c,"nat-zero",X,Y,false);
    (void)named(&c,"ordinal-zero-order",X,Y,false);
  }
  if(compose||subtable_sum) {
    (void)four_color_finitary_fact(s,"local-fit-count-concat",X,Y);
    (void)list_equation(s,"list-cons-concat",X,Y);
    (void)list_equation(s,"list-concat-empty-left",X,Y);
    (void)list_equation(s,"list-cons-normalized",X,Y);
  }
  if(subtable_empty)(void)four_color_finitary_fact(s,"local-fit-count-empty",X,Y);
  if(root) {
    (void)four_color_finitary_fact(s,"part-fit-same-box",X,Y);
    (void)four_color_finitary_fact(s,"local-fit-count-empty",X,Y);
    (void)named(&c,"to-nat-idempotent",X,Y,true);
  }
  if(empty) {
    (void)four_color_finitary_fact(s,"part-fit-present",X,Y);
    (void)four_color_finitary_fact(s,"degree-range-empty-fits",X,Y);
  }
  if(excluded) {
    (void)four_color_finitary_fact(s,"semantic-upper-excluded",X,Y);
    (void)four_color_finitary_fact(s,"semantic-lower-contained",X,Y);
  }
  if(!strcmp(name,"semantic-charge-skip-excluded")) {
    (void)four_color_finitary_fact(s,"semantic-count-identity",X,Y);
    (void)four_color_finitary_fact(s,"semantic-count-drop",X,Y);
  }
  if(split) {
    (void)four_color_finitary_fact(s,"part-fit-meet-both",X,Y);
    (void)four_color_finitary_fact(s,"part-fit-meet-shape",X,Y);
    (void)four_color_finitary_fact(s,"local-fit-count-cons",X,Y);
  }
  if(mixed) {
    (void)four_color_finitary_fact(s,"semantic-upper-default",X,Y);
    (void)list_truth(s,"list-length-natural",X,Y);
    (void)arithmetic_natural_difference_bounds(s,X,Y);
    (void)arithmetic_difference_restore(s,X,Y);
    (void)four_color_subtract_sum(s,X,Y);
  }
  FolOperator base[]={{c.nat,0,1},{c.norm,0,1},{c.add,0,2},{c.lt,0,2},{c.int_add,0,2},
    {c.int_le,0,2},{c.int_lt,0,2},{c.data_bound,0,2},{c.charge,0,2},{c.instance,0,2},
    {c.allows,0,2},{c.refines,0,2},{c.upper,0,2},{c.lower,0,2},{c.targets,0,1},{c.sources,0,1},
    {c.length,0,1},{c.count,0,2},{c.fit,0,2},{require_local_count_equivalent(s),0,2},
    {require_list_cons(s),0,2},{require_list_concat(s),0,2},{require_local_box_cover(s),0,2},
    {four_color_structure_require(s,SC_AT),0,2},{require_natural_successor(s),0,1},
    {four_color_local_bound_require(s,LB_CONCLUSION),0,1},{four_color_local_bound_require(s,LB_INSTANCE),0,2},
    {four_color_discharge_require(s,DR_BOX),0,1},{four_color_local_bound_require(s,LB_BOX_EQ),0,2}};
  FolOperator ops[sizeof(base)/sizeof(*base)+7];
  memcpy(ops,base,sizeof(base));
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  size_t nf=sizeof(base)/sizeof(*base);
  if(split) {
    ops[nf++]=(FolOperator){four_color_local_bound_require(s,LB_MEET),0,2};
    ops[nf++]=(FolOperator){require_local_pattern_count(s),0,2};
  }
  if(mixed) {
    ops[nf++]=(FolOperator){require_local_mixed_count_upper(s),0,2};
    ops[nf++]=(FolOperator){require_local_mixed_pattern_count(s),0,2};
    ops[nf++]=(FolOperator){require_local_pattern_miss_count(s),0,2};
    ops[nf++]=(FolOperator){require_local_pattern_count_below(s),0,2};
    ops[nf++]=(FolOperator){require_pattern_count_upper(s),0,2};
    ops[nf++]=(FolOperator){require_integer_sub(s),0,2};
    ops[nf++]=(FolOperator){four_color_structure_require(s,SC_SUB),0,2};
  }
  if(subtable) {
    ops[nf++]=(FolOperator){require_local_pattern_count_below(s),0,2};
    ops[nf++]=(FolOperator){require_pattern_count_upper(s),0,2};
  }
  fol_operators_begin(folds,nf,ops);
  Symbol formula=get_thm(opened(target,X,Y))->f;
  Theorem result=subtable?source_subtable(&c,name,formula):compose?prove_count_composition(&c,formula,name):
    root?root_closure(&c,formula):upper_branch?prove_upper_branch(&c,formula,name):prove_charge(&c,formula,name);
  fol_operators_end(folds,nf);
  return theory_scratch_return(mark,result);
}
