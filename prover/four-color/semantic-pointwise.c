/* A singleton charge contribution follows from a fit or non-fit proof at
 * the common observation. The arithmetic thereafter only compares 0 or 1. */
#include <string.h>
#include "internal.h"
#include "bounded-rows.h"
#include "semantic-pointwise.h"
#include "part-fit.h"
#include "order-internal.h"
#include "structural-laws.h"
#include "definitions/four-color/semantic-bound.h"
#include "definitions/four-color/scalar-count.h"
#include "definitions/four-color/structure.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/sets/theorems.h"

typedef struct {
  DefinitionState *s;
  Symbol len,nat,norm,lt,next,at,read,fit,below,apart,allows,upper,lower,count,row;
} Pointwise;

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
  truth=proof_equation(truth);ThmBody e=view(get_thm(truth)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(truth,equality_axioms.Eq,e.x,e.y));
}
static Theorem use(Theorem law,Theorem fact) {
  law=proof_equation(law);ThmBody rule=view(get_thm(law)->f,boolean.Impl);
  return bool_implication_transitive(fol_align_conclusion(fact,rule.x),
    proof_as_application(law,boolean.Impl,rule.x,rule.y));
}
static Theorem apply(Theorem rule,Theorem fact) {
  return logic_apply(rule,fol_align_conclusion(fact,view(get_thm(rule)->y,boolean.Impl).x));
}
static Theorem under(Symbol g,Theorem equation) {
  return logic_from_truth(g,proof_equation(eq_introduce(equation)));
}
static Theorem named(const Pointwise *p,const char *name,Symbol a,Symbol b,bool arithmetic) {
  const DefinitionChallenge *c=arithmetic?arithmetic_challenge(name):set_theory_challenge(name);
  Theorem theorem=arithmetic?require_arithmetic_theorem(p->s,c):require_set_theory_theorem(p->s,c);
  theorem=chain(proof_equation(theorem),opened(definition_require(p->s,&c->recipe),X,Y));
  return proof_equation(proof_template_instantiate(theorem,a,b));
}
static Theorem normalize(const Pointwise *p,Symbol value,Theorem natural) {
  return use(named(p,"to-nat-identity",value,Y,true),natural);
}
static Theorem fit_meaning(const Pointwise *p,Symbol box,Symbol obs) {
  return exact(four_color_finitary_fact(p->s,"part-fit-rows",box,obs));
}
static Theorem fit_round(const Pointwise *p,Symbol box,Symbol obs) {
  Theorem meaning=fit_meaning(p,box,obs);
  return chain(meaning,proof_symm(logic_round_result(meaning)));
}
static Theorem allow_fields(const Pointwise *p,Symbol state,Symbol obs,Theorem allowed) {
  Symbol claim=term(p->allows,state,obs);
  Theorem def=opened(p->allows,state,obs);
  if(get_thm(allowed)->y!=claim) {
    Theorem same=fol_match(get_thm(allowed)->y,claim);
    if(same)allowed=logic_rewrite(allowed,same);
    else {
      ThmBody conditions=view(get_thm(def)->f,boolean.And);
      ThmBody inner=view(conditions.y,boolean.And);
      Theorem semantic=proof_congruence(boolean.And,proof_refl(conditions.x),
        proof_congruence(boolean.And,fit_meaning(p,p0(state),obs),proof_refl(inner.y)));
      semantic=chain(def,semantic);
      Theorem round=chain(semantic,proof_symm(logic_round_result(semantic)));
      allowed=fol_rewrite_reverse(allowed,round);
    }
  }
  return fol_rewrite(allowed,def);
}

static Theorem select_count(const Pointwise *p,Symbol box,Symbol obs,Theorem test,bool fit) {
  Symbol g=get_thm(test)->x,condition=term(p->fit,box,obs),z=boolean.False,one=unary(p->next,z);
  Theorem rounded=fit_round(p,box,obs),definition=exact(four_color_finitary_fact(p->s,
    "local-fit-count-singleton",box,obs));
  Theorem selected;
  if(fit)selected=chain(ite_same_then(condition,one,z,one),ite_diagonal(condition,one));
  else {
    Symbol neg=no(condition);
    selected=ite_rewrite(proof_refl(neg),proof_symm(ite_swap(condition,z,one)),proof_refl(z));
    selected=chain(selected,ite_same_then(neg,z,one,z));
    selected=chain(selected,ite_diagonal(neg,z));
    rounded=chain(proof_diagonal_congruence(boolean.Not,rounded),proof_symm(ite_round_not(condition)));
  }
  Symbol guard=fit?condition:no(condition),result=fit?one:z;
  ConditionalEquation branch=conditional_selection(guard,ite(condition,one,z),result,selected);
  Theorem eq=use(conditional_predicate_with_round(branch,rounded),test);
  return logic_eq_transitive(under(g,chain(definition,fol_equal(get_thm(definition)->f,ite(condition,one,z)))),eq);
}

static Theorem not_excluded_fit(const Pointwise *p,Symbol excluded,Symbol target,Symbol index,
                                Symbol obs,Theorem zero,Theorem at_index) {
  Symbol g=get_thm(zero)->x,n=unary(p->len,excluded);
  Theorem length=logic_from_truth(g,list_truth(p->s,"list-length-natural",excluded,Y));
  Theorem normalized=normalize(p,n,length);
  Theorem valid=logic_and_left(at_index),name=logic_and_right(at_index);
  valid=fol_rewrite(valid,opened(p->lt,index,n));
  valid=fol_eq_rewrite_bounded(valid,logic_eq_argument(sets.In,normalized,index,true),NULL);
  Theorem law=exact(four_color_finitary_fact(p->s,"local-fit-count-zero",excluded,obs));
  Theorem none=fol_rewrite(zero,law);
  Theorem missing=apply(fol_all_eliminate(none,index),valid);
  Symbol at=get_thm(missing)->y;
  Theorem meaning=opened(p->row,index,pair(excluded,obs));
  if(at!=no(get_thm(meaning)->out)) {
    Theorem round=fit_round(p,term(p->at,excluded,index),obs);
    Theorem selected=proof_congruence(conditional.Ite,meaning,proof_refl(pair(boolean.True,boolean.False)));
    Theorem body=chain(selected,proof_symm(round));
    meaning=body;
  }
  missing=fol_rewrite(missing,proof_diagonal_congruence(boolean.Not,meaning));
  Symbol body=no(term(p->fit,context.Bvar0,ctx_lift(obs)));
  return fol_align_conclusion(fol_eq_rewrite_bounded(missing,fol_object_congruence(name,body),NULL),
    no(term(p->fit,target,obs)));
}

static Theorem refute_fit(Symbol g,Symbol fits,Theorem positive,Theorem negative) {
  negative=fol_align_conclusion(negative,no(get_thm(positive)->y));
  Theorem impossible=logic_refute(positive,negative);
  Theorem innermost=proof_symm(proof_equation(proof_instantiate(boolean.involution,fits,Y)));
  Theorem bridge=chain(bool_implies_not_and(g,no(fits)),proof_diagonal_congruence(boolean.Not,
    proof_congruence(boolean.And,proof_refl(g),innermost)));
  return proof_as_application(chain(impossible,proof_symm(bridge)),boolean.Impl,g,no(fits));
}

static Theorem separated(const Pointwise *p,Symbol box,Symbol target,Symbol index,
                         Symbol obs,Theorem source_fit,Theorem evidence,bool bounded) {
  Symbol g=get_thm(source_fit)->x,fits=term(p->fit,target,obs),local=both(g,fits);
  Theorem left=logic_weaken(local,source_fit),right=logic_extract(local,fits),apart=evidence;
  const char *lemma=bounded?"part-fit-present":"part-fit-at";
  if(bounded) {
    Theorem first=logic_and_left(evidence),tail=logic_and_right(evidence);
    left=bool_implications_conjoin(left,logic_weaken(local,first));
    right=bool_implications_conjoin(right,logic_weaken(local,logic_and_left(tail)));
    apart=logic_and_right(tail);
  }
  left=use(four_color_finitary_fact(p->s,lemma,box,pair(obs,index)),left);
  right=use(four_color_finitary_fact(p->s,lemma,target,pair(obs,index)),right);
  Symbol read=bounded?p->at:p->read;
  Symbol a=term(read,box,index),b=term(read,target,index),v=term(p->at,obs,index);
  Theorem rule=four_color_finitary_fact(p->s,"degree-range-disjoint-fits",pair(a,b),v);
  Theorem no_both=use(rule,logic_weaken(local,apart)),both_fit=bool_implications_conjoin(left,right);
  return refute_fit(g,fits,both_fit,no_both);
}

static Theorem intersection_excluded(const Pointwise *p,Symbol box,Symbol target,Symbol index,
                                      Symbol obs,Theorem source_fit,Theorem zero,Theorem evidence) {
  Symbol g=get_thm(source_fit)->x,fits=term(p->fit,target,obs),h=both(g,fits),excluded=p1(X);
  Symbol forbidden=term(p->at,excluded,index),meet=four_color_local_bound_require(p->s,LB_MEET);
  Symbol intersection=term(meet,box,target);
  Theorem selected=bool_implications_conjoin(logic_and_left(evidence),logic_from_truth(g,proof_equation(eq_reflexive(forbidden))));
  Theorem absent=not_excluded_fit(p,excluded,forbidden,index,obs,zero,selected);
  Theorem both_fit=bool_implications_conjoin(logic_weaken(h,source_fit),logic_extract(h,fits));
  Theorem fitting=use(four_color_finitary_fact(p->s,"part-fit-meet-both",pair(box,target),obs),both_fit);
  Theorem contained=logic_and_right(logic_and_right(evidence));
  Theorem excluded_fit=use(four_color_finitary_fact(p->s,"part-fit-subset",pair(intersection,forbidden),obs),
    bool_implications_conjoin(logic_weaken(h,contained),fitting));
  return refute_fit(g,fits,excluded_fit,logic_weaken(h,absent));
}

static Theorem constant_bound(const Pointwise *p,Theorem count,Symbol limit,bool upper) {
  Symbol g=get_thm(count)->x,normalized=unary(p->norm,limit),b=context.Bvar0;
  Theorem norm;
  if(upper)norm=four_color_structural_law(p->s,"nat-normal-zero",normalized,limit);
  else {
    Symbol one=unary(p->next,X);
    norm=four_color_structural_law(p->s,"nat-normal-successor",unary(p->norm,one),one);
    norm=proof_equation(proof_template_instantiate(norm,boolean.False,Y));
  }
  Theorem reflexive=logic_from_truth(g,four_color_natural_order_rule(p->s,p->lt,limit,false));
  Theorem argument=proof_congruence(p->lt,upper?norm:proof_refl(limit),upper?proof_refl(limit):norm);
  Theorem fact=fol_rewrite_reverse(reflexive,proof_diagonal_congruence(boolean.Not,argument));
  Symbol expression=no(term(p->lt,upper?ctx_lift(normalized):b,upper?b:ctx_lift(normalized)));
  Theorem equal=fol_object_congruence(logic_eq_symmetry(count),expression);
  return fol_eq_rewrite_bounded(fact,equal,NULL);
}

#include "semantic-band.inc"
#include "semantic-band-lists.inc"
#include "native-predicate.inc"

static Theorem band_theorem(const Pointwise *p,const char *name,Symbol target) {
  DefinitionState *s=p->s;
  bool rows=!strcmp(name,"local-table-band-rows"),list=!strcmp(name,"local-table-band-list");
  bool constructor=band_constructor_available(name);
  if(rows||list) {
    fol_prove_unary(p->len);
    (void)list_truth(s,"list-length-natural",X,Y);
  }
  if(rows) {
    (void)list_truth(s,"natural-and-fold-round",X,Y);
    (void)list_truth(s,"natural-and-fold-round-map",X,Y);
  } else if(list) {
    (void)list_truth(s,"natural-and-fold-congruence",X,Y);
    (void)named(p,"to-nat-identity",X,Y,true);
    (void)named(p,"nat-member",X,Y,false);
  } else if(constructor) {
    (void)four_color_finitary_fact(s,"local-table-band-list",X,Y);
    const char *law=!strcmp(name,"table-band-empty")?"list-and-fold-empty":
      !strcmp(name,"table-band-cons")?"list-and-fold-raw-cons":"list-and-fold-raw-concat";
    (void)list_equation(s,law,X,Y);
  } else {
    const char *laws[]={"local-table-band-rows","local-fit-count-zero","local-fit-count-empty","part-fit-at",
      "part-fit-rows","degree-range-disjoint-fits","degree-range-subset-fits"};
    for(size_t i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  }
  FolOperator ops[]={{p->len,0,1},{p->norm,0,1},{p->at,0,2},{p->read,0,2},{p->fit,0,2},
    {p->allows,0,2},{p->count,0,2},{p->row,0,2},{p->apart,0,2},{require_local_count_equivalent(s),0,2},
    {require_local_range_within(s),0,2},{four_color_parts_require(s,PT_SUBSET),0,2},
    {four_color_parts_require(s,PT_CONTAINS),0,2},{require_graph_apply(s),0,2},{require_to_list(s),0,1},
    {require_local_table_within(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  size_t nf=sizeof(ops)/sizeof(*ops)-(rows||list?1:0);
  fol_operators_begin(folds,nf,ops);
  Theorem result;
  if(rows)result=table_band_rows(p);
  else if(list)result=band_list_view(p);
  else if(constructor) {
    FolFold fold;fol_fold_function_data_begin(&fold,require_list_and_fold(s));
    result=band_constructor(p,name,target);
    fol_fold_end(&fold);
  } else result=band_zero(p,view(get_thm(opened(target,X,Y))->f,boolean.Impl));
  fol_operators_end(folds,nf);
  return result;
}

bool four_color_semantic_pointwise_available(const char *name) {
  return !strcmp(name,"semantic-upper-disjoint")||!strcmp(name,"semantic-upper-disjoint-bounded")||
    !strcmp(name,"semantic-upper-excluded")||!strcmp(name,"semantic-upper-intersection-excluded")||!strcmp(name,"semantic-lower-contained")||
    !strcmp(name,"semantic-count-band-zero")||band_constructor_available(name);
}

Theorem four_color_semantic_pointwise(DefinitionState *s,const char *name,Symbol target) {
  ScratchMark mark=theory_scratch_mark();
  Pointwise p={s,require_list_length(s),require_natural(s),require_to_nat(s),four_color_structure_require(s,SC_LT),
    require_natural_successor(s),four_color_structure_require(s,SC_AT),four_color_parts_require(s,PT_AT),
    four_color_parts_require(s,PT_FIT),four_color_local_bound_require(s,LB_SUB),four_color_parts_require(s,PT_DISJOINT),
    require_local_state_allows(s),require_local_count_upper(s),require_local_count_lower(s),
    four_color_local_bound_require(s,LB_FIT_COUNT),four_color_local_bound_require(s,LB_FIT_ROW)};
  if(!strncmp(name,"local-table-band-",17)||!strcmp(name,"semantic-count-band-zero")||band_constructor_available(name))
    return theory_scratch_return(mark,band_theorem(&p,name,target));
  bool contained=!strcmp(name,"semantic-lower-contained"),excluded=!strcmp(name,"semantic-upper-excluded"),
    bounded=!strcmp(name,"semantic-upper-disjoint-bounded");
  bool intersection=!strcmp(name,"semantic-upper-intersection-excluded");
  (void)four_color_finitary_fact(s,"local-fit-count-singleton",X,Y);
  (void)four_color_finitary_fact(s,"part-fit-rows",X,Y);
  if(contained||intersection)(void)four_color_finitary_fact(s,"part-fit-subset",X,Y);
  if(excluded||intersection)(void)four_color_finitary_fact(s,"local-fit-count-zero",X,Y);
  if(intersection)(void)four_color_finitary_fact(s,"part-fit-meet-both",X,Y);
  if(!contained&&!excluded&&!intersection) {
    (void)four_color_finitary_fact(s,bounded?"part-fit-present":"part-fit-at",X,Y);
    (void)four_color_finitary_fact(s,"degree-range-disjoint-fits",X,Y);
  }
  FolOperator ops[]={{p.len,0,1},{p.nat,0,1},{p.norm,0,1},{p.lt,0,2},{p.next,0,1},{p.at,0,2},
    {p.read,0,2},{p.fit,0,2},{p.below,0,2},{p.apart,0,2},{p.allows,0,2},{p.upper,0,2},
    {p.lower,0,2},{p.count,0,2},{p.row,0,2},{require_list_cons(s),0,2},{four_color_local_bound_require(s,LB_MEET),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(folds)/sizeof(*folds),ops);
  ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol op=contained?p.lower:p.upper;
  ThmBody output=view(statement.y,op);
  Theorem definition=opened(op,output.x,output.y);
  Symbol all=get_thm(definition)->f,obs=fol_witness(all,false);
  ThmBody point=view(get_thm(fol_evaluate(obs,fol_body(all,false)))->f,boolean.Impl);
  Symbol g=both(statement.x,point.x),box=p0(X),entry=contained?Y:p0(Y);
  Theorem allowed=allow_fields(&p,X,obs,logic_extract(g,point.x)),premise=logic_extract(g,statement.x);
  Theorem observations=logic_and_left(logic_and_right(allowed));
  Theorem fit;
  if(contained)fit=use(four_color_finitary_fact(s,"part-fit-subset",pair(box,entry),obs),
    bool_implications_conjoin(logic_and_right(premise),observations));
  else if(excluded)fit=not_excluded_fit(&p,p1(X),entry,p1(Y),obs,logic_and_right(logic_and_right(allowed)),premise);
  else if(intersection)fit=intersection_excluded(&p,box,entry,p1(Y),obs,observations,logic_and_right(logic_and_right(allowed)),premise);
  else fit=separated(&p,box,entry,p1(Y),obs,observations,premise,bounded);
  Theorem count=select_count(&p,entry,obs,fit,contained);
  Symbol limit=contained?unary(p.next,boolean.False):boolean.False;
  Theorem bound=constant_bound(&p,count,limit,!contained);
  bound=fol_align_conclusion(bound,point.y);
  Theorem result=fol_rewrite_reverse(fol_all_intro(all,logic_curry(bound)),definition);
  fol_operators_end(folds,sizeof(folds)/sizeof(*folds));
  return theory_scratch_return(mark,result);
}
