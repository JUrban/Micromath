/* Close an unguarded local result by applying the semantic bound to the
 * original part's observations. The search table does not appear here. */
static Symbol field(Symbol data,unsigned index) {
  for(unsigned i=0;i<index;++i)data=p1(data);
  return p0(data);
}

static Theorem add_normal_right(const Charge *c,Symbol left,Symbol raw) {
  Symbol normalized=unary(c->norm,raw),rec=require_natural_recursion(c->s);
  Theorem a=opened(c->add,left,normalized),b=opened(c->add,left,raw);
  ThmBody step=view(get_thm(b)->f,rec),args=view(step.x,boolean.Pair);
  Theorem fix=exact(named(c,"to-nat-idempotent",raw,Y,true));
  Theorem body=proof_congruence(rec,proof_congruence(boolean.Pair,fix,proof_refl(args.y)),proof_refl(step.y));
  return chain(a,chain(body,proof_symm(b)));
}

static Theorem round_fit_guard(const Charge *c,Symbol guard) {
  ThmBody clauses=view(guard,boolean.And),fit=view(clauses.y,c->fit);
  Theorem fit_meaning=exact(four_color_finitary_fact(c->s,"part-fit-rows",fit.x,fit.y));
  Theorem logical=proof_congruence(boolean.And,proof_refl(clauses.x),fit_meaning);
  return chain(logical,proof_symm(logic_round_result(logical)));
}

static Theorem intro_instance(Symbol all,Symbol obs,Theorem instance,Theorem guard_round,Theorem body) {
  Theorem claim=fol_rewrite_reverse(logic_curry(body),instance);
  ThmBody required=view(get_thm(fol_evaluate(obs,fol_body(all,false)))->f,boolean.Impl);
  if(!fol_match(get_thm(claim)->y,required.y))
    claim=fol_rewrite(claim,inst_round(instance,guard_round));
  return fol_all_intro(all,fol_rewrite_reverse(claim,bool_implies_true(get_thm(claim)->y)));
}

static Theorem root_allows(const Charge *c,Symbol state,Symbol part,Symbol obs,
                            Theorem given,Theorem fitting,Theorem no_exclusions) {
  Theorem observed=logic_and_left(fitting),expected=logic_and_left(given);
  ThmBody w=view(get_thm(observed)->y,equality_axioms.Eq),n=view(get_thm(expected)->y,equality_axioms.Eq);
  expected=fol_align_conclusion(expected,eq_value(n.x,w.y));
  Theorem lengths=logic_eq_transitive(observed,logic_eq_symmetry(expected));
  Theorem same=logic_and_left(logic_and_right(given));
  Symbol decode=four_color_discharge_require(c->s,DR_BOX),original=unary(decode,part);
  Theorem equivalent=use(four_color_finitary_fact(c->s,"part-fit-same-box",pair(p0(state),original),obs),same);
  Theorem fit=fol_eq_rewrite_bounded(logic_and_right(fitting),logic_eq_symmetry(equivalent),NULL);
  Theorem allowed=bool_implications_conjoin(lengths,bool_implications_conjoin(fit,no_exclusions));
  return fol_rewrite_reverse(allowed,opened(c->allows,state,obs));
}

static Theorem root_closure_point(const Charge *c,Symbol data,Symbol excluded,Symbol obs,
                                  Theorem given,Theorem fitting,Theorem no_exclusions){
  Symbol state=pair(Y,excluded),positive=field(data,3),negative=field(data,4);
  Symbol node=pair(state,pair(positive,negative));
  Theorem allowed=root_allows(c,state,field(data,1),obs,given,fitting,no_exclusions);
  Theorem bound=logic_and_right(logic_and_right(given));
  Theorem result=charge_at(c,data,node,obs,bound,allowed);
  Symbol tc=fit_count(c,unary(c->targets,data),obs),sc=fit_count(c,unary(c->sources,data),obs);
  Theorem adjust=proof_congruence(c->lt,add_normal_right(c,sc,positive),add_normal_right(c,tc,negative));
  result=fol_rewrite(result,proof_diagonal_congruence(boolean.Not,adjust));
  return result;
}

static Theorem root_closure(const Charge *c,Symbol formula) {
  ThmBody rule=view(formula,boolean.Impl);
  Symbol consequence=four_color_local_bound_require(c->s,LB_CONCLUSION),
    instance=four_color_local_bound_require(c->s,LB_INSTANCE);
  Theorem def=opened(consequence,X,X);
  Symbol all=get_thm(def)->f,obs=fol_witness(all,false);
  Theorem at=opened(instance,X,obs);
  ThmBody point=view(get_thm(at)->f,boolean.Impl);
  Symbol g=both(rule.x,point.x);
  Theorem none=logic_from_truth(g,four_color_finitary_fact(c->s,"local-fit-count-empty",X,obs));
  Theorem result=root_closure_point(c,X,boolean.False,obs,logic_extract(g,rule.x),logic_extract(g,point.x),none);
  result=fol_align_conclusion(result,point.y);
  return fol_rewrite_reverse(intro_instance(all,obs,at,round_fit_guard(c,point.x),result),def);
}

static Theorem empty_state(const Charge *c,Symbol state,Symbol obs,Theorem allowed,
                            Theorem witness,Symbol conclusion) {
  Symbol box=p0(state);
  Theorem fields=fol_rewrite(allowed,opened(c->allows,state,obs));
  Theorem fits=logic_and_left(logic_and_right(fields)),inside=logic_and_left(witness),empty=logic_and_right(witness);
  Theorem at=use(four_color_finitary_fact(c->s,"part-fit-present",box,pair(obs,Y)),
    bool_implications_conjoin(fits,inside));
  Symbol raw=four_color_structure_require(c->s,SC_AT);
  Theorem fail=use(four_color_finitary_fact(c->s,"degree-range-empty-fits",term(raw,box,Y),term(raw,obs,Y)),empty);
  return logic_contradiction(at,fol_align_conclusion(fail,no(get_thm(at)->y)),conclusion);
}

static Theorem excluded_state(const Charge *c,Symbol state,Symbol obs,Theorem allowed,
                               Theorem witness,Symbol conclusion) {
  Symbol excluded=p1(state),g=get_thm(allowed)->x,z=boolean.False;
  Symbol at=four_color_structure_require(c->s,SC_AT),head=term(at,excluded,Y);
  Symbol one=unary(require_natural_successor(c->s),z),cons=require_list_cons(c->s),list=term(cons,head,z);
  Theorem index=logic_and_left(witness),contained=logic_and_right(witness);
  Theorem selected=bool_implications_conjoin(index,logic_from_truth(g,proof_equation(eq_reflexive(head))));
  Theorem upper_bound=use(four_color_finitary_fact(c->s,"semantic-upper-excluded",state,pair(head,Y)),selected);
  Theorem lower_bound=use(four_color_finitary_fact(c->s,"semantic-lower-contained",state,head),contained);
  Theorem state_round=rounded(c,state,obs);
  Theorem upper=state_at(c->upper,state,pair(list,z),obs,upper_bound,allowed,state_round);
  Theorem lower=state_at(c->lower,state,pair(list,one),obs,lower_bound,allowed,state_round);
  Theorem count_zero=zero_count(c,list,obs,upper);
  Symbol threshold=unary(c->norm,one);
  Theorem changed=fol_object_congruence(count_zero,no(term(c->lt,context.Bvar0,ctx_lift(threshold))));
  lower=fol_eq_rewrite_bounded(lower,changed,NULL);
  Symbol next=unary(require_natural_successor(c->s),X);
  Theorem fixed=four_color_structural_law(c->s,"nat-normal-successor",unary(c->norm,next),next);
  fixed=proof_equation(proof_template_instantiate(fixed,z,Y));
  Theorem read=chain(opened(c->lt,z,threshold),
    proof_congruence(sets.In,proof_refl(z),chain(proof_diagonal_congruence(c->norm,fixed),fixed)));
  Theorem positive=chain(read,four_color_zero_successor_member(c->s,z));
  Theorem not_bound=fol_align_conclusion(lower,no(get_thm(positive)->out));
  return logic_contradiction(logic_from_truth(g,proof_symm(positive)),not_bound,conclusion);
}

/* For charge, model is the local discharge data and limits are its signed
 * allowances. For upper bounds, limits is (table, bound). */
typedef struct {
  Symbol state,limits,observation,model;
  bool upper;
} LocalBoundPoint;

static Theorem child_bound(const Charge *c,LocalBoundPoint point,Symbol state,Theorem bound,Theorem allowed) {
  if(point.upper)
    return state_at(c->upper,state,point.limits,point.observation,bound,allowed,
      rounded(c,state,point.observation));
  return charge_at(c,point.model,pair(state,point.limits),point.observation,bound,allowed);
}

static Theorem coordinate_bound(const Charge *c,LocalBoundPoint point,Theorem allowed,Theorem assumptions) {
  Symbol state=point.state,obs=point.observation,box=p0(state),excluded=p1(state);
  Symbol cover=require_local_box_cover(c->s),g=get_thm(allowed)->x;
  Theorem fields=fol_rewrite(allowed,opened(c->allows,state,obs));
  Theorem shape=logic_and_left(fields),fit=logic_and_left(logic_and_right(fields));
  Theorem exclusions=logic_and_right(logic_and_right(fields));
  Theorem coverage=fol_rewrite(logic_and_left(assumptions),opened(cover,box,Y));
  Theorem length[2]={logic_and_left(coverage),logic_and_left(logic_and_right(coverage))};
  Theorem row=fol_all_eliminate(logic_and_right(logic_and_right(coverage)),obs);
  Theorem parent_fit=exact(four_color_finitary_fact(c->s,"part-fit-rows",box,obs));
  fit=fol_rewrite(fit,chain(parent_fit,proof_symm(logic_round_result(parent_fit))));
  Theorem alternatives=apply(row,bool_implications_conjoin(shape,fit));
  ThmBody cases=view(get_thm(alternatives)->y,boolean.Or);
  const Symbol clauses[]={cases.x,cases.y},boxes[]={p0(Y),p1(Y)};
  Theorem child=logic_and_right(assumptions),bounds[]={logic_and_left(child),logic_and_right(child)};
  Theorem answer[2];
  for(unsigned i=0;i<2;++i) {
    Symbol h=both(g,clauses[i]),branch=pair(boxes[i],excluded);
    Theorem size=logic_eq_transitive(logic_weaken(h,shape),logic_weaken(h,length[i]));
    Theorem fits=logic_extract(h,clauses[i]);
    Symbol raw=term(c->fit,boxes[i],obs);
    if(!fol_match(get_thm(fits)->y,raw)) {
      Theorem equivalent=exact(four_color_finitary_fact(c->s,"part-fit-rows",boxes[i],obs));
      fits=fol_rewrite(fits,chain(logic_round_result(equivalent),proof_symm(equivalent)));
    }
    Theorem admissible=bool_implications_conjoin(size,bool_implications_conjoin(fits,logic_weaken(h,exclusions)));
    admissible=fol_align_conclusion(admissible,get_thm(opened(c->allows,branch,obs))->f);
    admissible=fol_rewrite_reverse(admissible,opened(c->allows,branch,obs));
    answer[i]=child_bound(c,point,branch,logic_weaken(h,bounds[i]),admissible);
  }
  answer[1]=fol_align_conclusion(answer[1],get_thm(answer[0])->y);
  return logic_or_cases(alternatives,answer[0],answer[1]);
}

static Theorem bound_with_exclusion(const Charge *c,LocalBoundPoint point,Symbol extended,
                                    Theorem allowed,Theorem equal,Theorem child) {
  Symbol state=point.state,obs=point.observation;
  Theorem fields=fol_rewrite(allowed,opened(c->allows,state,obs));
  Theorem conditions=logic_and_right(fields);
  Theorem none=logic_eq_transitive(equal,logic_and_right(conditions));
  Theorem answer=bool_implications_conjoin(logic_and_left(fields),bool_implications_conjoin(logic_and_left(conditions),none));
  Symbol next=pair(p0(state),extended);
  answer=fol_rewrite_reverse(answer,opened(c->allows,next,obs));
  return child_bound(c,point,next,child,answer);
}

static Theorem skip_excluded_charge(const Charge *c,Symbol data,Symbol node,Symbol obs,
                                     Theorem allowed,Theorem assumptions) {
  Symbol state=p0(node),excluded=p1(state),cons=require_list_cons(c->s);
  Symbol extended=term(cons,Y,excluded),same=require_local_count_equivalent(c->s);
  Symbol g=get_thm(allowed)->x,argument=pair(extended,excluded);
  Theorem identical=logic_from_truth(g,four_color_finitary_fact(c->s,"semantic-count-identity",state,excluded));
  Theorem equal=use(four_color_finitary_fact(c->s,"semantic-count-drop",state,pair(pair(Y,excluded),excluded)),
    bool_implications_conjoin(logic_and_left(assumptions),identical));
  equal=state_at(same,state,argument,obs,equal,allowed,rounded(c,state,obs));
  LocalBoundPoint point={state,p1(node),obs,data,false};
  return bound_with_exclusion(c,point,extended,allowed,equal,logic_and_right(assumptions));
}

static Theorem exclusion_count(const Charge *c,Symbol target,Symbol excluded,Symbol obs,Theorem fails) {
  Symbol g=get_thm(fails)->x,full=require_local_pattern_count(c->s),cons=require_list_cons(c->s);
  Symbol extended=term(cons,target,excluded);
  Theorem count=exact(four_color_finitary_fact(c->s,"local-fit-count-cons",pair(target,excluded),obs));
  count=chain(proof_symm(opened(full,extended,obs)),count);
  ThmBody expression=view(get_thm(count)->f,conditional.Ite),branches=view(expression.y,boolean.Pair);
  Symbol test=expression.x,misses=no(test),stay=branches.y,increment=branches.x;
  Theorem swap=proof_symm(ite_swap(test,stay,increment));
  Theorem take=ite_rewrite(proof_refl(misses),swap,proof_refl(stay));
  take=chain(take,ite_same_then(misses,stay,increment,stay));
  take=chain(take,ite_diagonal(misses,stay));
  ConditionalEquation chosen=conditional_selection(misses,get_thm(count)->f,stay,take);
  Theorem fit=exact(four_color_finitary_fact(c->s,"part-fit-rows",target,obs));
  Theorem rounded=chain(fit,proof_symm(logic_round_result(fit)));
  rounded=chain(proof_diagonal_congruence(boolean.Not,rounded),proof_symm(ite_round_not(test)));
  Theorem select=use(conditional_predicate_with_round(chosen,rounded),fails);
  Theorem unchanged=logic_eq_transitive(under(g,count),select);
  return logic_eq_transitive(unchanged,under(g,opened(full,excluded,obs)));
}

static Theorem split_bound(const Charge *c,LocalBoundPoint point,Theorem allowed,Theorem assumptions) {
  Symbol state=point.state,obs=point.observation,box=p0(state),excluded=p1(state),g=get_thm(allowed)->x;
  Symbol fit=term(c->fit,Y,obs),misses=no(fit),yes=both(g,fit),no_case=both(g,misses);
  Symbol meet=four_color_local_bound_require(c->s,LB_MEET),cons=require_list_cons(c->s);
  Symbol yes_box=term(meet,box,Y),yes_state=pair(yes_box,excluded),extended=term(cons,Y,excluded);
  Theorem children=logic_and_right(assumptions),left=logic_and_left(children),right=logic_and_right(children);
  Theorem fields=fol_rewrite(logic_weaken(yes,allowed),opened(c->allows,state,obs));
  Theorem conditions=logic_and_right(fields),none=logic_and_right(conditions);
  Theorem shape=logic_from_truth(yes,four_color_finitary_fact(c->s,"part-fit-meet-shape",box,Y));
  Theorem width=logic_eq_transitive(logic_and_left(fields),logic_eq_symmetry(logic_and_right(shape)));
  Theorem pair_fit=bool_implications_conjoin(logic_and_left(conditions),logic_extract(yes,fit));
  Theorem found=use(four_color_finitary_fact(c->s,"part-fit-meet-both",pair(box,Y),obs),pair_fit);
  Theorem yes_allowed=bool_implications_conjoin(width,bool_implications_conjoin(found,none));
  yes_allowed=fol_rewrite_reverse(yes_allowed,opened(c->allows,yes_state,obs));
  Theorem answer=child_bound(c,point,yes_state,logic_weaken(yes,left),yes_allowed);

  Theorem same=exclusion_count(c,Y,excluded,obs,logic_extract(no_case,misses));
  Theorem other=bound_with_exclusion(c,point,extended,logic_weaken(no_case,allowed),same,logic_weaken(no_case,right));
  other=fol_align_conclusion(other,get_thm(answer)->y);
  return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(fit))),answer,other);
}
