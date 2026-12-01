/* The endpoint tests are separate: a maximum of lower bounds requires both
 * lower tests, and a minimum of finite upper bounds requires both upper tests.
 * A zero upper endpoint represents infinity throughout. */
static Theorem range_chain(Theorem a,Theorem b) {
  Symbol end=get_thm(a)->f,start=get_thm(b)->out;
  if(end!=start)a=proof_trans(a,fol_equal(end,start));
  return proof_trans(a,b);
}

static Theorem range_under(Symbol guard,Theorem equality) {
  return logic_from_truth(guard,proof_equation(eq_introduce(equality)));
}

static Theorem range_exact(Theorem truth) {
  truth=proof_equation(truth);
  ThmBody e=view(get_thm(truth)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(truth,equality_axioms.Eq,e.x,e.y));
}

static Theorem range_cases(Symbol g,Symbol predicate,Theorem left,Theorem right) {
  Theorem cases=logic_from_truth(g,proof_symm(bool_or_complement(predicate)));
  right=fol_align_conclusion(right,get_thm(left)->y);
  return logic_or_cases(cases,left,right);
}

static Theorem endpoint_choice(Theorem test,Symbol c,Symbol left,Symbol right,bool choose_left) {
  Symbol g=get_thm(test)->x;
  if(!choose_left) {
    Theorem swap=range_under(g,proof_symm(ite_swap(c,right,left)));
    return logic_eq_transitive(swap,endpoint_choice(test,no(c),right,left,true));
  }
  Symbol value=ite(c,left,right);
  Theorem same=range_chain(ite_same_then(c,left,right,left),ite_diagonal(c,left));
  ConditionalEquation choice=conditional_selection(c,value,left,same);
  return then(test,proof_equation(conditional_predicate_with_round(choice,logic_proposition(c))));
}

static Theorem weak_of_strict(const Ranges *r,Symbol a,Symbol b,Theorem strong) {
  Symbol g=get_thm(strong)->x,lt=term(r->lt,a,b),gt=term(r->lt,b,a);
  Theorem sides=proof_congruence(boolean.And,proof_symm(less_membership(r,a,b)),proof_symm(less_membership(r,b,a)));
  Theorem asymmetry=fol_rewrite(logic_from_truth(g,named(r,"membership-asymmetric",a,b,false)),
    proof_diagonal_congruence(boolean.Not,sides));
  const Symbol atoms[]={lt,gt};
  Theorem weak=boolean_tautology(imp(both(no(both(lt,gt)),lt),no(gt)),2,atoms);
  return then(bool_implications_conjoin(asymmetry,strong),weak);
}

static Theorem conjunction_by_implication(Symbol g,Symbol left,Symbol right,bool choose_left,Theorem other) {
  Symbol chosen=choose_left?left:right,both_tests=both(left,right);
  Theorem selected=logic_extract(both(g,chosen),chosen);
  Theorem forward=bool_implications_conjoin(choose_left?selected:other,choose_left?other:selected);
  Theorem backward=logic_extract(both(g,both_tests),chosen);
  return logic_equivalence(logic_curry(forward),logic_curry(backward));
}

static Theorem lower_tests(const Ranges *r,Symbol a,Symbol b,Symbol value) {
  Symbol choose=term(r->lt,a,b),left=no(term(r->lt,value,a)),right=no(term(r->lt,value,b));
  Symbol g=boolean.True,branch[]={both(g,choose),both(g,no(choose))};
  Theorem consequences[2];
  for(unsigned side=0;side<2;++side) {
    bool take_b=side==0;
    Symbol selected=take_b?right:left,local=both(branch[side],selected);
    Theorem choice=logic_extract(branch[side],take_b?choose:no(choose));
    Theorem chosen=endpoint_choice(choice,choose,b,a,take_b);
    Theorem bound=logic_weaken(local,take_b?weak_of_strict(r,a,b,choice):choice);
    Theorem implied=weak_transitive(r,take_b?a:b,take_b?b:a,value,bound,logic_extract(local,selected));
    implied=fol_align_conclusion(implied,take_b?left:right);
    Theorem tests=conjunction_by_implication(branch[side],left,right,!take_b,implied);
    Symbol body=no(term(r->lt,ctx_lift(value),context.Bvar0));
    consequences[side]=logic_eq_transitive(fol_object_congruence(chosen,body),tests);
  }
  return range_cases(g,choose,consequences[0],consequences[1]);
}

static Symbol upper_test(const Ranges *r,Symbol endpoint,Symbol value) {
  return either(eq_value(endpoint,boolean.False),term(r->lt,value,endpoint));
}

static Theorem upper_infinite(const Ranges *r,Symbol endpoint,Symbol value,Theorem infinite) {
  return logic_or_intro(infinite,term(r->lt,value,endpoint),false);
}

static Theorem upper_minimum(const Ranges *r,Symbol a,Symbol b,Symbol value,Theorem finite_a,Theorem finite_b) {
  Symbol g=get_thm(finite_a)->x,choose=term(r->lt,a,b),left=upper_test(r,a,value),right=upper_test(r,b,value);
  Symbol branch[]={both(g,choose),both(g,no(choose))};
  Theorem consequences[2];
  for(unsigned side=0;side<2;++side) {
    bool take_a=side==0;
    Symbol smaller=take_a?a:b,larger=take_a?b:a,selected=take_a?left:right;
    Symbol local=both(branch[side],selected),strict=term(r->lt,value,smaller),inf=eq_value(smaller,boolean.False);
    Theorem choice=logic_extract(branch[side],take_a?choose:no(choose));
    Theorem chosen=endpoint_choice(choice,choose,a,b,take_a);
    Theorem bound=logic_weaken(local,take_a?weak_of_strict(r,a,b,choice):choice);
    Theorem finite=logic_weaken(local,take_a?finite_a:finite_b);
    const Symbol atoms[]={inf,strict};
    Theorem branch_rule=boolean_tautology(imp(both(selected,no(inf)),strict),2,atoms);
    Theorem below=then(bool_implications_conjoin(logic_extract(local,selected),finite),branch_rule);
    Theorem implied=mixed_transitive(r,value,smaller,larger,below,bound,false);
    implied=logic_or_intro(implied,eq_value(larger,boolean.False),true);
    Theorem tests=conjunction_by_implication(branch[side],left,right,take_a,implied);
    consequences[side]=logic_eq_transitive(fol_object_congruence(chosen,upper_test(r,context.Bvar0,ctx_lift(value))),tests);
  }
  return range_cases(g,choose,consequences[0],consequences[1]);
}

static Theorem upper_tests(const Ranges *r,Symbol a,Symbol b,Symbol value) {
  Symbol g=boolean.True,z=boolean.False,ia=eq_value(a,z),ib=eq_value(b,z);
  Symbol minimum=ite(term(r->lt,a,b),a,b),right=ite(ib,a,minimum);
  Symbol left_test=upper_test(r,a,value),right_test=upper_test(r,b,value);
  Symbol is_unbounded=both(g,ia),finite=both(g,no(ia));
  Symbol this_bound=both(finite,ib),both_finite=both(finite,no(ib));
  Symbol body=upper_test(r,context.Bvar0,ctx_lift(value));

  Theorem a_inf=logic_extract(is_unbounded,ia);
  Theorem choose_b=fol_object_congruence(endpoint_choice(a_inf,ia,b,right,true),body);
  Theorem always_a=upper_infinite(r,a,value,logic_weaken(both(is_unbounded,right_test),a_inf));
  Theorem from_b=logic_eq_transitive(choose_b,conjunction_by_implication(is_unbounded,left_test,right_test,false,always_a));

  Theorem skip_b=logic_extract(this_bound,ib);
  Theorem outer=endpoint_choice(logic_extract(this_bound,no(ia)),ia,b,right,false);
  Theorem inner=endpoint_choice(skip_b,ib,a,minimum,true);
  Theorem use_a=fol_object_congruence(logic_eq_transitive(outer,inner),body);
  Theorem always_b=upper_infinite(r,b,value,logic_weaken(both(this_bound,left_test),skip_b));
  Theorem from_a=logic_eq_transitive(use_a,conjunction_by_implication(this_bound,left_test,right_test,true,always_b));

  Theorem na=logic_extract(both_finite,no(ia)),nb=logic_extract(both_finite,no(ib));
  Theorem use_min=logic_eq_transitive(endpoint_choice(na,ia,b,right,false),endpoint_choice(nb,ib,a,minimum,false));
  Theorem from_min=logic_eq_transitive(fol_object_congruence(use_min,body),upper_minimum(r,a,b,value,na,nb));
  return range_cases(g,ia,from_b,range_cases(finite,ib,from_a,from_min));
}

static Theorem normalized_ite(const Ranges *r,Symbol condition,Symbol left,Symbol right,Theorem a,Theorem b) {
  Theorem push=fol_ite_argument(r->norm,condition,left,right,X,false);
  return range_chain(push,ite_rewrite(proof_refl(condition),a,b));
}

static Theorem endpoint_view(const Ranges *r,Theorem meet,Symbol getter,Symbol output,Theorem normal) {
  Theorem project=proof_diagonal_congruence(getter,meet);
  project=range_chain(project,fol_equal(unary(getter,get_thm(meet)->f),output));
  return range_chain(proof_diagonal_congruence(r->norm,project),normal);
}

static Theorem range_meet_fits(const Ranges *r,Symbol meet,Symbol left,Symbol right,Symbol observation) {
  Symbol value=unary(r->norm,observation),la=lo(r,left),lb=lo(r,right),ha=hi(r,left),hb=hi(r,right),z=boolean.False;
  Symbol high=term(r->lt,la,lb),low=term(r->lt,ha,hb),ia=eq_value(ha,z),ib=eq_value(hb,z);
  Symbol maximum=ite(high,lb,la),minimum=ite(low,ha,hb),upper=ite(ib,ha,minimum);
  Theorem la_norm=range_exact(named(r,"to-nat-idempotent",unary(boolean.P0,left),Y,true));
  Theorem lb_norm=range_exact(named(r,"to-nat-idempotent",unary(boolean.P0,right),Y,true));
  Theorem ha_norm=range_exact(named(r,"to-nat-idempotent",unary(boolean.P1,left),Y,true));
  Theorem hb_norm=range_exact(named(r,"to-nat-idempotent",unary(boolean.P1,right),Y,true));
  Theorem normalize_lo=normalized_ite(r,high,lb,la,lb_norm,la_norm);
  Theorem normalize_min=normalized_ite(r,low,ha,hb,ha_norm,hb_norm);
  Theorem normalize_hi=normalized_ite(r,ib,ha,minimum,ha_norm,normalize_min);
  normalize_hi=normalized_ite(r,ia,hb,upper,hb_norm,normalize_hi);
  Theorem definition=opened(meet,left,right);
  Theorem meet_lo=endpoint_view(r,definition,boolean.P0,maximum,normalize_lo);
  Theorem meet_hi=endpoint_view(r,definition,boolean.P1,ite(ia,hb,upper),normalize_hi);
  Theorem lower=proof_diagonal_congruence(boolean.Not,proof_congruence(r->lt,proof_refl(value),meet_lo));
  Theorem hi_zero=proof_congruence(equality_axioms.Eq,meet_hi,proof_refl(z));
  Theorem hi_observation=proof_congruence(r->lt,proof_refl(value),meet_hi);
  Theorem upper_value=proof_congruence(boolean.Or,hi_zero,hi_observation);
  Symbol box=term(meet,left,right);
  Theorem lhs=range_chain(opened(r->contains,box,observation),proof_congruence(boolean.And,lower,upper_value));
  Theorem lowers=range_exact(logic_close(lower_tests(r,la,lb,value)));
  Theorem uppers=range_exact(logic_close(upper_tests(r,ha,hb,value)));
  lhs=range_chain(lhs,proof_congruence(boolean.And,lowers,uppers));
  Symbol a_test=no(term(r->lt,value,la)),b_test=no(term(r->lt,value,lb));
  Symbol c_test=upper_test(r,ha,value),d_test=upper_test(r,hb,value);
  const Symbol atoms[]={a_test,b_test,c_test,d_test};
  Theorem associate=boolean_equation(both(both(a_test,b_test),both(c_test,d_test)),
    both(both(a_test,c_test),both(b_test,d_test)),4,atoms);
  lhs=range_chain(lhs,associate);
  return range_chain(lhs,proof_congruence(boolean.And,proof_symm(opened(r->contains,left,observation)),
    proof_symm(opened(r->contains,right,observation))));
}

static Theorem cut_interval_with_floor(const Ranges *r,Symbol cut,Symbol obs,bool lower,Symbol floor) {
  Symbol z=boolean.False,value=unary(r->norm,obs),native=require_natural_successor(r->s);
  Symbol next=unary(native,X),boundary=unary(native,cut);
  Theorem normalized_zero=four_color_structural_law(r->s,"nat-normal-zero",unary(r->norm,z),z);
  Theorem normalized_cut=four_color_structural_law(r->s,"nat-normal-successor",unary(r->norm,next),next);
  normalized_cut=proof_equation(proof_template_instantiate(normalized_cut,cut,Y));
  Symbol first=lower?floor:boundary,second=lower?boundary:z,box=pair(first,second);
  Theorem lo=fol_equal(unary(r->norm,unary(boolean.P0,box)),unary(r->norm,first));
  Theorem hi=fol_equal(unary(r->norm,unary(boolean.P1,box)),unary(r->norm,second));
  if(!lower||floor==z)lo=range_chain(lo,lower?normalized_zero:normalized_cut);
  hi=range_chain(hi,lower?normalized_cut:normalized_zero);
  Theorem lower_bound=proof_diagonal_congruence(boolean.Not,proof_congruence(r->lt,proof_refl(value),lo));
  Theorem upper_limit=proof_congruence(equality_axioms.Eq,hi,proof_refl(z));
  Theorem upper_bound=proof_congruence(r->lt,proof_refl(value),hi);
  if(lower) {
    if(floor==z){
      Theorem below_zero=range_chain(opened(r->lt,value,z),proof_congruence(sets.In,proof_refl(value),normalized_zero));
      below_zero=range_chain(below_zero,set_empty(value));
      lower_bound=range_chain(lower_bound,proof_diagonal_congruence(boolean.Not,below_zero));
      lower_bound=range_chain(lower_bound,bool_evaluate(no(z)));
    }
    Theorem finite=four_color_structural_law(r->s,"eq-successor-zero",eq_value(next,z),z);
    finite=proof_equation(proof_template_instantiate(finite,cut,Y));
    upper_limit=range_chain(upper_limit,finite);
  } else upper_limit=range_chain(upper_limit,proof_symm(proof_equation(eq_reflexive(z))));
  Theorem all=range_chain(opened(r->contains,box,obs),proof_congruence(boolean.And,lower_bound,
    proof_congruence(boolean.Or,upper_limit,upper_bound)));
  Symbol below=term(r->lt,value,boundary),chosen=lower?below:no(below);
  Symbol lower_test=term(r->lt,value,floor==z?z:unary(r->norm,floor));
  if(lower&&floor!=z)chosen=both(no(lower_test),below);
  const Symbol atoms[]={below,lower_test};
  return range_chain(all,boolean_equation(get_thm(all)->f,chosen,2,atoms));
}

static Theorem cut_interval(const Ranges *r,Symbol cut,Symbol obs,bool lower){
  return cut_interval_with_floor(r,cut,obs,lower,boolean.False);
}

static Theorem cut_coverage(const Ranges *r,Symbol box,Symbol cut,Symbol obs) {
  Symbol z=boolean.False,meet=four_color_parts_require(r->s,PT_MEET);
  Symbol boundary=unary(require_natural_successor(r->s),cut),low=pair(z,boundary),high=pair(boundary,z);
  Symbol fit=term(r->contains,box,obs),inside=term(r->lt,unary(r->norm,obs),boundary);
  Symbol intervals[]={low,high},side[]={inside,no(inside)},ranges[]={term(meet,box,low),term(meet,box,high)};
  Symbol result[]={term(r->contains,ranges[0],obs),term(r->contains,ranges[1],obs)};
  Theorem answer[2];
  for(unsigned i=0;i<2;++i) {
    Symbol h=both(fit,side[i]);
    Theorem cut_fit=fol_rewrite_reverse(logic_extract(h,side[i]),cut_interval(r,cut,obs,i==0));
    Theorem fits=bool_implications_conjoin(logic_extract(h,fit),cut_fit);
    Theorem both_fit=range_exact(four_color_finitary_fact(r->s,"degree-range-meet-fits",pair(box,intervals[i]),obs));
    answer[i]=logic_or_intro(fol_rewrite_reverse(fits,both_fit),result[1-i],i!=0);
  }
  return range_cases(fit,inside,answer[0],answer[1]);
}
