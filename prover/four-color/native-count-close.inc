bool four_color_native_count_close_available(const char *name) {
  return !strcmp(name,"guard-count-close")||!strcmp(name,"guard-mixed-close");
}

Theorem four_color_native_count_close(DefinitionState *s,const char *name,Symbol lhs,Symbol rhs) {
  ScratchMark mark=theory_scratch_mark();
  bool mixed=!strcmp(name,"guard-mixed-close");
  Symbol local=mixed?require_local_mixed_count_upper(s):require_local_count_upper(s);
  Symbol choose=mixed?require_local_mixed_pattern_witness(s):require_local_guarded_pattern_witness(s);
  Symbol count=mixed?require_local_mixed_pattern_count(s):require_local_pattern_count(s);
  Symbol upper=require_pattern_count_upper(s),norm=require_to_nat(s),lt=four_color_structure_require(s,SC_LT);
  Charge c={.s=s,.allows=require_local_state_allows(s),.fit=four_color_parts_require(s,PT_FIT)};
  (void)four_color_finitary_fact(s,"part-fit-rows",X,Y);

  FolOperator operators[]={{local,0,2},{choose,0,2},{count,0,2},{upper,0,2},{norm,0,1},
    {c.allows,0,2},{c.fit,0,2},{require_list_length(s),0,1},
    {lt,0,2},{four_color_local_bound_require(s,LB_FIT_COUNT),0,2}};
  FolFold folds[sizeof operators/sizeof *operators];
  fol_operators_begin(folds,sizeof folds/sizeof *folds,operators);
  ThmBody original=view(lhs,local),point=view(rhs,boolean.Impl),allowed=view(point.x,c.allows);
  ThmBody witness=view(allowed.y,choose);
  Theorem definition=opened(local,original.x,original.y);
  ThmBody all=view(get_thm(definition)->f,quantifiers.AllImpl);
  Theorem dual=quant_bounded_all_duality(all.x,all.y),failure=quant_exists_and_definition(all.x,no(all.y));
  Symbol body=view(get_thm(failure)->f,quantifiers.Exists).x;
  Theorem at_choice=quant_exists_witness(body);
  Theorem declared=opened(witness.f,witness.x,witness.y);
  Symbol actual=quant_choice(body);
  Theorem same=chain(declared,fol_equal(get_thm(declared)->f,actual));
  Theorem evaluation=fol_value(allowed.y,body);
  Theorem at_observation=proof_congruence(context.Let,proof_symm(same),proof_refl(body));
  at_observation=chain(at_observation,evaluation);
  Theorem yes=proof_refl(boolean.True),no_case=proof_refl(boolean.False);
  at_choice=chain(at_choice,ite_rewrite(at_observation,yes,no_case));

  ThmBody claim=view(point.y,upper);
  Theorem allow_round=rounded(&c,allowed.x,allowed.y);
  Theorem compare=opened(upper,claim.x,claim.y);
  Symbol test=both(point.x,no(point.y));
  Theorem raw=proof_refl(test);
  if(!mixed) {
    ThmBody comparison=view(view(get_thm(compare)->f,boolean.Not).x,lt);
    ThmBody fitted=view(comparison.y,count);
    Theorem counted=proof_congruence(lt,proof_refl(comparison.x),opened(count,fitted.x,fitted.y));
    Theorem expose=chain(compare,proof_diagonal_congruence(boolean.Not,counted));
    raw=proof_congruence(boolean.And,proof_refl(point.x),proof_diagonal_congruence(boolean.Not,expose));
  }
  Symbol expanded=get_thm(raw)->f;
  Theorem round_compare=guarded_round_value(compare);
  Theorem negative=chain(proof_diagonal_congruence(boolean.Not,round_compare),proof_symm(ite_round_not(point.y)));
  Theorem round_test=proof_congruence(boolean.And,allow_round,negative);
  round_test=chain(round_test,proof_symm(ite_round_boolean(boolean.And,point.x,no(point.y))));
  Theorem expected=chain(fol_equal(get_thm(evaluation)->f,expanded),proof_symm(raw));
  at_choice=chain(at_choice,ite_rewrite(expected,yes,no_case));
  at_choice=chain(at_choice,proof_symm(round_test));
  Theorem result=chain(definition,dual);
  result=chain(result,proof_diagonal_congruence(boolean.Not,chain(failure,at_choice)));
  result=chain(result,proof_symm(bool_implies_not_and(point.x,point.y)));
  result=chain(fol_equal(lhs,get_thm(result)->out),result);
  result=chain(result,fol_equal(get_thm(result)->f,rhs));
  fol_operators_end(folds,sizeof folds/sizeof *folds);
  return theory_scratch_return(mark,result);
}
