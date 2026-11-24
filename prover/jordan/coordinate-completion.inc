/* Strong natural induction on the finite upper tail. The induction hypothesis
   carries an arbitrary partial walk, allowing append rather than prepend. */
static Symbol coordinate_completion_guard(Symbol w,Symbol target,Symbol s) {
  return term(boolean.And,term(require_coordinate_walk(topology_state),w,s),term(boolean.And,set_in(target,s),term(require_real_le(topology_state),unary(require_walk_end(topology_state),w),target)));
}
static Symbol coordinate_completion_result(Symbol w,Symbol target,Symbol s) {
  return quant_exists_and(term(require_coordinate_walk(topology_state),context.Bvar0,ctx_lift(s)),term(boolean.And,eq_value(unary(require_walk_start(topology_state),context.Bvar0),ctx_lift(unary(require_walk_start(topology_state),w))),eq_value(unary(require_walk_end(topology_state),context.Bvar0),ctx_lift(target))));
}
static Symbol coordinate_tail_count(Symbol w,Symbol s) {
  return unary(require_cardinality(topology_state),term(require_upper_coordinates(topology_state),unary(require_walk_end(topology_state),w),s));
}
static Symbol coordinate_completion_property(Symbol count,Symbol s) {
  Symbol w=unary(boolean.P0,context.Bvar0),target=unary(boolean.P1,context.Bvar0),set=ctx_lift(s);
  Symbol premise=term(boolean.And,coordinate_completion_guard(w,target,set),eq_value(coordinate_tail_count(w,set),ctx_lift(count)));
  return quant_all_implies(premise,coordinate_completion_result(w,target,set));
}
static Theorem complete_coordinate_walk(void) {
  const char *deps[]={"coordinate-walk-endpoints","advance-coordinate-walk","next-coordinate-upper-bound","finite-upper-coordinates"};for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-induction"));require_set_theory_theorem(topology_state,set_theory_challenge("successor-membership"));
  require_real_theorem(topology_state,real_challenge("real-le-antisymmetric"));require_real_theorem(topology_state,real_challenge("real-normalize"));require_real_theorem(topology_state,real_challenge("real-set-membership"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edges[3],extra[5],more[5];topology_coordinate_walk_scopes(folds,coordinates,axis,walk,edges,extra);
  Symbol ops[]={require_cardinality(topology_state),require_upper_coordinates(topology_state),require_advance_coordinate_walk(topology_state),require_finite(topology_state),require_natural(topology_state)};
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol s=unary(boolean.P0,Y),target=unary(boolean.P1,Y),finite=ops[3],le=require_real_le(topology_state),lt=require_real_less(topology_state),end=require_walk_end(topology_state),start=require_walk_start(topology_state),coord=require_coordinate_walk(topology_state);
  Symbol outer=unary(finite,s),predicate=coordinate_completion_property(context.Bvar0,ctx_lift(s));
  Theorem law=topology_walk_set_truth("nat-induction",predicate,predicate);ThmBody statement=topology_application(get_thm(law)->f,boolean.Impl);
  Symbol stepAll=statement.x,k=fol_witness(stepAll,false);ThmBody step=topology_application(get_thm(fol_evaluate(k,fol_body(stepAll,false)))->f,boolean.Impl),imp=topology_application(step.y,boolean.Impl);
  Symbol h=term(boolean.And,outer,step.x),ihguard=term(boolean.And,h,imp.x),all=imp.y,q=fol_witness(all,false),w=unary(boolean.P0,q),b=unary(boolean.P1,q),a=unary(end,w);
  ThmBody at=topology_application(get_thm(fol_evaluate(q,fol_body(all,false)))->f,boolean.Impl);Symbol g=term(boolean.And,ihguard,at.x);
  Symbol localGuard=term(boolean.And,coordinate_completion_guard(w,b,s),eq_value(coordinate_tail_count(w,s),k));
  Theorem given=topology_matched(logic_and_right(logic_assume(g)),localGuard),requirements=logic_and_left(given),cw=logic_and_left(requirements),rest=logic_and_right(requirements),member=logic_and_left(rest),upper=logic_and_right(rest);
  Theorem parts=logic_rewrite(cw,topology_opened(coord,w,s)),typed=logic_and_left(logic_and_right(parts));
  Theorem am=logic_and_right(topology_implication("coordinate-walk-endpoints",w,s,cw));
  Theorem ar=logic_rewrite(topology_subset_member(a,s,require_real_set(topology_state),typed,am),real_eq("real-set-membership",a,a));
  Theorem br=logic_rewrite(topology_subset_member(b,s,require_real_set(topology_state),typed,member),real_eq("real-set-membership",b,b));
  Symbol condition=term(le,b,a),yes=term(boolean.And,g,condition),no=term(boolean.And,g,unary(boolean.Not,condition)),result=coordinate_completion_result(w,b,s);
  Theorem equal=logic_rewrite(bool_implications_conjoin(logic_weaken(yes,upper),logic_and_right(logic_assume(yes))),real_eq("real-le-antisymmetric",a,b));
  equal=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(real_fixed(a,logic_weaken(yes,ar))),equal),real_fixed(b,logic_weaken(yes,br)));
  Theorem self=logic_from_truth(yes,proof_equation(eq_reflexive(unary(start,w))));
  Theorem finished=fol_exists_intro(result,w,bool_implications_conjoin(logic_weaken(yes,cw),bool_implications_conjoin(self,equal)));
  Theorem strict=logic_rewrite_reverse(logic_and_right(logic_assume(no)),topology_opened(lt,a,b));
  Theorem above=logic_rewrite_reverse(bool_implications_conjoin(logic_weaken(no,member),strict),upper_coordinate_member(b,a,s));
  Theorem nonempty=set_member_nonempty(term(ops[1],a,s),b,above),fin=logic_extract(no,outer);
  Theorem progress=topology_implication("advance-coordinate-walk",w,s,bool_implications_conjoin(fin,bool_implications_conjoin(logic_weaken(no,cw),nonempty)));
  Symbol nextWalk=term(ops[2],w,s),nextEnd=unary(end,nextWalk),small=coordinate_tail_count(nextWalk,s);
  Theorem nextValid=logic_and_left(progress),tail=logic_and_right(progress),startSame=logic_and_left(tail),nextInfo=logic_and_right(tail),adjacent=logic_and_left(nextInfo),measure=logic_and_right(nextInfo),decrement=logic_and_right(measure);
  Theorem bounded=topology_implication("next-coordinate-upper-bound",term(boolean.Pair,a,nextEnd),term(boolean.Pair,s,b),bool_implications_conjoin(adjacent,bool_implications_conjoin(logic_weaken(no,member),strict)));
  Theorem successorSame=topology_equal_chain(logic_eq_symmetry(decrement),logic_weaken(no,logic_and_right(given)));
  Theorem smallSelf=logic_from_truth(no,proof_equation(eq_reflexive(small))),inSuccessor=logic_rewrite_reverse(logic_or_intro(smallSelf,set_in(small,small),true),topology_exact_truth(topology_walk_set_truth("successor-membership",small,small)));
  Theorem transport=topology_guarded_argument(sets.In,successorSame,small,true);
  Theorem smaller=logic_eq_rewrite(topology_matched(inSuccessor,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem ih=logic_weaken(no,logic_and_right(logic_assume(ihguard)));
  Theorem specialized=logic_apply(fol_all_eliminate(ih,small),smaller);
  specialized=fol_all_eliminate(specialized,term(boolean.Pair,nextWalk,b));
  Theorem args=bool_implications_conjoin(bool_implications_conjoin(nextValid,bool_implications_conjoin(logic_weaken(no,member),bounded)),smallSelf);
  specialized=logic_apply(specialized,topology_matched(args,topology_application(get_thm(specialized)->y,boolean.Impl).x));
  Symbol completed=fol_witness(get_thm(specialized)->y,true);Theorem chosen=fol_exists_eliminate(specialized),ends=logic_and_right(chosen);
  Theorem actualStart=topology_equal_chain(logic_and_left(ends),startSame);
  Theorem advanced=fol_exists_intro(result,completed,bool_implications_conjoin(logic_and_left(chosen),bool_implications_conjoin(actualStart,logic_and_right(ends))));
  Theorem cases=logic_from_truth(g,boolean_tautology(term(boolean.Or,condition,unary(boolean.Not,condition)),1,&condition));
  Theorem complete=logic_or_cases(cases,finished,advanced);
  Theorem each=fol_all_intro(all,logic_curry(topology_matched(complete,at.y)));
  Theorem steps=fol_all_intro(stepAll,logic_curry(logic_curry(each)));
  Theorem induction=logic_apply(logic_from_truth(outer,law),steps);
  Symbol finalGuard=term(boolean.And,outer,coordinate_completion_guard(X,target,s)),count=coordinate_tail_count(X,s);
  Theorem finalGiven=logic_assume(finalGuard),finiteTail=topology_implication("finite-upper-coordinates",unary(end,X),s,logic_and_left(finalGiven));
  Theorem countNat=logic_rewrite(finiteTail,topology_opened(finite,term(ops[1],unary(end,X),s),term(ops[1],unary(end,X),s)));
  Theorem instantiated=logic_apply(fol_all_eliminate(logic_weaken(finalGuard,induction),count),countNat);
  instantiated=fol_all_eliminate(instantiated,term(boolean.Pair,X,target));
  Theorem premise=bool_implications_conjoin(logic_and_right(finalGiven),logic_from_truth(finalGuard,proof_equation(eq_reflexive(count))));
  Theorem answer=logic_apply(instantiated,topology_matched(premise,topology_application(get_thm(instantiated)->y,boolean.Impl).x));
  answer=walk_finish("complete-coordinate-walk",answer);
  for(int i=4;i>=0;--i)fol_fold_end(more+i);
  topology_coordinate_walk_end(folds,coordinates,axis,walk,edges,extra);return answer;
}
static Theorem finite_coordinate_walk(void) {
  require_topology_theorem(topology_state,jordan_challenge("complete-coordinate-walk"));require_topology_theorem(topology_state,jordan_challenge("zero-coordinate-walk"));require_topology_theorem(topology_state,jordan_challenge("zero-walk-endpoints"));require_complex_theorem(topology_state,complex_challenge("cpx-normalize"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],edges[3],extra[5],finiteFold;topology_coordinate_walk_scopes(folds,coordinates,axis,walk,edges,extra);
  Symbol finite=require_finite(topology_state);proof_recipes_add_constructor(finite);fol_fold_begin(&finiteFold,finite);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),w=unary(require_zero_walk(topology_state),a),le=require_real_le(topology_state),coord=require_coordinate_walk(topology_state),start=require_walk_start(topology_state),end=require_walk_end(topology_state);
  Symbol g=term(boolean.And,unary(finite,Y),term(boolean.And,set_subset(Y,require_real_set(topology_state)),term(boolean.And,term(boolean.And,set_in(a,Y),set_in(b,Y)),term(le,a,b))));
  Theorem given=logic_assume(g),rest=logic_and_right(given),tail=logic_and_right(rest),members=logic_and_left(tail),typed=logic_and_left(rest);
  Theorem initial=topology_implication("zero-coordinate-walk",a,Y,bool_implications_conjoin(logic_and_left(members),typed));
  Theorem ar=topology_subset_member(a,Y,require_real_set(topology_state),typed,logic_and_left(members));
  Theorem ac=topology_subset_member(a,require_real_set(topology_state),require_complex_set(topology_state),logic_from_truth(g,reals_subset_complexes()),ar),fixed=complex_fixed(a,ac);
  Theorem ends=logic_from_truth(g,topology_truth("zero-walk-endpoints",a,a)),startSame=topology_equal_chain(logic_and_left(ends),fixed),endSame=topology_equal_chain(logic_and_right(ends),fixed);
  Theorem transport=topology_guarded_argument(le,logic_eq_symmetry(endSame),b,false);
  Theorem bounded=logic_eq_rewrite(topology_matched(logic_and_right(tail),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem complete=topology_implication("complete-coordinate-walk",w,term(boolean.Pair,Y,b),bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(initial,bool_implications_conjoin(logic_and_right(members),bounded))));
  Symbol witness=fol_witness(get_thm(complete)->y,true);Theorem at=fol_exists_eliminate(complete),endpoints=logic_and_right(at),first=topology_equal_chain(logic_and_left(endpoints),startSame);
  Symbol result=quant_exists_and(term(coord,context.Bvar0,ctx_lift(Y)),term(boolean.And,eq_value(unary(start,context.Bvar0),ctx_lift(a)),eq_value(unary(end,context.Bvar0),ctx_lift(b))));
  Theorem answer=fol_exists_intro(result,witness,bool_implications_conjoin(logic_and_left(at),bool_implications_conjoin(first,logic_and_right(endpoints))));
  answer=walk_finish("finite-coordinate-walk",answer);
  fol_fold_end(&finiteFold);topology_coordinate_walk_end(folds,coordinates,axis,walk,edges,extra);return answer;
}
