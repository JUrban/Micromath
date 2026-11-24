/* Finite coordinate refinement starts with a least larger coordinate. */
static void finite_grid_scopes(FolFold opens[4],FolFold order[4],FolFold grid[4]) {
  finite_order_scopes(opens,order);
  Symbol ops[]={require_upper_coordinates(topology_state),require_following_coordinate(topology_state),require_next_coordinate(topology_state),require_real_less(topology_state)};
  for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(grid+i,ops[i]);}
}
static void finite_grid_end(FolFold opens[4],FolFold order[4],FolFold grid[4]) {
  for(int i=3;i>=0;--i)fol_fold_end(grid+i);
  finite_order_end(opens,order);
}
static Theorem upper_coordinate_member_schema(Symbol point,Symbol threshold,Symbol set) {
  FolFold opens[4],order[4],grid[4];finite_grid_scopes(opens,order,grid);
  Theorem def=topology_opened(require_upper_coordinates(topology_state),threshold,set);ThmBody selection=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem t=topology_chain(proof_congruence(sets.In,proof_refl(point),def),set_select_membership(point,selection.x,selection.y));
  t=topology_chain(t,proof_congruence(boolean.And,proof_refl(set_in(point,set)),fol_evaluate(point,selection.y)));
  finite_grid_end(opens,order,grid);return t;
}
static Theorem upper_coordinate_member(Symbol point,Symbol threshold,Symbol set) {
  const ProofRecipe r={.library=true,.name="geometry upper coordinates membership.v2",.arity=3,.equation=true,.derive=upper_coordinate_member_schema};
  return proof_recipe_apply(&r,point,threshold,set);
}
static Theorem upper_coordinates_membership(void) {
  return eq_introduce(upper_coordinate_member(unary(boolean.P1,X),unary(boolean.P0,X),Y));
}
static Theorem next_coordinate_from_least(void) {
  FolFold opens[4],order[4],grid[4];finite_grid_scopes(opens,order,grid);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),upper=term(require_upper_coordinates(topology_state),a,Y),least=require_real_least(topology_state),lt=require_real_less(topology_state),next=require_next_coordinate(topology_state);
  Symbol g=term(boolean.And,unary(require_real(topology_state),a),term(boolean.And,set_in(a,Y),term(least,b,upper)));
  Theorem given=logic_assume(g),rest=logic_and_right(given),min=logic_rewrite(logic_and_right(rest),topology_opened(least,b,upper));
  Theorem bm=logic_rewrite(logic_and_left(logic_and_right(min)),upper_coordinate_member(b,a,Y));
  Theorem def=topology_opened(next,X,Y);Symbol all=topology_application(topology_application(topology_application(get_thm(def)->f,boolean.And).y,boolean.And).y,boolean.And).y;
  Symbol z=fol_witness(all,false),h=term(boolean.And,g,set_in(z,Y)),between=term(boolean.And,term(lt,a,z),term(lt,z,b)),k=term(boolean.And,h,between);
  Theorem zm=logic_rewrite_reverse(bool_implications_conjoin(logic_extract(k,set_in(z,Y)),logic_and_left(logic_and_right(logic_assume(k)))),upper_coordinate_member(z,a,Y));
  Theorem lower=logic_apply(fol_all_eliminate(logic_weaken(k,logic_and_right(logic_and_right(min))),z),zm);
  Theorem denied=logic_rewrite_reverse(lower,not_less(z,b));
  Theorem no=topology_negate_after_contradiction(logic_contradiction(logic_and_right(logic_and_right(logic_assume(k))),denied,boolean.False));
  Theorem gap=fol_all_intro(all,logic_curry(no));
  Theorem pieces=bool_implications_conjoin(bool_implications_conjoin(logic_and_left(given),logic_and_left(min)),bool_implications_conjoin(bool_implications_conjoin(logic_and_left(rest),logic_and_left(bm)),bool_implications_conjoin(logic_and_right(bm),gap)));
  Theorem result=logic_rewrite_reverse(topology_matched(pieces,get_thm(def)->f),def);finite_grid_end(opens,order,grid);return result;
}
static Theorem finite_next_coordinate(void) {
  require_topology_theorem(topology_state,jordan_challenge("finite-real-minimum"));require_topology_theorem(topology_state,jordan_challenge("next-coordinate-from-least"));
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-subset"));require_real_theorem(topology_state,real_challenge("real-set-membership"));
  FolFold opens[4],order[4],grid[4];finite_grid_scopes(opens,order,grid);
  Symbol upper=term(require_upper_coordinates(topology_state),X,Y),finite=require_finite(topology_state),reals=require_real_set(topology_state);
  Symbol g=term(boolean.And,unary(finite,Y),term(boolean.And,set_subset(Y,reals),term(boolean.And,set_in(X,Y),unary(boolean.Not,eq_value(upper,boolean.False)))));
  Theorem given=logic_assume(g),rest=logic_and_right(given),tail=logic_and_right(rest);
  Theorem def=topology_opened(require_upper_coordinates(topology_state),X,Y);ThmBody selection=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem subset=topology_chain(proof_equation(set_select_subset(selection.x,selection.y)),proof_congruence(sets.Subset,proof_symm(def),proof_refl(Y)));
  Theorem usub=logic_from_truth(g,subset),typed=topology_subset_chain(upper,Y,reals,usub,logic_and_left(rest));
  Theorem law=topology_cardinal_truth("finite-subset",upper,Y),fin=logic_apply(logic_from_truth(g,law),bool_implications_conjoin(logic_and_left(given),usub));
  Theorem min=topology_implication("finite-real-minimum",upper,upper,bool_implications_conjoin(fin,bool_implications_conjoin(typed,logic_and_right(tail))));
  Theorem following=topology_opened(require_following_coordinate(topology_state),X,Y);
  min=logic_eq_rewrite(min,topology_guarded_argument(require_real_least(topology_state),topology_exact_under(g,proof_symm(following)),upper,false));
  Theorem real=logic_rewrite(topology_subset_member(X,Y,reals,logic_and_left(rest),logic_and_left(tail)),real_eq("real-set-membership",X,X));
  Theorem result=topology_implication("next-coordinate-from-least",term(boolean.Pair,X,term(require_following_coordinate(topology_state),X,Y)),Y,bool_implications_conjoin(real,bool_implications_conjoin(logic_and_left(tail),min)));
  finite_grid_end(opens,order,grid);return result;
}
static Theorem finite_next_coordinate_bounded(void) {
  require_topology_theorem(topology_state,jordan_challenge("finite-next-coordinate"));require_topology_theorem(topology_state,jordan_challenge("next-coordinate-upper-bound"));
  FolFold opens[4],order[4],grid[4];finite_grid_scopes(opens,order,grid);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),upper=term(require_upper_coordinates(topology_state),a,Y),c=term(require_following_coordinate(topology_state),a,Y),lt=require_real_less(topology_state);
  Symbol g=term(boolean.And,unary(require_finite(topology_state),Y),term(boolean.And,set_subset(Y,require_real_set(topology_state)),term(boolean.And,term(boolean.And,set_in(a,Y),set_in(b,Y)),term(lt,a,b))));
  Theorem given=logic_assume(g),rest=logic_and_right(given),tail=logic_and_right(rest),members=logic_and_left(tail);
  Theorem bm=logic_rewrite_reverse(bool_implications_conjoin(logic_and_right(members),logic_and_right(tail)),upper_coordinate_member(b,a,Y));
  Theorem nonempty=set_member_nonempty(upper,b,bm);
  Theorem next=topology_implication("finite-next-coordinate",a,Y,bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(logic_and_left(rest),bool_implications_conjoin(logic_and_left(members),nonempty))));
  Theorem bound=topology_implication("next-coordinate-upper-bound",term(boolean.Pair,a,c),term(boolean.Pair,Y,b),bool_implications_conjoin(next,bool_implications_conjoin(logic_and_right(members),logic_and_right(tail))));
  Theorem result=bool_implications_conjoin(next,bound);finite_grid_end(opens,order,grid);return result;
}
/* Exact removal, not merely strict inclusion: later finite induction can
   advance along adjacent coordinates without recounting the original set. */
static Theorem next_coordinate_tail(void) {
  require_topology_theorem(topology_state,jordan_challenge("next-coordinate-upper-bound"));require_real_theorem(topology_state,real_challenge("real-set-membership"));require_real_theorem(topology_state,real_challenge("real-le-antisymmetric"));require_real_theorem(topology_state,real_challenge("real-normalize"));
  FolFold opens[4],order[4],grid[4];finite_grid_scopes(opens,order,grid);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),upper=require_upper_coordinates(topology_state),lt=require_real_less(topology_state),reals=require_real_set(topology_state),u=term(upper,a,Y),v=term(upper,b,Y),joined=set_union2(v,set_singleton(b));
  Symbol g=term(boolean.And,term(require_next_coordinate(topology_state),X,Y),set_subset(Y,reals));
  Theorem given=logic_assume(g),next=logic_and_left(given),parts=logic_rewrite(next,topology_opened(require_next_coordinate(topology_state),X,Y)),rest=logic_and_right(parts),types=logic_and_left(parts),ab=logic_and_left(logic_and_right(rest));
  Symbol z=set_subset_witness(u,joined),h=term(boolean.And,g,set_in(z,u));
  Theorem at=logic_rewrite(logic_and_right(logic_assume(h)),upper_coordinate_member(z,a,Y));
  Theorem bz=topology_implication("next-coordinate-upper-bound",X,term(boolean.Pair,Y,z),bool_implications_conjoin(logic_weaken(h,next),at));
  Symbol condition=term(lt,b,z),yes=term(boolean.And,h,condition),no=term(boolean.And,h,unary(boolean.Not,condition));
  Theorem first=logic_rewrite_reverse(bool_implications_conjoin(logic_weaken(yes,logic_and_left(at)),logic_and_right(logic_assume(yes))),upper_coordinate_member(z,b,Y));
  first=logic_or_intro(first,eq_value(z,b),false);
  Theorem zb=logic_rewrite(logic_and_right(logic_assume(no)),not_less(b,z));
  Theorem equal=logic_rewrite(bool_implications_conjoin(zb,logic_weaken(no,bz)),real_eq("real-le-antisymmetric",z,b));
  Theorem zr=logic_rewrite(topology_subset_member(z,Y,reals,logic_weaken(no,logic_and_right(given)),logic_weaken(no,logic_and_left(at))),real_eq("real-set-membership",z,z));
  equal=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(real_fixed(z,zr)),equal),real_fixed(b,logic_weaken(no,logic_and_right(types))));
  Theorem second=logic_or_intro(equal,set_in(z,v),true);
  Theorem cases=logic_from_truth(h,boolean_tautology(term(boolean.Or,condition,unary(boolean.Not,condition)),1,&condition));
  Theorem forward=set_subset_intro(u,joined,logic_curry(logic_rewrite_reverse(logic_or_cases(cases,first,second),set_insert_membership(z,v,b))));
  z=set_subset_witness(joined,u);h=term(boolean.And,g,set_in(z,joined));
  cases=logic_rewrite(logic_and_right(logic_assume(h)),set_insert_membership(z,v,b));
  yes=term(boolean.And,h,set_in(z,v));no=term(boolean.And,h,eq_value(z,b));
  at=logic_rewrite(logic_and_right(logic_assume(yes)),upper_coordinate_member(z,b,Y));
  Theorem az=topology_weak_strict(a,b,z,topology_strict_to_weak(a,b,logic_weaken(yes,ab)),logic_and_right(at));
  first=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(at),az),upper_coordinate_member(z,a,Y));
  Theorem bm=logic_rewrite_reverse(bool_implications_conjoin(logic_weaken(no,logic_and_right(logic_and_left(rest))),logic_weaken(no,ab)),upper_coordinate_member(b,a,Y));
  Theorem transport=topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(logic_assume(no))),u,false);
  second=logic_eq_rewrite(topology_matched(bm,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem backward=set_subset_intro(joined,u,logic_curry(logic_or_cases(cases,first,second)));
  equal=logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(u,joined));
  Theorem absent=logic_rewrite_reverse(logic_from_truth(g,le_reflexive(b)),not_less(b,b));
  Symbol member=set_in(b,Y),strict=term(lt,b,b),atoms[]={member,strict};
  Theorem exclusion=boolean_tautology(term(boolean.Impl,unary(boolean.Not,strict),unary(boolean.Not,term(boolean.And,member,strict))),2,atoms);
  absent=logic_apply(logic_from_truth(g,exclusion),absent);
  absent=logic_rewrite_reverse(absent,proof_diagonal_congruence(boolean.Not,upper_coordinate_member(b,b,Y)));
  Theorem result=bool_implications_conjoin(equal,absent);finite_grid_end(opens,order,grid);return result;
}
static Theorem finite_upper_coordinates(void) {
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-subset"));
  FolFold opens[4],order[4],grid[4];finite_grid_scopes(opens,order,grid);
  Symbol upper=term(require_upper_coordinates(topology_state),X,Y),g=unary(require_finite(topology_state),Y);
  Theorem def=topology_opened(require_upper_coordinates(topology_state),X,Y);ThmBody selection=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem subset=topology_chain(proof_equation(set_select_subset(selection.x,selection.y)),proof_congruence(sets.Subset,proof_symm(def),proof_refl(Y)));
  Theorem result=logic_apply(logic_from_truth(g,topology_cardinal_truth("finite-subset",upper,Y)),bool_implications_conjoin(logic_assume(g),logic_from_truth(g,subset)));
  finite_grid_end(opens,order,grid);return result;
}
static Theorem next_coordinate_cardinality(void) {
  require_topology_theorem(topology_state,jordan_challenge("next-coordinate-tail"));require_topology_theorem(topology_state,jordan_challenge("finite-upper-coordinates"));require_cardinal_theorem(topology_state,cardinal_challenge("finite-insert"));
  FolFold opens[4],order[4],grid[4],cardfold;finite_grid_scopes(opens,order,grid);
  Symbol card=require_cardinality(topology_state);proof_recipes_add_constructor(card);fol_fold_begin(&cardfold,card);
  Symbol b=unary(boolean.P1,X),v=term(require_upper_coordinates(topology_state),b,Y),finite=require_finite(topology_state);
  Symbol g=term(boolean.And,unary(finite,Y),term(boolean.And,set_subset(Y,require_real_set(topology_state)),term(require_next_coordinate(topology_state),X,Y)));
  Theorem given=logic_assume(g),rest=logic_and_right(given),vf=topology_implication("finite-upper-coordinates",b,Y,logic_and_left(given));
  Theorem tail=topology_implication("next-coordinate-tail",X,Y,bool_implications_conjoin(logic_and_right(rest),logic_and_left(rest)));
  Theorem insert=logic_apply(logic_from_truth(g,topology_cardinal_truth("finite-insert",v,b)),bool_implications_conjoin(vf,logic_and_right(tail)));
  Theorem equality=topology_equal_chain(fol_object_congruence(logic_and_left(tail),unary(card,context.Bvar0)),logic_and_right(insert));
  Theorem natural=logic_rewrite(vf,topology_opened(finite,v,v));
  Theorem result=bool_implications_conjoin(natural,equality);
  fol_fold_end(&cardfold);finite_grid_end(opens,order,grid);return result;
}
