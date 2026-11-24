static void segment_scopes(FolFold folds[12],FolFold extra[3]) {
  topology_uniform_scopes(folds);Symbol ops[]={require_segment_parameter(topology_state),require_affine_parameter(topology_state),require_real_mul(topology_state)};
  for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
}
static void segment_end(FolFold folds[12],FolFold extra[3]) {
  for(int i=2;i>=0;--i)fol_fold_end(extra+i);
  topology_uniform_end(folds);
}
static Theorem segment_parameter_continuous(void) {
  require_topology_theorem(topology_state,jordan_challenge("affine-real-continuous"));
  FolFold folds[12],extra[3];segment_scopes(folds,extra);
  Symbol slope=term(require_real_sub(topology_state),Y,X),rr=require_real_continuous(topology_state);
  Theorem result=topology_truth("affine-real-continuous",slope,X);
  result=topology_chain(result,proof_diagonal_congruence(rr,proof_symm(topology_opened(require_segment_parameter(topology_state),X,Y))));
  segment_end(folds,extra);return result;
}
static Theorem segment_parameter_value(void) {
  require_topology_theorem(topology_state,jordan_challenge("affine-value"));
  FolFold folds[12],extra[3];segment_scopes(folds,extra);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),slope=term(require_real_sub(topology_state),b,a),g=unary(require_real(topology_state),Y),apply=require_graph_apply(topology_state);
  Theorem result=topology_implication("affine-value",term(boolean.Pair,slope,a),Y,logic_assume(g));
  result=topology_equal_chain(topology_exact_under(g,proof_congruence(apply,topology_opened(require_segment_parameter(topology_state),a,b),proof_refl(Y))),result);
  segment_end(folds,extra);return result;
}
static Theorem segment_parameter_endpoints(void) {
  require_topology_theorem(topology_state,jordan_challenge("segment-parameter-value"));
  const char *deps[]={"real-mul-zero","real-mul-one","real-add-zero","real-add-comm","real-add-assoc","real-add-inverse"};
  for(unsigned i=0;i<6;++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  FolFold folds[12],extra[3];segment_scopes(folds,extra);
  Symbol sub=require_real_sub(topology_state),add=require_real_add(topology_state),slope=term(sub,Y,X),points[]={boolean.False,boolean.True};Theorem values[2];
  for(unsigned i=0;i<2;++i){
    Symbol p=points[i];Theorem norm=i?real_one_normalized(topology_state):zero_normalized();
    Theorem valid=topology_chain(real_truth(topology_state,"real-normalize-valid",p,p),proof_diagonal_congruence(require_real(topology_state),norm));
    values[i]=topology_implication("segment-parameter-value",term(boolean.Pair,X,Y),p,logic_from_truth(boolean.True,valid));
    Theorem product=real_eq(i?"real-mul-one":"real-mul-zero",slope,slope);if(i)product=topology_chain(product,real_operation_normalized(topology_state,sub,Y,X));
    Theorem simplify=proof_congruence(add,product,proof_refl(X));
    simplify=topology_chain(simplify,i?subtract_add_cancel(Y,X):topology_chain(real_eq("real-add-comm",boolean.False,X),real_eq("real-add-zero",X,X)));
    values[i]=topology_equal_chain(values[i],topology_exact_under(boolean.True,simplify));
  }
  Theorem result=logic_close(bool_implications_conjoin(values[0],values[1]));segment_end(folds,extra);return result;
}
/* Ring identity connecting the affine representation to its convex weights.
 * Checked normalized atoms prevent unfolding either the inputs or the reals. */
static Theorem interpolation_convex_schema(Symbol a,Symbol b,Symbol t) {
  Symbol add=require_real_add(topology_state),mul=require_real_mul(topology_state),sub=require_real_sub(topology_state),to=require_to_real(topology_state),one=boolean.True;
  Symbol atoms[]={unary(to,a),unary(to,b),unary(to,t),one},raw[]={a,b,t};Theorem norms[4];
  for(unsigned i=0;i<3;++i)norms[i]=parameter_atom_normalization(atoms[i],real_eq("real-normalize-idempotent",raw[i],raw[i]));
  norms[3]=real_one_normalized(topology_state);
  Theorem left=normalized_affine_value(term(sub,b,a),a,t);
  Theorem diff=topology_chain(real_operation_normalized(topology_state,sub,b,a),proof_symm(real_sub_inputs_normalized(topology_state,b,a)));
  left=topology_chain(left,proof_congruence(add,proof_congruence(mul,diff,proof_refl(atoms[2])),proof_refl(atoms[0])));
  Symbol complement=term(sub,one,t);
  Theorem comp=topology_chain(real_operation_normalized(topology_state,sub,one,t),proof_symm(real_sub_inputs_normalized(topology_state,one,t)));
  comp=topology_chain(comp,proof_congruence(sub,real_one_normalized(topology_state),proof_refl(atoms[2])));
  Theorem first=topology_chain(proof_symm(real_mul_inputs_normalized(topology_state,a,complement)),proof_congruence(mul,proof_refl(atoms[0]),comp));
  Theorem right=proof_congruence(add,first,proof_symm(real_mul_inputs_normalized(topology_state,b,t)));
  Theorem algebra=real_polynomial_equal(topology_state,get_thm(left)->f,get_thm(right)->f,4,atoms,norms);
  return topology_chain(topology_chain(left,algebra),proof_symm(right));
}
static Theorem interpolation_convex(Symbol a,Symbol b,Symbol t) {
  const ProofRecipe recipe={.library=true,.name="topology affine convex weights.v1",.arity=3,.equation=true,.derive=interpolation_convex_schema};
  return proof_recipe_apply(&recipe,a,b,t);
}
/* Reuse convex weights: reversing swaps the two summands. */
static Theorem segment_parameter_reversal(void) {
  require_topology_theorem(topology_state,jordan_challenge("segment-parameter-value"));
  require_topology_theorem(topology_state,jordan_challenge("reverse-involution"));
  require_real_theorem(topology_state,real_challenge("real-add-comm"));
  /* Build shared arithmetic before installing geometric fold boundaries. */
  (void)interpolation_convex(X,Y,boolean.P0);
  FolFold folds[12],extra[3];segment_scopes(folds,extra);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),t=Y;
  Symbol rev=require_unit_reverse(topology_state),mul=require_real_mul(topology_state),add=require_real_add(topology_state);
  Symbol r=unary(rev,t),g=unary(require_real(topology_state),t),one=boolean.True;
  Theorem given=logic_assume(g),rd=topology_opened(rev,t,t);
  Theorem rt=real_truth(topology_state,"real-sub-valid",one,t);
  rt=topology_chain(rt,proof_diagonal_congruence(require_real(topology_state),proof_symm(rd)));
  Theorem left=topology_implication("segment-parameter-value",X,t,given);
  left=topology_equal_chain(left,topology_exact_under(g,interpolation_convex(a,b,t)));
  left=topology_equal_chain(left,topology_exact_under(g,proof_congruence(add,proof_congruence(mul,proof_refl(a),proof_symm(rd)),proof_refl(term(mul,b,t)))));
  Theorem right=topology_implication("segment-parameter-value",term(boolean.Pair,b,a),r,logic_from_truth(g,rt));
  right=topology_equal_chain(right,topology_exact_under(g,interpolation_convex(b,a,r)));
  Theorem twice=topology_chain(proof_symm(topology_opened(rev,r,r)),topology_exact_truth(topology_truth("reverse-involution",t,t)));
  Theorem complement=topology_equal_chain(topology_exact_under(g,twice),real_fixed(t,given));
  right=topology_equal_chain(right,topology_guarded_argument(add,topology_guarded_argument(mul,complement,b,true),term(mul,a,r),false));
  right=topology_equal_chain(right,topology_exact_under(g,real_eq("real-add-comm",term(mul,b,t),term(mul,a,r))));
  Theorem result=topology_equal_chain(left,logic_eq_symmetry(right));
  segment_end(folds,extra);return result;
}
static Theorem weight_sum_schema(Symbol a,Symbol t,Symbol unused) {
  (void)unused;Symbol add=require_real_add(topology_state),mul=require_real_mul(topology_state),sub=require_real_sub(topology_state),one=boolean.True,r=term(sub,one,t);
  Theorem result=proof_symm(real_eq("real-distributive",term(boolean.Pair,a,r),t));
  Theorem sum=topology_chain(subtract_add_cancel(one,t),real_one_normalized(topology_state));
  result=topology_chain(result,proof_congruence(mul,proof_refl(a),sum));
  (void)add;return topology_chain(result,real_eq("real-mul-one",a,a));
}
static Theorem weight_sum(Symbol a,Symbol t) {
  const ProofRecipe recipe={.library=true,.name="topology complementary weights sum.v1",.arity=2,.equation=true,.derive=weight_sum_schema};
  return proof_recipe_apply(&recipe,a,t,Y);
}
static Theorem segment_parameter_range(void) {
  require_topology_theorem(topology_state,jordan_challenge("segment-parameter-value"));require_topology_theorem(topology_state,jordan_challenge("reverse-range"));
  const char *deps[]={"real-min-mul-nonnegative","real-distributive","real-normalize-idempotent","real-normalize","real-add-valid","real-mul-valid","real-add-assoc","real-add-comm","real-add-inverse","real-add-zero","real-mul-one","real-min-valid","real-max-valid","real-le-transitive"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  FolFold folds[12],extra[3];segment_scopes(folds,extra);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),t=Y,one=boolean.True,sub=require_real_sub(topology_state),mul=require_real_mul(topology_state),add=require_real_add(topology_state),le=require_real_le(topology_state),min=require_real_min(topology_state),max=require_real_max(topology_state),lo=term(min,a,b),hi=term(max,a,b),unit=require_real_unit_interval(topology_state),g=set_in(t,unit),r=term(sub,one,t);
  Theorem given=logic_rewrite(logic_assume(g),unit_interval_membership(t)),tp=logic_and_left(logic_and_right(given));
  Theorem reversed=topology_implication("reverse-range",t,t,logic_assume(g));
  reversed=logic_rewrite(reversed,proof_congruence(sets.In,topology_opened(require_unit_reverse(topology_state),t,t),proof_refl(unit)));
  Theorem rp=logic_and_left(logic_and_right(logic_rewrite(reversed,unit_interval_membership(r))));
  Symbol convex=term(add,term(mul,a,r),term(mul,b,t));Theorem bounds[2];
  for(unsigned i=0;i<2;++i){
    Symbol bound=i?hi:lo;
    Theorem first=logic_from_truth(g,i?max_bound(a,b,false):min_bound(a,b,false)),second=logic_from_truth(g,i?max_bound(a,b,true):min_bound(a,b,true));
    first=real_order_multiply(topology_state,i?a:bound,i?bound:a,r,first,rp);
    second=real_order_multiply(topology_state,i?b:bound,i?bound:b,t,second,tp);
    bounds[i]=sum_order(i?term(mul,a,r):term(mul,bound,r),i?term(mul,bound,r):term(mul,a,r),i?term(mul,b,t):term(mul,bound,t),i?term(mul,bound,t):term(mul,b,t),first,second);
    Theorem collapse=topology_chain(weight_sum(bound,t),real_operation_normalized(topology_state,i?max:min,a,b));
    bounds[i]=logic_rewrite(bounds[i],proof_congruence(le,i?proof_refl(convex):collapse,i?collapse:proof_refl(convex)));
  }
  Theorem value=topology_implication("segment-parameter-value",X,Y,logic_and_left(given));value=topology_equal_chain(value,topology_exact_under(g,interpolation_convex(a,b,t)));
  Symbol evaluated=term(require_graph_apply(topology_state),term(require_segment_parameter(topology_state),a,b),t);
  Theorem valid=logic_from_truth(g,real_truth(topology_state,"real-add-valid",term(mul,a,r),term(mul,b,t)));
  valid=logic_eq_rewrite(valid,fol_predicate_congruence(logic_eq_symmetry(value),unary(require_real(topology_state),context.Bvar0)));
  bounds[0]=logic_eq_rewrite(bounds[0],topology_guarded_argument(le,logic_eq_symmetry(value),lo,true));
  bounds[1]=logic_eq_rewrite(bounds[1],topology_guarded_argument(le,logic_eq_symmetry(value),hi,false));
  Theorem membership=topology_interval_member(evaluated,lo,hi);
  Theorem result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(valid,bool_implications_conjoin(bounds[0],bounds[1])),get_thm(membership)->f),membership);
  segment_end(folds,extra);return result;
}
