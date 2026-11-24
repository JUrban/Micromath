/* One nonnegative-multiplier estimate is reused in both sign branches. */
static Theorem absolute_nonnegative_product_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol abs=require_real_abs(topology_state),mul=require_real_mul(topology_state),neg=require_real_neg(topology_state),le=require_real_le(topology_state);
  Symbol g=term(le,boolean.False,b),bound=term(mul,unary(abs,a),b),product=term(mul,a,b);
  Theorem first=real_order_multiply(topology_state,a,unary(abs,a),b,logic_from_truth(g,abs_bound(a,false)),logic_assume(g));
  Theorem second=real_order_multiply(topology_state,unary(neg,a),unary(abs,a),b,logic_from_truth(g,abs_bound(a,true)),logic_assume(g));
  Theorem flip=proof_congruence(le,real_eq("real-mul-neg",a,b),proof_refl(bound));
  second=logic_rewrite(topology_matched(second,get_thm(flip)->out),flip);
  Theorem result=max_upper(product,unary(neg,product),bound,first,second);
  result=logic_rewrite(result,proof_congruence(le,proof_symm(topology_opened(abs,product,product)),proof_refl(bound)));
  Theorem lower=real_order_negated(topology_state,boolean.False,b,logic_assume(g));
  lower=logic_rewrite(lower,proof_congruence(le,proof_refl(unary(neg,b)),real_negative_zero(topology_state)));
  lower=topology_transitive(unary(neg,b),boolean.False,b,lower,logic_assume(g));
  Theorem selected=logic_rewrite(lower,topology_opened(le,unary(neg,b),b));
  Theorem definition=topology_chain(topology_opened(abs,b,b),real_eq("real-max-comm",b,unary(neg,b)));
  selected=topology_equal_chain(topology_exact_under(g,definition),selected);
  selected=topology_guarded_argument(mul,selected,unary(abs,a),true);
  Theorem norm=real_mul_inputs_normalized(topology_state,unary(abs,a),b);
  norm=topology_chain(proof_congruence(mul,proof_symm(abs_normalized(a)),proof_refl(unary(require_to_real(topology_state),b))),norm);
  selected=topology_equal_chain(selected,topology_exact_under(g,norm));
  result=logic_eq_rewrite(result,topology_guarded_argument(le,logic_eq_symmetry(selected),unary(abs,product),true));
  return result;
}
static Theorem absolute_nonnegative_product(Symbol a,Symbol b,Theorem positive) {
  const ProofRecipe recipe={.library=true,.name="topology absolute product nonnegative multiplier.v1",.arity=2,.derive=absolute_nonnegative_product_schema};
  Theorem law=proof_recipe_apply(&recipe,a,b,Y);return bool_implication_transitive(topology_matched(positive,get_thm(law)->x),law);
}
static Theorem absolute_product_upper(void) {
  real_ordered_product_prepare(topology_state);require_real_theorem(topology_state,real_challenge("real-mul-neg"));
  FolFold folds[12],extra[2];topology_uniform_scopes(folds);Symbol mul=require_real_mul(topology_state),neg=require_real_neg(topology_state),le=require_real_le(topology_state),abs=require_real_abs(topology_state);
  proof_recipes_add_constructor(mul);proof_recipes_add_constructor(neg);fol_fold_begin(extra,mul);fol_fold_begin(extra+1,neg);
  Symbol z=boolean.False,forward=term(le,z,Y),backward=term(le,Y,z);Theorem branches[2];
  Symbol g=term(boolean.And,boolean.True,forward);
  branches[0]=absolute_nonnegative_product(X,Y,logic_extract(g,forward));
  g=term(boolean.And,boolean.True,backward);
  Theorem positive=real_order_negated(topology_state,Y,z,logic_extract(g,backward));
  positive=logic_rewrite(positive,proof_congruence(le,real_negative_zero(topology_state),proof_refl(unary(neg,Y))));
  branches[1]=absolute_nonnegative_product(X,unary(neg,Y),positive);
  Theorem sign=topology_chain(real_eq("real-mul-comm",X,unary(neg,Y)),real_eq("real-mul-neg",Y,X));
  sign=topology_chain(sign,proof_diagonal_congruence(neg,real_eq("real-mul-comm",Y,X)));
  Theorem left=topology_chain(proof_diagonal_congruence(abs,sign),abs_negative(term(mul,X,Y)));
  Theorem right=proof_congruence(mul,proof_refl(unary(abs,X)),abs_negative(Y));
  branches[1]=logic_rewrite(branches[1],proof_congruence(le,left,right));
  Theorem result=logic_close(logic_or_cases(logic_from_truth(boolean.True,real_truth(topology_state,"real-le-linear",z,Y)),branches[0],branches[1]));
  fol_fold_end(extra+1);fol_fold_end(extra);topology_uniform_end(folds);return result;
}

static Theorem affine_value(void) {
  require_topology_theorem(topology_state,jordan_challenge("real-graph-value"));
  require_real_theorem(topology_state,real_challenge("real-set-membership"));
  FolFold folds[12],mulfold;topology_uniform_scopes(folds);Symbol mul=require_real_mul(topology_state);proof_recipes_add_constructor(mul);fol_fold_begin(&mulfold,mul);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),affine=require_affine_parameter(topology_state),apply=require_graph_apply(topology_state),add=require_real_add(topology_state);
  Symbol body=term(add,term(mul,ctx_lift(a),context.Bvar0),ctx_lift(b)),graph=fun_graph(topology_state,require_real_set(topology_state),body),g=unary(require_real(topology_state),Y);
  Theorem value=real_graph_value_stored(body,Y,logic_assume(g)),def=topology_opened(affine,a,b);def=topology_chain(def,fol_equal(get_thm(def)->f,graph));
  value=topology_equal_chain(topology_exact_under(g,proof_congruence(apply,def,proof_refl(Y))),value);
  value=topology_matched(value,eq_value(term(apply,term(affine,a,b),Y),term(add,term(mul,a,Y),b)));
  fol_fold_end(&mulfold);topology_uniform_end(folds);return value;
}
static Theorem normalized_affine_value(Symbol a,Symbol b,Symbol t) {
  Symbol add=require_real_add(topology_state),mul=require_real_mul(topology_state),to=require_to_real(topology_state),product=term(mul,a,t);
  Theorem result=proof_symm(real_add_inputs_normalized(topology_state,product,b));
  Theorem inner=topology_chain(real_operation_normalized(topology_state,mul,a,t),proof_symm(real_mul_inputs_normalized(topology_state,a,t)));
  return topology_chain(result,proof_congruence(add,inner,proof_refl(unary(to,b))));
}
static Theorem affine_difference_schema(Symbol a,Symbol b,Symbol pair) {
  Symbol mul=require_real_mul(topology_state),sub=require_real_sub(topology_state),to=require_to_real(topology_state),u=unary(boolean.P0,pair),v=unary(boolean.P1,pair);
  Symbol atoms[]={unary(to,a),unary(to,b),unary(to,u),unary(to,v)};
  Theorem norms[4];Symbol raw[]={a,b,u,v};
  for(unsigned i=0;i<4;++i)norms[i]=parameter_atom_normalization(atoms[i],real_eq("real-normalize-idempotent",raw[i],raw[i]));
  Theorem left=proof_congruence(sub,normalized_affine_value(a,b,u),normalized_affine_value(a,b,v));
  Theorem right=proof_symm(real_mul_inputs_normalized(topology_state,a,term(sub,u,v)));
  Theorem inside=topology_chain(real_operation_normalized(topology_state,sub,u,v),proof_symm(real_sub_inputs_normalized(topology_state,u,v)));
  right=topology_chain(right,proof_congruence(mul,proof_refl(atoms[0]),inside));
  /* Normalize only the ring expression, with checked normalized atoms. */
  Theorem algebra=real_polynomial_equal(topology_state,get_thm(left)->f,get_thm(right)->f,4,atoms,norms);
  return topology_chain(topology_chain(left,algebra),proof_symm(right));
}
static Theorem affine_difference(Symbol a,Symbol b,Symbol u,Symbol v) {
  const ProofRecipe recipe={.library=true,.name="topology affine difference.v1",.arity=3,.equation=true,.derive=affine_difference_schema};
  return proof_recipe_apply(&recipe,a,b,term(boolean.Pair,u,v));
}
static Theorem affine_lipschitz(void) {
  const char *deps[]={"absolute-product-upper","real-graph-map","affine-value","distance-real-axis"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *arithmetic[]={"real-normalize-idempotent","real-distributive","real-mul-assoc","real-mul-comm","real-add-valid","real-add-assoc","real-add-comm","real-add-inverse","real-add-zero"};
  for(unsigned i=0;i<9;++i)require_real_theorem(topology_state,real_challenge(arithmetic[i]));
  real_one_positive(topology_state);
  FolFold folds[12],mulfold;topology_uniform_scopes(folds);Symbol mul=require_real_mul(topology_state);proof_recipes_add_constructor(mul);fol_fold_begin(&mulfold,mul);
  Symbol affine=require_affine_parameter(topology_state),add=require_real_add(topology_state),abs=require_real_abs(topology_state),real=require_real(topology_state),le=require_real_le(topology_state),lt=require_real_less(topology_state),apply=require_graph_apply(topology_state),d=require_plane_distance(topology_state),sub=require_real_sub(topology_state);
  Symbol curve=term(affine,X,Y),slope=unary(abs,X),K=term(add,slope,boolean.True),body=term(add,term(mul,ctx_lift(X),context.Bvar0),ctx_lift(Y));
  Theorem maplaw=topology_truth("real-graph-map",body,body);Symbol all=topology_application(get_thm(maplaw)->f,boolean.Impl).x,p=fol_witness(all,false),g=term(boolean.And,boolean.True,unary(real,p));
  Theorem valid=logic_from_truth(g,real_truth(topology_state,"real-add-valid",term(mul,X,p),Y));
  Theorem types=fol_all_intro(all,logic_curry(valid));
  Theorem typed=logic_apply(logic_from_truth(boolean.True,maplaw),types);
  typed=topology_matched(typed,unary(require_real_complex_map(topology_state),curve));
  Theorem positive=strict_add(boolean.False,boolean.True,slope,logic_from_truth(boolean.True,real_one_positive(topology_state)));
  Theorem zero=topology_chain(real_eq("real-add-comm",boolean.False,slope),real_eq("real-add-zero",slope,slope));zero=topology_chain(zero,abs_normalized(X));
  positive=logic_rewrite(positive,proof_congruence(lt,zero,real_eq("real-add-comm",boolean.True,slope)));
  Theorem weak=topology_strict_to_weak(slope,K,positive);
  positive=topology_weak_strict(boolean.False,slope,K,logic_from_truth(boolean.True,abs_nonnegative(X)),positive);
  Theorem ktype=logic_from_truth(boolean.True,real_truth(topology_state,"real-add-valid",slope,boolean.True));
  Theorem def=topology_opened(require_real_complex_lipschitz(topology_state),curve,K);all=topology_application(topology_application(get_thm(def)->f,boolean.And).y,boolean.And).y;
  Symbol pair=fol_witness(all,false),u=unary(boolean.P0,pair),v=unary(boolean.P1,pair);
  ThmBody instance=topology_application(get_thm(fol_evaluate(pair,fol_body(all,false)))->f,boolean.Impl);g=term(boolean.And,boolean.True,instance.x);
  Symbol fu=term(add,term(mul,X,u),Y),fv=term(add,term(mul,X,v),Y),input=unary(abs,term(sub,u,v));
  Theorem values[2];Symbol points[]={u,v};
  for(unsigned i=0;i<2;++i)values[i]=topology_implication("affine-value",term(boolean.Pair,X,Y),points[i],logic_extract(g,unary(real,points[i])));
  Theorem distance=topology_guarded_argument(d,values[0],term(apply,curve,v),false);
  distance=topology_equal_chain(distance,topology_guarded_argument(d,values[1],fu,true));
  Theorem ta=logic_from_truth(g,real_truth(topology_state,"real-add-valid",term(mul,X,u),Y)),tb=logic_from_truth(g,real_truth(topology_state,"real-add-valid",term(mul,X,v),Y));
  distance=topology_equal_chain(distance,actual_real_distance(fu,fv,ta,tb));
  distance=topology_equal_chain(distance,topology_exact_under(g,proof_diagonal_congruence(abs,affine_difference(X,Y,u,v))));
  Theorem bound=logic_from_truth(g,topology_truth("absolute-product-upper",X,term(sub,u,v)));
  bound=logic_eq_rewrite(bound,topology_guarded_argument(le,logic_eq_symmetry(distance),term(mul,slope,input),false));
  Theorem larger=real_order_multiply(topology_state,slope,K,input,logic_weaken(g,weak),logic_from_truth(g,abs_nonnegative(term(sub,u,v))));
  bound=topology_transitive(term(d,term(apply,curve,u),term(apply,curve,v)),term(mul,slope,input),term(mul,K,input),bound,larger);
  Theorem every=fol_all_intro(all,logic_curry(bound));
  Theorem result=logic_close(bool_implications_conjoin(typed,bool_implications_conjoin(bool_implications_conjoin(ktype,positive),every)));
  result=topology_chain(result,proof_symm(def));fol_fold_end(&mulfold);topology_uniform_end(folds);return result;
}
static Theorem affine_continuous(void) {
  require_topology_theorem(topology_state,jordan_challenge("affine-lipschitz"));require_topology_theorem(topology_state,jordan_challenge("continuous-lipschitz"));
  Symbol curve=term(require_affine_parameter(topology_state),X,Y),bound=term(require_real_add(topology_state),unary(require_real_abs(topology_state),X),boolean.True);
  return logic_close(topology_implication("continuous-lipschitz",curve,bound,logic_from_truth(boolean.True,topology_truth("affine-lipschitz",X,Y))));
}
