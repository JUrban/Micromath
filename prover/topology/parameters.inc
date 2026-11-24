/* Ordered-group estimates for parameter maps. Max is handled by upper bounds;
 * min is transported through negation, without repeating sign case splits. */
static Theorem absolute_difference_symmetric(Symbol a,Symbol b) {
  Symbol abs=require_real_abs(topology_state),sub=require_real_sub(topology_state);
  return topology_chain(proof_symm(abs_negative(term(sub,a,b))),proof_diagonal_congruence(abs,subtract_swap(a,b)));
}
static Theorem difference_upper(Symbol a,Symbol b,Symbol c,Theorem order) {
  Symbol add=require_real_add(topology_state),sub=require_real_sub(topology_state),neg=require_real_neg(topology_state),le=require_real_le(topology_state);
  Theorem result=real_order_add(topology_state,a,term(add,b,c),unary(neg,b),order);
  Theorem cancel=topology_chain(proof_congruence(add,real_eq("real-add-comm",b,c),proof_refl(unary(neg,b))),sum_cancel(c,b));
  result=logic_rewrite(result,proof_congruence(le,proof_symm(topology_opened(sub,a,b)),cancel));
  return logic_rewrite(result,comparison_second_normalized(le,term(sub,a,b),c));
}
static Theorem maximum_difference_bound_schema(Symbol a,Symbol b,Symbol c) {
  Symbol max=require_real_max(topology_state),sub=require_real_sub(topology_state),add=require_real_add(topology_state),le=require_real_le(topology_state),abs=require_real_abs(topology_state);
  Symbol gap=unary(abs,term(sub,a,b)),m=term(max,b,c),upper=term(add,m,gap),g=boolean.True;
  Theorem shift=real_order_add(topology_state,term(sub,a,b),gap,b,logic_from_truth(g,abs_bound(term(sub,a,b),false)));
  shift=logic_rewrite(shift,proof_congruence(le,subtract_add_cancel(a,b),real_eq("real-add-comm",gap,b)));
  shift=logic_rewrite(shift,le_first_normalized(a,term(add,b,gap)));
  Theorem first=real_order_add(topology_state,b,m,gap,logic_from_truth(g,max_bound(b,c,false)));
  first=topology_transitive(a,term(add,b,gap),upper,shift,first);
  shift=real_order_add(topology_state,boolean.False,gap,c,logic_from_truth(g,abs_nonnegative(term(sub,a,b))));
  Theorem zero=topology_chain(real_eq("real-add-comm",boolean.False,c),real_eq("real-add-zero",c,c));
  shift=logic_rewrite(shift,proof_congruence(le,zero,real_eq("real-add-comm",gap,c)));
  shift=logic_rewrite(shift,le_first_normalized(c,term(add,c,gap)));
  Theorem second=real_order_add(topology_state,c,m,gap,logic_from_truth(g,max_bound(b,c,true)));
  second=topology_transitive(c,term(add,c,gap),upper,shift,second);
  return logic_close(difference_upper(term(max,a,c),m,gap,max_upper(a,c,upper,first,second)));
}
static Theorem maximum_difference_bound(Symbol a,Symbol b,Symbol c) {
  const ProofRecipe recipe={.library=true,.name="topology max difference upper bound.v1",.arity=3,.equation=true,.derive=maximum_difference_bound_schema};
  return proof_recipe_apply(&recipe,a,b,c);
}
static Theorem maximum_nonexpansive(void) {
  const char *deps[]={"real-add-assoc","real-add-comm","real-add-inverse","real-add-zero","real-neg-add","real-neg-valid","real-le-transitive","real-le-linear"};
  for(unsigned i=0;i<8;++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  bounded_order_prepare();
  FolFold folds[6];proximity_scopes(folds);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),c=Y,max=require_real_max(topology_state),sub=require_real_sub(topology_state),abs=require_real_abs(topology_state),neg=require_real_neg(topology_state),le=require_real_le(topology_state);
  Symbol ma=term(max,a,c),mb=term(max,b,c),delta=term(sub,ma,mb),bound=unary(abs,term(sub,a,b));
  Theorem first=maximum_difference_bound(a,b,c),second=maximum_difference_bound(b,a,c);
  second=topology_chain(second,proof_congruence(le,proof_symm(subtract_swap(ma,mb)),absolute_difference_symmetric(b,a)));
  Theorem result=logic_close(max_upper(delta,unary(neg,delta),bound,logic_from_truth(boolean.True,first),logic_from_truth(boolean.True,second)));
  result=topology_chain(result,proof_congruence(le,proof_symm(topology_opened(abs,delta,delta)),proof_refl(bound)));
  proximity_end(folds);return result;
}
static Theorem absolute_negated_difference(Symbol a,Symbol b) {
  Symbol neg=require_real_neg(topology_state),sub=require_real_sub(topology_state),add=require_real_add(topology_state),abs=require_real_abs(topology_state),to=require_to_real(topology_state);
  Theorem t=topology_opened(sub,unary(neg,a),unary(neg,b));
  t=topology_chain(t,proof_congruence(add,proof_refl(unary(neg,a)),real_negation_twice(topology_state,b)));
  t=topology_chain(t,real_eq("real-add-comm",unary(neg,a),unary(to,b)));
  t=topology_chain(t,proof_congruence(add,proof_refl(unary(to,b)),proof_symm(real_operation_normalized(topology_state,neg,a,a))));
  t=topology_chain(t,real_add_inputs_normalized(topology_state,b,unary(neg,a)));
  t=topology_chain(t,proof_symm(topology_opened(sub,b,a)));
  return topology_chain(proof_diagonal_congruence(abs,t),absolute_difference_symmetric(b,a));
}
static Theorem minimum_nonexpansive(void) {
  require_topology_theorem(topology_state,jordan_challenge("maximum-nonexpansive"));
  FolFold folds[6];proximity_scopes(folds);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),c=Y,min=require_real_min(topology_state),max=require_real_max(topology_state),neg=require_real_neg(topology_state),sub=require_real_sub(topology_state),abs=require_real_abs(topology_state),le=require_real_le(topology_state);
  Symbol na=unary(neg,a),nb=unary(neg,b),nc=unary(neg,c);
  Theorem lhs=proof_diagonal_congruence(abs,proof_congruence(sub,topology_opened(min,a,c),topology_opened(min,b,c)));
  lhs=topology_chain(lhs,absolute_negated_difference(term(max,na,nc),term(max,nb,nc)));
  Theorem result=topology_truth("maximum-nonexpansive",term(boolean.Pair,na,nb),nc);
  result=topology_chain(result,proof_congruence(le,proof_symm(lhs),absolute_negated_difference(a,b)));
  proximity_end(folds);return result;
}
static Theorem clamp_valid(void) {
  Symbol clamp=require_unit_clamp(topology_state),max=require_real_max(topology_state),real=require_real(topology_state);
  Theorem result=real_truth(topology_state,"real-min-valid",boolean.True,term(max,boolean.False,X));
  return topology_chain(result,proof_diagonal_congruence(real,proof_symm(topology_opened(clamp,X,X))));
}
static Theorem reverse_valid(void) {
  Symbol reverse=require_unit_reverse(topology_state),real=require_real(topology_state);
  return topology_chain(real_truth(topology_state,"real-sub-valid",boolean.True,X),proof_diagonal_congruence(real,proof_symm(topology_opened(reverse,X,X))));
}
static Theorem clamp_nonexpansive(void) {
  require_topology_theorem(topology_state,jordan_challenge("minimum-nonexpansive"));
  Symbol max=require_real_max(topology_state),min=require_real_min(topology_state),sub=require_real_sub(topology_state),abs=require_real_abs(topology_state),le=require_real_le(topology_state),clamp=require_unit_clamp(topology_state);
  Symbol a=term(max,boolean.False,X),b=term(max,boolean.False,Y);
  Theorem first=topology_truth("minimum-nonexpansive",term(boolean.Pair,a,b),boolean.True);
  first=topology_chain(first,proof_congruence(le,proof_diagonal_congruence(abs,proof_congruence(sub,real_eq("real-min-comm",a,boolean.True),real_eq("real-min-comm",b,boolean.True))),proof_refl(unary(abs,term(sub,a,b)))));
  Theorem second=topology_truth("maximum-nonexpansive",term(boolean.Pair,X,Y),boolean.False);
  second=topology_chain(second,proof_congruence(le,proof_diagonal_congruence(abs,proof_congruence(sub,real_eq("real-max-comm",X,boolean.False),real_eq("real-max-comm",Y,boolean.False))),proof_refl(unary(abs,term(sub,X,Y)))));
  Theorem result=logic_close(topology_transitive(unary(abs,term(sub,term(min,boolean.True,a),term(min,boolean.True,b))),unary(abs,term(sub,a,b)),unary(abs,term(sub,X,Y)),logic_from_truth(boolean.True,first),logic_from_truth(boolean.True,second)));
  return topology_chain(result,proof_congruence(le,proof_diagonal_congruence(abs,proof_congruence(sub,proof_symm(topology_opened(clamp,X,X)),proof_symm(topology_opened(clamp,Y,Y)))),proof_refl(unary(abs,term(sub,X,Y)))));
}
/* A definition-only dump can retain an explicit op(X,X) alias even after
 * the prover learns unary arity. Align by checked definitional equalities. */
static Theorem parameter_atom_normalization(Symbol atom,Theorem normalization) {
  Symbol expected=unary(require_to_real(topology_state),atom);
  Theorem result=proof_equation(normalization);
  if(get_thm(result)->out!=expected)result=topology_chain(fol_equal(expected,get_thm(result)->out),result);
  if(get_thm(result)->f!=atom)result=topology_chain(result,fol_equal(get_thm(result)->f,atom));
  return result;
}
static Theorem reverse_distance(void) {
  require_real_theorem(topology_state,real_challenge("real-normalize-idempotent"));
  Symbol reverse=require_unit_reverse(topology_state),sub=require_real_sub(topology_state),abs=require_real_abs(topology_state),to=require_to_real(topology_state),one=boolean.True;
  Symbol a=unary(to,X),b=unary(to,Y),atoms[]={a,b,one};
  Theorem norms[]={real_eq("real-normalize-idempotent",X,X),real_eq("real-normalize-idempotent",Y,Y),real_one_normalized(topology_state)};
  for(unsigned i=0;i<3;++i)norms[i]=parameter_atom_normalization(atoms[i],norms[i]);
  Theorem parts[2];Symbol values[]={X,Y};
  for(unsigned i=0;i<2;++i){parts[i]=topology_chain(topology_opened(reverse,values[i],values[i]),proof_symm(real_sub_inputs_normalized(topology_state,one,values[i])));parts[i]=topology_chain(parts[i],proof_congruence(sub,real_one_normalized(topology_state),proof_refl(unary(to,values[i]))));}
  Theorem t=proof_congruence(sub,parts[0],parts[1]);
  t=topology_chain(t,real_polynomial_equal(topology_state,term(sub,term(sub,one,a),term(sub,one,b)),term(sub,b,a),3,atoms,norms));
  t=topology_chain(t,real_sub_inputs_normalized(topology_state,Y,X));
  t=topology_chain(proof_diagonal_congruence(abs,t),absolute_difference_symmetric(Y,X));
  return proof_equation(eq_introduce(t));
}

/* The graph/quantifier wrapper is proved once for an arbitrary binder body.
 * Concrete parameter maps only supply value typing and the scalar estimate. */
static Theorem real_graph_nonexpansive(void) {
  require_topology_theorem(topology_state,jordan_challenge("real-graph-map"));
  require_topology_theorem(topology_state,jordan_challenge("real-graph-value"));
  require_topology_theorem(topology_state,jordan_challenge("distance-real-axis"));
  require_real_theorem(topology_state,real_challenge("real-normalize"));require_real_theorem(topology_state,real_challenge("real-set-membership"));
  FolFold folds[12],imagefold;topology_uniform_scopes(folds);fol_fold_binder_begin(&imagefold,sets.Image,2);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("real-graph-nonexpansive")->recipe);
  ThmBody statement=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl),premise=topology_application(statement.x,boolean.And);
  Symbol g=statement.x,body=X,reals=require_real_set(topology_state),graph=fun_graph(topology_state,reals,body),h;
  Theorem typed=topology_implication("real-graph-map",body,body,logic_extract(g,premise.x));
  typed=topology_matched(typed,unary(require_real_complex_map(topology_state),graph));
  Symbol nonexp=require_real_complex_nonexpansive(topology_state),real=require_real(topology_state),d=require_plane_distance(topology_state),apply=require_graph_apply(topology_state),le=require_real_le(topology_state),abs=require_real_abs(topology_state),sub=require_real_sub(topology_state);
  Theorem def=topology_opened(nonexp,graph,graph);Symbol every=topology_application(get_thm(def)->f,boolean.And).y,pair=fol_witness(every,false),a=unary(boolean.P0,pair),b=unary(boolean.P1,pair);
  ThmBody instance=topology_application(get_thm(fol_evaluate(pair,fol_body(every,false)))->f,boolean.Impl);h=term(boolean.And,g,instance.x);
  Symbol va=ctx_let(a,body),vb=ctx_let(b,body),input=unary(abs,term(sub,a,b));
  Theorem ta=logic_apply(fol_all_eliminate(logic_extract(h,premise.x),a),logic_extract(h,unary(real,a)));
  Theorem tb=logic_apply(fol_all_eliminate(logic_extract(h,premise.x),b),logic_extract(h,unary(real,b)));
  ta=topology_matched(ta,unary(real,va));tb=topology_matched(tb,unary(real,vb));
  Theorem values[2];Symbol points[]={a,b};
  for(unsigned i=0;i<2;++i)
    values[i]=real_graph_value_stored(body,points[i],logic_extract(h,unary(real,points[i])));
  Theorem change=topology_guarded_argument(d,values[0],term(apply,graph,b),false);
  change=topology_equal_chain(change,topology_guarded_argument(d,values[1],va,true));
  change=topology_equal_chain(change,actual_real_distance(va,vb,ta,tb));
  Theorem bound=fol_all_eliminate(logic_extract(h,premise.y),pair);
  bound=logic_apply(bound,topology_matched(logic_extract(h,instance.x),topology_application(get_thm(bound)->y,boolean.Impl).x));
  bound=topology_matched(bound,term(le,unary(abs,term(sub,va,vb)),input));
  Theorem result=logic_eq_rewrite(bound,topology_guarded_argument(le,logic_eq_symmetry(change),input,false));
  result=fol_all_intro(every,logic_curry(result));
  result=logic_rewrite_reverse(bool_implications_conjoin(typed,result),def);
  fol_fold_end(&imagefold);topology_uniform_end(folds);return result;
}
typedef struct {Symbol premise;const char *valid,*estimate;bool isometry;} ParameterHypotheses;
static Theorem build_parameter_hypotheses(void *data) {
  ParameterHypotheses *r=data;const char *valid=r->valid,*estimate=r->estimate;bool isometry=r->isometry;
  Symbol real=require_real(topology_state),abs=require_real_abs(topology_state),sub=require_real_sub(topology_state),le=require_real_le(topology_state);
  ThmBody premise=topology_application(r->premise,boolean.And);
  Symbol q=fol_witness(premise.x,false),g=term(boolean.And,boolean.True,unary(real,q));
  Theorem typed=fol_all_intro(premise.x,logic_curry(logic_from_truth(g,topology_truth(valid,q,q))));
  Symbol pair=fol_witness(premise.y,false),a=unary(boolean.P0,pair),b=unary(boolean.P1,pair),input=unary(abs,term(sub,a,b));
  ThmBody at=topology_application(get_thm(fol_evaluate(pair,fol_body(premise.y,false)))->f,boolean.Impl);g=term(boolean.And,boolean.True,at.x);
  Theorem bound=isometry?topology_chain(le_reflexive(input),proof_congruence(le,proof_symm(topology_exact_truth(topology_truth(estimate,a,b))),proof_refl(input))):topology_truth(estimate,a,b);
  Theorem every=fol_all_intro(premise.y,logic_curry(logic_from_truth(g,bound)));
  Theorem result=logic_close(topology_matched(bool_implications_conjoin(typed,every),r->premise));
  return proof_as_application(result,boolean.And,premise.x,premise.y);
}
/* Published once: both the graph and composition theorems use these scalar
 * hypotheses, including when continuing from a saved theory. */
static Theorem parameter_hypotheses(Symbol op,const char *valid,const char *estimate,bool isometry) {
  Symbol challenge=definition_require(topology_state,&jordan_challenge("real-graph-nonexpansive")->recipe);
  Symbol body=unary(op,context.Bvar0),premise=topology_application(get_thm(topology_opened(challenge,body,body))->f,boolean.Impl).x;
  ThmBody pair=topology_application(premise,boolean.And);
  ParameterHypotheses request={premise,valid,estimate,isometry};
  char key[160];int n=snprintf(key,sizeof(key),"lemma.topology.parameter-hypotheses.%s.v1",valid);
  theory_require(n>0 && (size_t)n<sizeof(key),"parameter hypothesis key");
  return proof_equation(lemma_require(key,(ThmBody){boolean.True,boolean.And,pair.x,pair.y},build_parameter_hypotheses,&request));
}
static Theorem parameter_nonexpansive(Symbol op,Symbol curve,const char *valid,const char *estimate,bool isometry) {
  require_topology_theorem(topology_state,jordan_challenge("real-graph-nonexpansive"));
  require_topology_theorem(topology_state,jordan_challenge(valid));require_topology_theorem(topology_state,jordan_challenge(estimate));
  FolFold folds[12],opfold;topology_uniform_scopes(folds);proof_recipes_add_constructor(op);fol_fold_begin(&opfold,op);
  Symbol body=unary(op,context.Bvar0),nonexp=require_real_complex_nonexpansive(topology_state);
  Theorem law=topology_truth("real-graph-nonexpansive",body,body);
  Theorem result=logic_close(logic_apply(logic_from_truth(boolean.True,law),logic_from_truth(boolean.True,parameter_hypotheses(op,valid,estimate,isometry))));
  result=topology_chain(result,proof_diagonal_congruence(nonexp,proof_symm(topology_opened(curve,X,Y))));
  fol_fold_end(&opfold);topology_uniform_end(folds);return result;
}
static Theorem clamp_curve_nonexpansive(void) {return parameter_nonexpansive(require_unit_clamp(topology_state),require_clamp_curve(topology_state),"clamp-valid","clamp-nonexpansive",false);}
static Theorem reverse_parameter_nonexpansive(void) {return parameter_nonexpansive(require_unit_reverse(topology_state),require_reverse_parameter(topology_state),"reverse-valid","reverse-distance",true);}
static Theorem parameter_continuous(Symbol curve,const char *nonexpansive) {
  require_topology_theorem(topology_state,jordan_challenge(nonexpansive));require_topology_theorem(topology_state,jordan_challenge("continuous-nonexpansive"));
  return logic_close(topology_implication("continuous-nonexpansive",curve,curve,logic_from_truth(boolean.True,topology_truth(nonexpansive,X,Y))));
}
static Theorem clamp_curve_continuous(void){return parameter_continuous(require_clamp_curve(topology_state),"clamp-curve-nonexpansive");}
static Theorem reverse_parameter_continuous(void){return parameter_continuous(require_reverse_parameter(topology_state),"reverse-parameter-nonexpansive");}

static Theorem unit_interval_membership(Symbol x) {
  Symbol unit=require_real_unit_interval(topology_state),interval=require_real_interval(topology_state);
  Theorem same=topology_chain(topology_opened(unit,X,Y),proof_symm(topology_opened(interval,boolean.False,boolean.True)));
  return topology_chain(proof_congruence(sets.In,proof_refl(x),same),topology_interval_member(x,boolean.False,boolean.True));
}
static Theorem clamp_range(void) {
  require_topology_theorem(topology_state,jordan_challenge("clamp-valid"));bounded_order_prepare();
  require_real_theorem(topology_state,real_challenge("real-le-linear"));require_real_theorem(topology_state,real_challenge("real-set-membership"));real_one_positive(topology_state);
  FolFold folds[6];proximity_scopes(folds);
  Symbol max=require_real_max(topology_state),min=require_real_min(topology_state),neg=require_real_neg(topology_state),le=require_real_le(topology_state),clamp=require_unit_clamp(topology_state),one=boolean.True,z=boolean.False;
  Symbol m=term(max,z,X),g=boolean.True;
  Theorem nz1=real_order_negated(topology_state,z,one,topology_strict_to_weak(z,one,logic_from_truth(g,real_one_positive(topology_state))));
  nz1=logic_rewrite(nz1,proof_congruence(le,proof_refl(unary(neg,one)),real_negative_zero(topology_state)));
  Theorem nzm=real_order_negated(topology_state,z,m,logic_from_truth(g,max_bound(z,X,false)));
  nzm=logic_rewrite(nzm,proof_congruence(le,proof_refl(unary(neg,m)),real_negative_zero(topology_state)));
  Theorem upper=max_upper(unary(neg,one),unary(neg,m),z,nz1,nzm);
  Theorem lower=real_order_negated(topology_state,term(max,unary(neg,one),unary(neg,m)),z,upper);
  lower=logic_rewrite(lower,proof_congruence(le,real_negative_zero(topology_state),proof_symm(topology_opened(min,one,m))));
  lower=logic_rewrite(lower,proof_congruence(le,proof_refl(z),proof_symm(topology_opened(clamp,X,X))));
  upper=logic_from_truth(g,topology_chain(min_bound(one,m,false),proof_congruence(le,proof_symm(topology_opened(clamp,X,X)),proof_refl(one))));
  Theorem member=bool_implications_conjoin(logic_from_truth(g,topology_truth("clamp-valid",X,Y)),bool_implications_conjoin(lower,upper));
  Theorem answer=logic_close(logic_rewrite_reverse(member,unit_interval_membership(unary(clamp,X))));
  proximity_end(folds);return answer;
}
static Theorem clamp_fixed(void) {
  require_real_theorem(topology_state,real_challenge("real-le-min"));require_real_theorem(topology_state,real_challenge("real-min-comm"));require_real_theorem(topology_state,real_challenge("real-normalize"));require_real_theorem(topology_state,real_challenge("real-set-membership"));
  FolFold folds[6];proximity_scopes(folds);
  Symbol clamp=require_unit_clamp(topology_state),min=require_real_min(topology_state),le=require_real_le(topology_state),unit=require_real_unit_interval(topology_state),z=boolean.False,one=boolean.True,g=set_in(X,unit);
  Theorem parts=logic_rewrite(logic_assume(g),unit_interval_membership(X)),fixed=real_fixed(X,logic_and_left(parts));
  Theorem low=logic_rewrite(logic_and_left(logic_and_right(parts)),topology_opened(le,z,X));low=topology_equal_chain(low,fixed);
  Theorem high=logic_rewrite(logic_and_right(logic_and_right(parts)),real_eq("real-le-min",X,one));high=topology_equal_chain(high,fixed);
  Theorem result=topology_equal_chain(topology_exact_under(g,topology_opened(clamp,X,X)),topology_guarded_argument(min,low,one,true));
  result=topology_equal_chain(result,topology_exact_under(g,real_eq("real-min-comm",one,X)));result=topology_equal_chain(result,high);
  proximity_end(folds);return result;
}
static Theorem reverse_involution(void) {
  /* Establish normalization before creating the polynomial atoms: a fresh
   * state may not yet know that toReal has an unused second argument. */
  require_real_theorem(topology_state,real_challenge("real-normalize-idempotent"));
  Symbol reverse=require_unit_reverse(topology_state),sub=require_real_sub(topology_state),to=require_to_real(topology_state),one=boolean.True,a=unary(to,X);
  Theorem inner=topology_chain(topology_opened(reverse,X,X),proof_symm(real_sub_inputs_normalized(topology_state,one,X)));
  inner=topology_chain(inner,proof_congruence(sub,real_one_normalized(topology_state),proof_refl(a)));
  Theorem result=topology_chain(topology_opened(reverse,unary(reverse,X),unary(reverse,X)),proof_congruence(sub,proof_refl(one),inner));
  Symbol atoms[]={a,one};Theorem norms[]={real_eq("real-normalize-idempotent",X,X),real_one_normalized(topology_state)};
  for(unsigned i=0;i<2;++i)norms[i]=parameter_atom_normalization(atoms[i],norms[i]);
  result=topology_chain(result,real_polynomial_equal(topology_state,term(sub,one,term(sub,one,a)),a,2,atoms,norms));
  return proof_equation(eq_introduce(result));
}
