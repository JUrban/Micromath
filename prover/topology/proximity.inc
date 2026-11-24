/* All comparisons and arithmetic are totalized: these ring/ordering lemmas
 * need no extra real-typing hypotheses on their three parameters. */
static Theorem subtract_add_cancel(Symbol a,Symbol b) {
  Symbol add=require_real_add(topology_state),sub=require_real_sub(topology_state),neg=require_real_neg(topology_state);
  Theorem t=proof_congruence(add,topology_opened(sub,a,b),proof_refl(b));
  t=topology_chain(t,real_eq("real-add-assoc",term(boolean.Pair,a,unary(neg,b)),b));
  Theorem zero=topology_chain(real_eq("real-add-comm",unary(neg,b),b),real_eq("real-add-inverse",b,b));
  t=topology_chain(t,proof_congruence(add,proof_refl(a),zero));
  return topology_chain(t,real_eq("real-add-zero",a,a));
}
static Theorem subtract_compare_schema(Symbol a,Symbol b,Symbol c) {
  Symbol sub=require_real_sub(topology_state),add=require_real_add(topology_state),neg=require_real_neg(topology_state),lt=require_real_less(topology_state);
  Symbol g=term(lt,term(sub,a,b),c),h=term(lt,a,term(add,b,c));
  Theorem forward=strict_add(term(sub,a,b),c,b,logic_assume(g));
  forward=logic_rewrite(forward,proof_congruence(lt,subtract_add_cancel(a,b),real_eq("real-add-comm",c,b)));
  forward=logic_rewrite(forward,lt_first_normalized(a,term(add,b,c)));
  Theorem backward=strict_add(a,term(add,b,c),unary(neg,b),logic_assume(h));
  Theorem cancel=proof_congruence(add,real_eq("real-add-comm",b,c),proof_refl(unary(neg,b)));
  cancel=topology_chain(cancel,sum_cancel(c,b));
  backward=logic_rewrite(backward,proof_congruence(lt,proof_symm(topology_opened(sub,a,b)),cancel));
  backward=logic_rewrite(backward,comparison_second_normalized(lt,term(sub,a,b),c));
  return bool_implies_antisymm(forward,backward);
}
static Theorem subtract_compare(Symbol a,Symbol b,Symbol c) {
  const ProofRecipe r={.library=true,.name="topology strict subtraction comparison.v1",.arity=3,.equation=true,.derive=subtract_compare_schema};
  return proof_recipe_apply(&r,a,b,c);
}
static Theorem subtract_swap_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol add=require_real_add(topology_state),neg=require_real_neg(topology_state),sub=require_real_sub(topology_state),to=require_to_real(topology_state);
  Theorem t=proof_diagonal_congruence(neg,topology_opened(sub,a,b));
  t=topology_chain(t,real_eq("real-neg-add",a,unary(neg,b)));
  t=topology_chain(t,proof_congruence(add,proof_refl(unary(neg,a)),real_negation_twice(topology_state,b)));
  t=topology_chain(t,real_eq("real-add-comm",unary(neg,a),unary(to,b)));
  t=topology_chain(t,proof_congruence(add,proof_refl(unary(to,b)),proof_symm(real_operation_normalized(topology_state,neg,a,a))));
  t=topology_chain(t,real_add_inputs_normalized(topology_state,b,unary(neg,a)));
  return topology_chain(t,proof_symm(topology_opened(sub,b,a)));
}
static Theorem subtract_swap(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="topology subtraction sign swap.v1",.arity=3,.equation=true,.derive=subtract_swap_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem left_proximity_schema(Symbol p,Symbol s,Symbol r) {
  Symbol sub=require_real_sub(topology_state),add=require_real_add(topology_state),neg=require_real_neg(topology_state),lt=require_real_less(topology_state),le=require_real_le(topology_state);
  Symbol delta=term(sub,p,s),positive=term(lt,boolean.False,r),lower=term(lt,term(sub,s,r),p),upper=term(le,p,s);
  Symbol g=term(boolean.And,positive,term(boolean.And,lower,upper));
  Theorem nonpositive=real_order_add(topology_state,p,s,unary(neg,s),logic_extract(g,upper));
  nonpositive=logic_rewrite(nonpositive,proof_congruence(le,proof_symm(topology_opened(sub,p,s)),real_eq("real-add-inverse",s,s)));
  Theorem first=topology_weak_strict(delta,boolean.False,r,nonpositive,logic_extract(g,positive));
  Theorem exchange=topology_chain(subtract_compare(s,r,p),proof_congruence(lt,proof_refl(s),real_eq("real-add-comm",r,p)));
  exchange=topology_chain(exchange,proof_symm(subtract_compare(s,p,r)));
  Theorem second=logic_rewrite(logic_extract(g,lower),exchange);
  second=logic_rewrite_reverse(second,proof_congruence(lt,subtract_swap(p,s),proof_refl(r)));
  Theorem abs=topology_exact_truth(topology_truth("absolute-strict-upper",delta,r));
  (void)add;
  return logic_rewrite_reverse(bool_implications_conjoin(first,second),abs);
}
static Theorem left_proximity(Symbol p,Symbol s,Symbol r,Theorem premise) {
  const ProofRecipe recipe={.library=true,.name="topology left real proximity.v1",.arity=3,.derive=left_proximity_schema};
  Theorem law=proof_recipe_apply(&recipe,p,s,r);
  return bool_implication_transitive(topology_matched(premise,get_thm(law)->x),law);
}
static void proximity_prepare(void) {
  require_topology_theorem(topology_state,jordan_challenge("absolute-strict-upper"));
  require_topology_theorem(topology_state,jordan_challenge("ball-real-axis"));
  const char *deps[]={"real-add-assoc","real-add-comm","real-add-inverse","real-add-zero","real-neg-add","real-neg-valid","real-le-transitive"};
  for(unsigned i=0;i<7;++i)require_real_theorem(topology_state,real_challenge(deps[i]));
}
static void proximity_scopes(FolFold folds[6]) {
  Symbol ops[]={require_real_add(topology_state),require_real_sub(topology_state),require_real_neg(topology_state),require_real_less(topology_state),require_real_le(topology_state),require_to_real(topology_state)};
  for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
}
static void proximity_end(FolFold folds[6]){for(int i=5;i>=0;--i)fol_fold_end(folds+i);}
static Theorem real_left_ball(void) {
  proximity_prepare();FolFold folds[6];proximity_scopes(folds);
  Symbol p=term(boolean.P0,X,X),s=term(boolean.P1,X,X),r=Y,lt=require_real_less(topology_state),le=require_real_le(topology_state),sub=require_real_sub(topology_state);
  Symbol g=term(boolean.And,term(lt,boolean.False,r),term(boolean.And,term(lt,term(sub,s,r),p),term(le,p,s)));
  Theorem result=left_proximity(p,s,r,logic_assume(g));
  result=logic_rewrite_reverse(result,topology_exact_truth(topology_truth("ball-real-axis",term(boolean.Pair,p,s),r)));
  proximity_end(folds);return result;
}
static Theorem real_right_ball(void) {
  proximity_prepare();FolFold folds[6];proximity_scopes(folds);
  Symbol p=term(boolean.P0,X,X),s=term(boolean.P1,X,X),r=Y,lt=require_real_less(topology_state),le=require_real_le(topology_state),add=require_real_add(topology_state),sub=require_real_sub(topology_state),abs=require_real_abs(topology_state);
  Symbol positive=term(lt,boolean.False,r),lower=term(le,s,p),upper=term(lt,p,term(add,s,r));
  Symbol g=term(boolean.And,positive,term(boolean.And,lower,upper));
  Theorem exchanged=topology_chain(subtract_compare(p,r,s),proof_congruence(lt,proof_refl(p),real_eq("real-add-comm",r,s)));
  Theorem shifted=logic_rewrite_reverse(logic_extract(g,upper),exchanged);
  Theorem premise=bool_implications_conjoin(logic_extract(g,positive),bool_implications_conjoin(shifted,logic_extract(g,lower)));
  Theorem result=left_proximity(s,p,r,premise);
  Theorem symmetry=topology_chain(proof_diagonal_congruence(abs,proof_symm(subtract_swap(p,s))),abs_negative(term(sub,p,s)));
  result=logic_rewrite(result,proof_congruence(lt,symmetry,proof_refl(r)));
  result=logic_rewrite_reverse(result,topology_exact_truth(topology_truth("ball-real-axis",term(boolean.Pair,p,s),r)));
  proximity_end(folds);return result;
}
static Theorem strict_to_weak_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol le=require_real_le(topology_state),lt=require_real_less(topology_state),g=term(lt,a,b),ab=term(le,a,b),ba=term(le,b,a);
  Theorem cases=logic_from_truth(g,real_truth(topology_state,"real-le-linear",a,b));
  Theorem first=logic_extract(term(boolean.And,g,ab),ab);Symbol h=term(boolean.And,g,ba);
  Theorem denied=logic_rewrite(logic_extract(h,g),topology_opened(lt,a,b));
  return logic_or_cases(cases,first,logic_contradiction(logic_extract(h,ba),denied,ab));
}
Theorem topology_strict_to_weak(Symbol a,Symbol b,Theorem strict) {
  const ProofRecipe r={.library=true,.name="topology strict implies weak order.v1",.arity=3,.derive=strict_to_weak_schema};
  Theorem law=proof_recipe_apply(&r,a,b,Y);
  return bool_implication_transitive(topology_matched(strict,get_thm(law)->x),law);
}
static Theorem real_right_neighbor(void) {
  require_topology_theorem(topology_state,jordan_challenge("real-right-ball"));
  const char *deps[]={"real-rational-density","real-le-linear","real-min-comm","real-le-min"};
  for(unsigned i=0;i<4;++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  FolFold folds[6];proximity_scopes(folds);FolFold minfold,realfold,ballfold,ratfold;
  Symbol min=require_real_min(topology_state),real=require_real(topology_state),ball=require_plane_ball(topology_state),to=require_to_real(topology_state),lt=require_real_less(topology_state),add=require_real_add(topology_state);
  proof_recipes_add_constructor(min);proof_recipes_add_constructor(real);proof_recipes_add_constructor(ball);
  Symbol rational=require_rational(topology_state);proof_recipes_add_constructor(rational);fol_fold_begin(&ratfold,rational);
  fol_fold_begin(&minfold,min);fol_fold_begin(&realfold,real);fol_fold_begin(&ballfold,ball);
  Symbol s=term(boolean.P0,X,X),q=term(boolean.P1,X,X),r=Y,positive=term(lt,boolean.False,r),sq=term(lt,s,q),g=term(boolean.And,sq,positive);
  Symbol right=term(add,s,r),bound=term(min,right,q);
  Theorem gap=strict_add(boolean.False,r,s,logic_extract(g,positive));
  Theorem zeroadd=topology_chain(real_eq("real-add-comm",boolean.False,s),real_eq("real-add-zero",s,s));
  gap=logic_rewrite(gap,proof_congruence(lt,zeroadd,real_eq("real-add-comm",r,s)));
  gap=logic_rewrite(gap,lt_first_normalized(s,right));
  Theorem room=min_lower_strict(s,right,q,gap,logic_extract(g,sq));
  Theorem ex=real_use("real-rational-density",s,bound,room);Symbol t=fol_witness(get_thm(ex)->y,true),p=unary(to,t);
  Theorem between=logic_and_right(fol_exists_eliminate(ex));
  Theorem lower=logic_rewrite_reverse(logic_and_left(between),comparison_second_normalized(lt,s,t));
  Theorem upper=logic_rewrite_reverse(logic_and_right(between),lt_first_normalized(t,bound));
  Theorem before=topology_strict_weak(p,bound,q,upper,logic_from_truth(g,min_bound(right,q,true)));
  Theorem near=topology_strict_weak(p,bound,right,upper,logic_from_truth(g,min_bound(right,q,false)));
  Theorem premise=bool_implications_conjoin(logic_extract(g,positive),bool_implications_conjoin(topology_strict_to_weak(s,p,lower),near));
  Theorem member=topology_implication("real-right-ball",term(boolean.Pair,p,s),r,premise);
  member=logic_rewrite(member,proof_congruence(sets.In,real_eq("real-normalize-idempotent",t,t),proof_refl(term(ball,unary(to,s),r))));
  Theorem body=bool_implications_conjoin(logic_from_truth(g,real_truth(topology_state,"real-normalize-valid",t,t)),
    bool_implications_conjoin(lower,bool_implications_conjoin(before,member)));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("real-right-neighbor")->recipe);
  ThmBody statement=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Theorem result=fol_exists_intro(statement.y,p,body);
  fol_fold_end(&ballfold);fol_fold_end(&realfold);fol_fold_end(&minfold);fol_fold_end(&ratfold);proximity_end(folds);return result;
}

/* Shared ordered-field interfaces for independently compiled grid clients. */
Theorem topology_subtract_compare(Symbol a,Symbol b,Symbol c) {
  return subtract_compare(a,b,c);
}
Theorem topology_subtract_swap(Symbol a,Symbol b) {
  return subtract_swap(a,b);
}
Theorem topology_subtract_add_cancel(Symbol a,Symbol b) {
  return subtract_add_cancel(a,b);
}
