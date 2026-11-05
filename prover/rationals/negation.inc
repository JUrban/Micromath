/* Negation acts on the numerator. Transfer it through normalization once,
 * then derive the public additive-group laws by exact equalities. */
static RawFraction rational_raw_negative(Theorem valid) {
  Symbol x=app(get_thm(valid)->y,require_rational_pair_valid(state)).x;
  return rational_raw_result(require_rational_pair_neg(state),x,x,valid,true);
}
static Theorem rational_raw_neg_valid(void) {
  Theorem valid=logic_assume(un(require_rational_pair_valid(state),X));
  return proof_equation(logic_and_left(rational_raw_data(require_rational_pair_neg(state),X,X,valid,true)));
}
static Theorem rational_multiply_negative(Symbol n,Symbol d) {
  Symbol mul=require_integer_mul(state),neg=require_integer_neg(state);
  return rational_arithmetic_exact("int-mul-neg-left",n,d,term(mul,un(neg,n),d),un(neg,term(mul,n,d)));
}
static Theorem rational_raw_neg_congruence(void) {
  Theorem parts=rational_equivalence_parts(logic_assume(term(require_rational_equivalent(state),X,Y)));
  RawFraction a=rational_raw_negative(logic_and_left(logic_and_left(parts)));
  RawFraction b=rational_raw_negative(logic_and_right(logic_and_left(parts)));
  Symbol neg=require_integer_neg(state),guard=get_thm(parts)->x;
  Theorem cross=folded_argument(neg,logic_and_right(parts));
  cross=logic_eq_transitive(guarded_exact(guard,rational_multiply_negative(app(a.n,neg).x,b.d)),cross);
  cross=logic_eq_transitive(cross,guarded_exact(guard,proof_symm(rational_multiply_negative(app(b.n,neg).x,a.d))));
  return proof_equation(rational_raw_equivalence(a,b,cross));
}
static Theorem rational_raw_neg_normalize(void) {
  Symbol normal=require_rational_normalize(state),op=require_rational_pair_neg(state);
  Theorem eqv=rational_valid_normalized(logic_assume(un(require_rational_pair_valid(state),X)));
  eqv=use(rational_rule("rat-pair-neg-congruence",X,un(normal,X)),eqv);
  return proof_equation(use(rational_rule("rat-normalize-unique",un(op,X),un(op,un(normal,X))),eqv));
}
static Theorem rational_raw_add_neg(void) {
  RawFraction a=rational_coordinates(logic_assume(un(require_rational_pair_valid(state),X)));
  RawFraction b=rational_raw_negative(a.valid),sum=rational_raw_composed(true,a,b);
  Symbol mul=require_integer_mul(state),add=require_integer_add(state),neg=require_integer_neg(state),p=term(mul,a.n,a.d);
  Theorem calculation=proof_congruence(add,proof_refl(p),rational_multiply_negative(a.n,a.d));
  calculation=proof_trans(calculation,rational_arithmetic_exact("int-add-neg",p,p,term(add,p,un(neg,p)),boolean.False));
  Theorem numerator=logic_eq_transitive(sum.num,guarded_exact(get_thm(a.valid)->x,calculation));
  return proof_equation(rational_zero_numerator(sum.valid,numerator));
}
static Theorem rational_raw_neg_involution(void) {
  Symbol neg=require_integer_neg(state),code=require_rational_pair(state),raw=require_rational_pair_neg(state);
  RawFraction a=rational_coordinates(logic_assume(un(require_rational_pair_valid(state),X)));
  RawFraction b=rational_raw_negative(a.valid);
  Theorem expansion=rational_binary_congruence(code,folded_argument(neg,b.num),b.den);
  expansion=logic_eq_transitive(guarded_exact(get_thm(a.valid)->x,opened(raw,b.value,b.value)),expansion);
  Theorem n=guarded_exact(get_thm(a.valid)->x,rational_arithmetic_exact("int-neg-involution",a.n,a.n,un(neg,un(neg,a.n)),un(require_to_int(state),a.n)));
  n=logic_eq_transitive(n,rational_integer_identity(logic_and_left(rational_components(a.valid))));
  expansion=logic_eq_transitive(expansion,rational_binary_congruence(code,n,a.den));
  return proof_equation(logic_eq_transitive(expansion,use(rational_rule("rat-pair-roundtrip",X,X),a.valid)));
}
static Theorem rational_neg_closed(void) {
  Symbol a=un(require_to_rat(state),X),raw=require_rational_pair_neg(state),op=require_rational_neg(state);
  Theorem valid=use(rational_rule("rat-pair-neg-valid",a,a),rational_canonical_valid(rational_totalized(X)));
  Theorem result=use(rational_rule("rat-normalize-closed",un(raw,a),un(raw,a)),valid);
  Theorem fold=proof_symm(opened(op,X,X));
  return logic_close(logic_rewrite(result,proof_congruence(require_rational(state),fold,fold)));
}
static Theorem rational_neg_totalized(Symbol x) {
  Symbol op=require_rational_neg(state),value=un(op,x);
  Theorem closed=rational_fact("rat-neg-closed",x,x,un(require_rational(state),value));
  Theorem total=positive_exact(bool_apply_implication(rational_rule("to-rat-identity",value,value),closed));
  return proof_trans(total,opened(op,x,x));
}
static Theorem rational_add_neg(void) {
  Symbol a=un(require_to_rat(state),X),raw=require_rational_pair_neg(state),b=un(raw,a);
  Symbol neg=require_rational_neg(state),add=require_rational_add(state);
  Theorem canonical=rational_totalized(X),valid=rational_canonical_valid(canonical);
  Theorem vb=use(rational_rule("rat-pair-neg-valid",a,a),valid);
  Theorem collapse=positive_exact(logic_close(use(rational_rule("rat-pair-add-normalize",a,b),bool_implications_conjoin(valid,vb))));
  Theorem na=positive_exact(logic_close(rational_canonical_fixed(canonical)));
  collapse=proof_trans(collapse,rational_rewrite(get_thm(collapse)->f,1,&na));
  Theorem result=opened(add,X,un(neg,X)),total=rational_neg_totalized(X);
  result=proof_trans(result,rational_rewrite(get_thm(result)->f,1,&total));
  result=proof_trans(result,proof_symm(collapse));
  Theorem zero=positive_exact(logic_close(use(rational_rule("rat-pair-add-neg",a,a),valid)));
  result=proof_trans(result,fol_equal(get_thm(result)->f,get_thm(zero)->out));
  return eq_introduce(proof_trans(result,zero));
}
static Theorem rational_neg_involution(void) {
  Symbol a=un(require_to_rat(state),X),raw=require_rational_pair_neg(state),b=un(raw,a);
  Symbol normal=require_rational_normalize(state),neg=require_rational_neg(state);
  Theorem canonical=rational_totalized(X),valid=rational_canonical_valid(canonical);
  Theorem vb=use(rational_rule("rat-pair-neg-valid",a,a),valid);
  Theorem collapse=positive_exact(logic_close(use(rational_rule("rat-pair-neg-normalize",b,b),vb)));
  Theorem result=opened(neg,un(neg,X),un(neg,X)),total=rational_neg_totalized(X);
  result=proof_trans(result,rational_rewrite(get_thm(result)->f,1,&total));
  result=proof_trans(result,proof_symm(collapse));
  Theorem involution=positive_exact(logic_close(use(rational_rule("rat-pair-neg-involution",a,a),valid)));
  result=proof_trans(result,proof_congruence(normal,involution,involution));
  return eq_introduce(proof_trans(result,positive_exact(logic_close(rational_canonical_fixed(canonical)))));
}
static Theorem rational_sub_self(void) {
  return eq_introduce(proof_trans(opened(require_rational_sub(state),X,X),rational_exact("rat-add-neg",X,X)));
}
static Theorem rational_sub_add(void) {
  Symbol add=require_rational_add(state),neg=un(require_rational_neg(state),Y);
  Theorem result=proof_congruence(add,opened(require_rational_sub(state),X,Y),proof_refl(Y));
  Theorem assoc=rational_exact("rat-add-assoc",term(boolean.Pair,X,neg),Y);
  result=proof_trans(result,fol_equal(get_thm(result)->f,get_thm(assoc)->out));
  result=proof_trans(result,assoc);
  Theorem inside=rational_exact("rat-add-comm",neg,Y),inverse=rational_exact("rat-add-neg",Y,Y);
  inside=proof_trans(inside,fol_equal(get_thm(inside)->f,get_thm(inverse)->out));
  inside=proof_trans(inside,inverse);
  Theorem lifted=proof_congruence(add,proof_refl(X),inside);
  result=proof_trans(result,fol_equal(get_thm(result)->f,get_thm(lifted)->out));
  result=proof_trans(result,lifted);
  Theorem unit=rational_exact("rat-add-zero",X,X);
  result=proof_trans(result,fol_equal(get_thm(result)->f,get_thm(unit)->out));
  return eq_introduce(proof_trans(result,unit));
}
static Theorem rational_sub_closed(void) {
  Symbol neg=un(require_rational_neg(state),Y);
  Theorem closed=rational_fact("rat-add-closed",X,neg,un(require_rational(state),term(require_rational_add(state),X,neg)));
  Theorem fold=proof_symm(opened(require_rational_sub(state),X,Y));
  return proof_trans(closed,proof_congruence(require_rational(state),fold,fold));
}
static Theorem rational_sub_normalize(void) {
  Symbol sub=require_rational_sub(state),add=require_rational_add(state),neg=require_rational_neg(state),to=require_to_rat(state);
  Theorem left=opened(sub,X,Y),right=opened(sub,un(to,X),un(to,Y));
  Theorem negative=proof_symm(rational_exact("rat-neg-normalize",Y,Y));
  right=proof_trans(right,rational_rewrite(get_thm(right)->f,1,&negative));
  right=rational_chain(right,rational_totalize_first(add,X,un(neg,Y)));
  return eq_introduce(rational_chain(left,proof_symm(right)));
}
static Theorem rational_add_exchange(Symbol a,Symbol b,Symbol c) {
  Symbol add=require_rational_add(state);
  Theorem result=rational_exact("rat-add-assoc",term(boolean.Pair,a,b),c);
  result=rational_chain(result,proof_congruence(add,proof_refl(a),rational_exact("rat-add-comm",b,c)));
  return rational_chain(result,proof_symm(rational_exact("rat-add-assoc",term(boolean.Pair,a,c),b)));
}
static Theorem rational_neg_add(void) {
  Symbol add=require_rational_add(state),neg=require_rational_neg(state);
  Symbol nx=un(neg,X),ny=un(neg,Y),sum=term(add,X,Y),v=term(add,nx,ny),ns=un(neg,sum);
  /* (x+y)+(-x+-y) = ((x+-x)+y)+-y = 0. */
  Theorem zero=proof_symm(rational_exact("rat-add-assoc",term(boolean.Pair,sum,nx),ny));
  zero=rational_chain(zero,proof_congruence(add,rational_add_exchange(X,Y,nx),proof_refl(ny)));
  Theorem cancel=rational_exact("rat-add-neg",X,X);
  zero=rational_chain(zero,proof_congruence(add,proof_congruence(add,cancel,proof_refl(Y)),proof_refl(ny)));
  Theorem unit=rational_chain(rational_exact("rat-add-comm",boolean.False,Y),rational_exact("rat-add-zero",Y,Y));
  zero=rational_chain(zero,proof_congruence(add,unit,proof_refl(ny)));
  zero=rational_chain(zero,rational_totalize_first(add,Y,ny));
  zero=rational_chain(zero,rational_exact("rat-add-neg",Y,Y));
  /* -sum = -sum+0 = -sum+(sum+v) = (-sum+sum)+v = v. */
  Theorem closed=rational_fact("rat-neg-closed",sum,sum,un(require_rational(state),ns));
  Theorem identity=positive_exact(bool_apply_implication(rational_rule("to-rat-identity",ns,ns),closed));
  Theorem result=rational_chain(proof_symm(identity),proof_symm(rational_exact("rat-add-zero",ns,ns)));
  result=rational_chain(result,proof_congruence(add,proof_refl(ns),proof_symm(zero)));
  result=rational_chain(result,proof_symm(rational_exact("rat-add-assoc",term(boolean.Pair,ns,sum),v)));
  cancel=rational_chain(rational_exact("rat-add-comm",ns,sum),rational_exact("rat-add-neg",sum,sum));
  result=rational_chain(result,proof_congruence(add,cancel,proof_refl(v)));
  result=rational_chain(result,rational_exact("rat-add-comm",boolean.False,v));
  result=rational_chain(result,rational_exact("rat-add-zero",v,v));
  closed=rational_fact("rat-add-closed",nx,ny,un(require_rational(state),v));
  identity=positive_exact(bool_apply_implication(rational_rule("to-rat-identity",v,v),closed));
  return eq_introduce(rational_chain(result,identity));
}
