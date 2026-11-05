/* Positive-part arithmetic is transferred through fraction equivalence.
 * The integer scaling law handles positive denominators without sign cases. */
static RawFraction rational_raw_positive(Theorem valid) {
  Symbol x=app(get_thm(valid)->y,require_rational_pair_valid(state)).x;
  return rational_raw_result(require_rational_pair_pos(state),x,x,valid,true);
}
static Theorem rational_raw_pos_valid(void) {
  Theorem valid=logic_assume(un(require_rational_pair_valid(state),X));
  return proof_equation(logic_and_left(rational_raw_data(require_rational_pair_pos(state),X,X,valid,true)));
}
static Theorem rational_positive_scale(Symbol n,Theorem denominator) {
  Symbol guard=get_thm(denominator)->x,d=app(get_thm(denominator)->y,require_positive_natural(state)).x;
  Symbol nat=un(require_natural(state),d),p=require_to_nat(state),mul=require_integer_mul(state),pd=un(p,d),pn=un(p,n);
  Theorem number=logic_and_left(matched(denominator,and(nat,un(boolean.Not,eq_value(d,boolean.False)))));
  Theorem law=arithmetic_fact("to-nat-identity",d,d,term(boolean.Impl,nat,eq_value(pd,d)));
  Theorem id=use(proof_as_application(law,boolean.Impl,nat,eq_value(pd,d)),number);
  Theorem left=folded_argument(p,folded_binary_argument(mul,id,n,true));
  Theorem right=folded_binary_argument(mul,id,pn,true);
  Theorem scale=rational_arithmetic_exact("int-positive-part-mul",n,d,un(p,term(mul,n,pd)),term(mul,pn,pd));
  return rational_guarded_chain(rational_guarded_chain(logic_eq_symmetry(left),guarded_exact(guard,scale)),right);
}
static Theorem rational_raw_pos_congruence(void) {
  Theorem parts=rational_equivalence_parts(logic_assume(term(require_rational_equivalent(state),X,Y)));
  Theorem vx=logic_and_left(logic_and_left(parts)),vy=logic_and_right(logic_and_left(parts));
  RawFraction a=rational_raw_positive(vx),b=rational_raw_positive(vy);
  Symbol num=require_rational_numerator(state),p=require_to_nat(state);
  Theorem left=rational_positive_scale(un(num,X),logic_and_right(rational_components(vy)));
  Theorem right=rational_positive_scale(un(num,Y),logic_and_right(rational_components(vx)));
  Theorem cross=folded_argument(p,logic_and_right(parts));
  cross=rational_guarded_chain(rational_guarded_chain(logic_eq_symmetry(left),cross),right);
  return proof_equation(rational_raw_equivalence(a,b,cross));
}
static Theorem rational_raw_pos_normalize(void) {
  Symbol normal=require_rational_normalize(state),op=require_rational_pair_pos(state);
  Theorem eqv=rational_valid_normalized(logic_assume(un(require_rational_pair_valid(state),X)));
  eqv=use(rational_rule("rat-pair-pos-congruence",X,un(normal,X)),eqv);
  return proof_equation(use(rational_rule("rat-normalize-unique",un(op,X),un(op,un(normal,X))),eqv));
}
static Theorem rational_raw_pos_idempotent(void) {
  Symbol p=require_to_nat(state),code=require_rational_pair(state),raw=require_rational_pair_pos(state);
  RawFraction a=rational_coordinates(logic_assume(un(require_rational_pair_valid(state),X)));
  RawFraction b=rational_raw_positive(a.valid);
  Theorem expansion=rational_binary_congruence(code,folded_argument(p,b.num),b.den);
  expansion=rational_guarded_chain(guarded_exact(get_thm(a.valid)->x,opened(raw,b.value,b.value)),expansion);
  Theorem n=guarded_exact(get_thm(a.valid)->x,rational_arithmetic_exact("to-nat-idempotent",a.n,a.n,un(p,un(p,a.n)),un(p,a.n)));
  expansion=rational_guarded_chain(expansion,rational_binary_congruence(code,n,a.den));
  return proof_equation(rational_guarded_chain(expansion,guarded_exact(get_thm(a.valid)->x,proof_symm(opened(raw,X,X)))));
}
static Theorem rational_pos_closed(void) {
  Symbol a=un(require_to_rat(state),X),raw=require_rational_pair_pos(state),op=require_rational_pos(state);
  Theorem valid=use(rational_rule("rat-pair-pos-valid",a,a),rational_canonical_valid(rational_totalized(X)));
  Theorem result=use(rational_rule("rat-normalize-closed",un(raw,a),un(raw,a)),valid);
  Theorem fold=proof_symm(opened(op,X,X));
  return logic_close(logic_rewrite(result,proof_congruence(require_rational(state),fold,fold)));
}
static Theorem rational_pos_idempotent(void) {
  Symbol a=un(require_to_rat(state),X),raw=require_rational_pair_pos(state),b=un(raw,a);
  Symbol normal=require_rational_normalize(state),pos=require_rational_pos(state),px=un(pos,X);
  Theorem valid=rational_canonical_valid(rational_totalized(X));
  Theorem vb=use(rational_rule("rat-pair-pos-valid",a,a),valid);
  Theorem collapse=positive_exact(logic_close(use(rational_rule("rat-pair-pos-normalize",b,b),vb)));
  Theorem result=opened(pos,px,px),total=rational_chain(rational_closed_identity("rat-pos-closed",pos,X,X),opened(pos,X,X));
  result=proof_trans(result,rational_rewrite(get_thm(result)->f,1,&total));
  result=rational_chain(result,proof_symm(collapse));
  Theorem idempotent=positive_exact(logic_close(use(rational_rule("rat-pair-pos-idempotent",a,a),valid)));
  result=rational_chain(result,proof_congruence(normal,idempotent,idempotent));
  return eq_introduce(rational_chain(result,proof_symm(opened(pos,X,X))));
}
static Theorem rational_definition_closed(Symbol op,Symbol outer,const char *law) {
  Theorem expansion=opened(op,X,Y);ThmBody d=app(get_thm(expansion)->f,outer);
  Theorem closed=rational_fact(law,d.x,d.y,un(require_rational(state),d.out));
  Theorem fold=proof_symm(expansion);
  return proof_trans(closed,proof_congruence(require_rational(state),fold,fold));
}
static Theorem rational_max_normalize(void) {
  Symbol op=require_rational_max(state),to=require_to_rat(state);
  Theorem left=opened(op,X,Y),right=opened(op,un(to,X),un(to,Y));
  Theorem rules[]={proof_symm(rational_exact("rat-neg-normalize",X,X)),proof_symm(rational_exact("rat-neg-normalize",Y,Y))};
  right=proof_trans(right,rational_rewrite(get_thm(right)->f,2,rules));
  return eq_introduce(rational_chain(left,proof_symm(right)));
}
