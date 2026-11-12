/* Explicit natural bounds reuse denominator clearing and the integer order
 * embedding; all remaining arithmetic stays in the ordered rational field. */
static Theorem rational_positive_natural_bound(void) {
  Symbol d=X,one=boolean.True,zero=boolean.False,less=require_rational_less(state),le=require_rational_le(state);
  Symbol positive=un(require_positive_natural(state),d),opposite=term(less,d,one),h=and(positive,opposite);
  Theorem parts=matched(logic_extract(h,positive),and(un(require_natural(state),d),un(boolean.Not,eq_value(d,zero))));
  Theorem nd=logic_and_left(parts),di=rational_natural_integer(nd),oi=logic_from_truth(h,rational_integer_constant(one));
  Theorem order=logic_eq_rewrite(logic_extract(h,opposite),rational_typed_integer_comparison(true,d,one,di,oi));
  Theorem no=logic_and_left(matched(logic_from_truth(h,rational_one_positive()),and(un(require_natural(state),one),un(boolean.Not,eq_value(one,zero)))));
  Symbol premise=and(un(require_natural(state),d),un(require_natural(state),one));
  Symbol conclusion=eq_value(term(require_integer_less(state),d,one),set_in(d,one));
  Theorem rule=arithmetic_fact("int-less-natural",d,one,term(boolean.Impl,premise,conclusion));
  Theorem compare=use(proof_as_application(rule,boolean.Impl,premise,conclusion),bool_implications_conjoin(nd,no));
  Theorem member=logic_eq_rewrite(matched(order,app(get_thm(compare)->y,equality_axioms.Eq).x),compare);
  Theorem singleton=proof_trans(set_truth(),proof_symm(set_definition(sets.Singleton,zero,zero)));
  Theorem equal=proof_trans(proof_congruence(sets.In,proof_refl(d),singleton),set_singleton_membership(d,zero));
  Theorem denied=rational_deny(logic_contradiction(logic_rewrite(member,equal),logic_and_right(parts),boolean.False));
  Theorem change=proof_diagonal_congruence(boolean.Not,opened(less,d,one));
  change=rational_chain(change,proof_equation_symm(proof_instantiate(boolean.involution,term(le,one,d),Y)));
  return proof_equation(logic_rewrite(denied,change));
}
static Theorem rational_natural_upper(void) {
  Symbol to=require_to_rat(state),num=require_rational_numerator(state),den=require_rational_denominator(state);
  Symbol pos=require_rational_pos(state),mul=require_rational_mul(state),le=require_rational_le(state),less=require_rational_less(state);
  Symbol a=un(to,X),n=un(num,a),d=un(den,a),p=un(pos,n),zero=boolean.False,one=boolean.True;
  Theorem components=rational_components(rational_canonical_valid(rational_totalized(X)));
  Theorem ni=logic_and_left(components),dp=logic_and_right(components);
  Theorem one_le_d=use(rational_template_rule("rat-positive-natural-bound",d,d),dp);
  Theorem scaled=use(rational_template_rule("rat-le-scale",term(boolean.Pair,one,d),n),one_le_d);
  Theorem unit=rational_chain(rational_exact("rat-mul-comm",one,p),rational_exact("rat-mul-one",p,p));
  unit=rational_chain(unit,rational_closed_identity("rat-pos-closed",pos,n,n));
  scaled=rational_order_rewrite(scaled,proof_congruence(le,unit,rational_exact("rat-mul-comm",d,p)));
  Theorem upper=rational_le_chain(n,p,term(mul,p,d),logic_from_truth(boolean.True,proof_equation(rational_positive_part_upper(state,n))),scaled);
  upper=rational_order_rewrite(upper,proof_congruence(le,proof_symm(rational_exact("rat-numerator-product",X,X)),proof_refl(term(mul,p,d))));
  Symbol opposite=term(less,p,a);Theorem di=rational_denominator_integer(rational_canonical_valid(rational_totalized(X)));
  Theorem zi=logic_from_truth(boolean.True,rational_integer_constant(zero));
  Theorem bridge=logic_eq_symmetry(rational_typed_integer_comparison(true,zero,d,zi,di));
  Theorem positive=logic_eq_rewrite(matched(positive_denominator(dp),app(get_thm(bridge)->y,equality_axioms.Eq).x),bridge);
  Theorem greater=scale_positive(p,a,d,logic_assume(opposite),logic_from_truth(opposite,logic_close(positive)));
  greater=rational_order_rewrite(greater,opened(less,term(mul,p,d),term(mul,a,d)));
  Theorem denied=logic_refute(logic_from_truth(opposite,logic_close(upper)),greater);
  /* !less(p,a) is exactly le(a,p). */
  Theorem order=proof_diagonal_congruence(boolean.Not,opened(less,p,a));
  order=rational_chain(order,proof_equation_symm(proof_instantiate(boolean.involution,term(le,a,p),Y)));
  Theorem result=rational_chain(denied,order);
  Theorem part=rational_compatible_unary("rat-pos-integer",pos,n,ni);
  result=rational_chain(result,proof_congruence(le,proof_refl(a),part));
  result=rational_chain(result,rational_comparison_normalize_first(state,le,X,get_thm(part)->f));
  return result;
}
static Theorem rational_natural_successor_schema(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol nat=require_natural(state),p=un(require_to_nat(state),x),next=un(require_successor(state),p);
  Theorem number=logic_from_truth(boolean.True,arithmetic_fact("to-nat-closed",x,x,un(nat,p)));
  Symbol premise=un(nat,p),conclusion=un(nat,next);
  Theorem step=set_fact("nat-successor",p,p,term(boolean.Impl,premise,conclusion));
  Theorem successor=use(proof_as_application(step,boolean.Impl,premise,conclusion),number);
  Symbol member=set_in(p,next),alternatives=term(boolean.Or,set_in(p,p),eq_value(p,p));
  Theorem membership=positive_exact(set_fact("successor-membership",p,p,eq_value(member,alternatives)));
  Theorem reflexive=logic_from_truth(boolean.True,proof_equation(eq_reflexive(p)));
  Theorem inside=logic_rewrite_reverse(logic_or_intro(reflexive,set_in(p,p),true),membership);
  premise=and(un(nat,p),un(nat,next));conclusion=eq_value(term(require_integer_less(state),p,next),member);
  Theorem law=arithmetic_fact("int-less-natural",p,next,term(boolean.Impl,premise,conclusion));
  Theorem comparison=use(proof_as_application(law,boolean.Impl,premise,conclusion),bool_implications_conjoin(number,successor));
  Theorem order=logic_eq_rewrite(inside,logic_eq_symmetry(comparison));
  Theorem bridge=logic_eq_symmetry(rational_typed_integer_comparison(true,p,next,rational_natural_integer(number),rational_natural_integer(successor)));
  return logic_close(bool_implications_conjoin(successor,logic_eq_rewrite(matched(order,app(get_thm(bridge)->y,equality_axioms.Eq).x),bridge)));
}
static Theorem rational_natural_bound(void) {
  Symbol n=un(require_rational_numerator(state),un(require_to_rat(state),X)),p=un(require_to_nat(state),n),next=un(require_successor(state),p);
  const ProofRecipe r={.library=true,.name="rational natural successor bound.v1",.arity=3,.equation=true,.derive=rational_natural_successor_schema};
  proof_recipe_library_template(&r);
  Theorem first=logic_from_truth(boolean.True,rational_template_fact("rat-natural-upper",X,X));
  Theorem second=logic_from_truth(boolean.True,proof_recipe_apply(&r,n,Y,Y));
  Theorem bound=use(rational_template_rule("rat-le-less-transitive",term(boolean.Pair,X,p),next),bool_implications_conjoin(first,logic_and_right(second)));
  return logic_close(bool_implications_conjoin(logic_and_left(second),bound));
}
