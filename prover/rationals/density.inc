/* Density uses an algebraic midpoint certificate. Its order proof only adds
 * inequalities: it does not unfold fractions or prove positivity of 1/2. */
static Theorem rational_midpoint_double(void) {
  Symbol mid=require_rational_midpoint(state),add=require_rational_add(state),mul=require_rational_mul(state);
  Symbol sum=term(add,X,Y),two=definition_symbol(state,"set.Two");
  RationalCalculator *calculator=rational_calculator_begin(state);
  RationalNumber half={boolean.True,two},result;
  Symbol h=rational_number_value(calculator,half);
  Theorem d=opened(mid,X,Y);
  Theorem t=proof_congruence(add,d,d);
  t=rational_chain(t,proof_symm(rational_exact("rat-distributive",term(boolean.Pair,sum,h),h)));
  Theorem doubled=rational_calculate_add(calculator,half,half,&result);
  theory_require(get_thm(doubled)->f==boolean.True,"half plus half is one");
  t=rational_chain(t,proof_congruence(mul,proof_refl(sum),doubled));
  t=rational_chain(t,rational_exact("rat-mul-one",sum,sum));
  t=rational_chain(t,rational_closed_identity("rat-add-closed",add,X,Y));
  rational_calculator_end(calculator);return eq_introduce(t);
}
static Theorem rational_midpoint_between(void) {
  Symbol mid=require_rational_midpoint(state),add=require_rational_add(state),less=require_rational_less(state);
  proof_recipes_add_constructor(mid);
  Symbol m=term(mid,X,Y),sum=term(add,X,Y),guard=term(less,X,Y);
  Theorem doubled=rational_exact("rat-midpoint-double",X,Y),branches[2];
  for(unsigned side=0;side<2;++side) {
    Symbol goal=side?term(less,m,Y):term(less,X,m);
    Symbol local=and(guard,un(boolean.Not,goal));
    Symbol a=side?Y:m,b=side?m:X;
    Theorem reverse=rational_order_rewrite(logic_extract(local,un(boolean.Not,goal)),
      proof_diagonal_congruence(boolean.Not,opened(less,side?m:X,side?Y:m)));
    reverse=logic_rewrite(reverse,proof_equation_symm(proof_instantiate(boolean.involution,term(require_rational_le(state),a,b),Y)));
    Theorem scaled=use(rational_template_rule("rat-le-add",term(boolean.Pair,a,b),term(boolean.Pair,a,b)),bool_implications_conjoin(reverse,reverse));
    Theorem expand=side?proof_congruence(require_rational_le(state),proof_refl(term(add,Y,Y)),doubled):
      proof_congruence(require_rational_le(state),doubled,proof_refl(term(add,X,X)));
    scaled=rational_order_rewrite(scaled,expand);
    Theorem strict=rational_order_rewrite(logic_extract(local,guard),
      proof_symm(rational_exact("rat-less-translate",term(boolean.Pair,X,Y),side?Y:X)));
    if(!side)strict=rational_order_rewrite(strict,proof_congruence(less,proof_refl(term(add,X,X)),rational_exact("rat-add-comm",Y,X)));
    strict=rational_order_rewrite(strict,opened(less,side?sum:term(add,X,X),side?term(add,Y,Y):sum));
    Theorem denied=logic_refute(scaled,strict);
    denied=proof_trans(denied,proof_symm(bool_implies_not_and(guard,goal)));
    branches[side]=proof_as_application(denied,boolean.Impl,guard,goal);
  }
  return proof_equation(bool_implications_conjoin(branches[0],branches[1]));
}

static Theorem rational_predecessor_less(void) {
  Symbol sub=require_rational_sub(state),less=require_rational_less(state);
  Symbol a=term(sub,X,boolean.True),zero=boolean.False,one=boolean.True;
  RationalCalculator *calculator=rational_calculator_begin(state);
  Theorem positive=rational_natural_not_le_zero(calculator,one);
  positive=rational_chain(positive,proof_symm(opened(less,zero,one)));
  Theorem t=rational_chain(positive,proof_symm(rational_exact("rat-less-translate",term(boolean.Pair,zero,one),a)));
  Theorem left=rational_chain(rational_exact("rat-add-comm",zero,a),rational_exact("rat-add-zero",a,a));
  left=rational_chain(left,rational_closed_identity("rat-sub-closed",sub,X,one));
  Theorem right=rational_chain(rational_exact("rat-add-comm",one,a),rational_exact("rat-sub-add",X,one));
  t=rational_chain(t,proof_congruence(less,left,right));
  t=rational_chain(t,proof_congruence(less,proof_symm(rational_closed_identity("rat-sub-closed",sub,X,one)),proof_refl(un(require_to_rat(state),X))));
  t=rational_chain(t,rational_comparison_normalized(state,less,a,X));
  rational_calculator_end(calculator);return t;
}

static Theorem rational_less_transitive(void) {
  Symbol a=un(boolean.P0,X),b=un(boolean.P1,X),c=Y,less=require_rational_less(state),le=require_rational_le(state);
  Symbol ab=term(less,a,b),bc=term(less,b,c),guard=and(ab,bc),goal=term(less,a,c);
  Symbol local=and(guard,un(boolean.Not,goal));
  Theorem ca=rational_order_rewrite(logic_extract(local,un(boolean.Not,goal)),proof_diagonal_congruence(boolean.Not,opened(less,a,c)));
  ca=logic_rewrite(ca,proof_equation_symm(proof_instantiate(boolean.involution,term(le,c,a),Y)));
  Theorem weak=use(rational_rule("rat-less-le",a,b),logic_extract(local,ab));
  Theorem cb=rational_le_chain(c,a,b,ca,weak);
  Theorem denied=rational_order_rewrite(logic_extract(local,bc),opened(less,b,c));
  return proof_trans(logic_refute(cb,denied),proof_symm(bool_implies_not_and(guard,goal)));
}

/* A reusable exact cancellation law for strict sum bounds. */
static Theorem less_subtract_schema(Symbol a,Symbol b,Symbol c) {
  Symbol less=require_rational_less(state),add=require_rational_add(state),sub=require_rational_sub(state);
  Symbol difference=term(sub,a,b),sum=term(add,c,b);
  Theorem t=proof_symm(rational_exact("rat-less-translate",term(boolean.Pair,difference,c),b));
  t=rational_chain(t,proof_congruence(less,rational_exact("rat-sub-add",a,b),proof_refl(sum)));
  t=rational_chain(t,proof_congruence(less,proof_refl(un(require_to_rat(state),a)),
    proof_symm(rational_closed_identity("rat-add-closed",add,c,b))));
  return rational_chain(t,rational_comparison_normalized(state,less,a,sum));
}

/* Both mixed transitivity rules share the same weak-order argument. */
static Theorem rational_mixed_transitive(bool first_strict) {
  Symbol a=un(boolean.P0,X),b=un(boolean.P1,X),c=Y,less=require_rational_less(state),le=require_rational_le(state);
  Symbol first=term(first_strict?less:le,a,b),second=term(first_strict?le:less,b,c),g=and(first,second),goal=term(less,a,c),h=and(g,un(boolean.Not,goal));
  Theorem ca=rational_order_rewrite(logic_extract(h,un(boolean.Not,goal)),proof_diagonal_congruence(boolean.Not,opened(less,a,c)));
  ca=logic_rewrite(ca,proof_equation_symm(proof_instantiate(boolean.involution,term(le,c,a),Y)));
  Theorem reverse=first_strict?rational_le_chain(b,c,a,logic_extract(h,second),ca):rational_le_chain(c,a,b,ca,logic_extract(h,first));
  Theorem denied=rational_order_rewrite(logic_extract(h,first_strict?first:second),opened(less,first_strict?a:b,first_strict?b:c));
  return proof_trans(logic_refute(reverse,denied),proof_symm(bool_implies_not_and(g,goal)));
}
