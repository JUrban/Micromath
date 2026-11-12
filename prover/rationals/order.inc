/* Order is derived from the already proved minimum equations. Only totality
 * uses integer comparison through a common positive denominator. */
static Theorem rational_order_rewrite(Theorem statement,Theorem equality) {
  return logic_rewrite(matched(statement,get_thm(equality)->out),equality);
}
static Theorem rational_min_cases(void) {
  Symbol variables[]={X,Y},min=require_rational_min(state),to=require_to_rat(state);
  Symbol code=require_rational_pair(state),normal=require_rational_normalize(state);
  RationalFractionContext c=rational_fraction_context(2,variables);
  Symbol value=term(min,X,Y);
  RationalFractionValue m=rational_fraction_evaluate(value,&c);
  Theorem left=rational_chain(proof_symm(rational_expression_identity(value)),m.equality);
  Symbol a=c.values[0].numerator,b=c.values[1].numerator;
  Theorem cases=proof_equation(arithmetic_minimum_cases(state,a,b));
  ThmBody disjunction=app(get_thm(cases)->f,boolean.Or);
  Symbol choices[]={disjunction.x,disjunction.y};
  Symbol endpoints[]={eq_value(value,un(to,X)),eq_value(value,un(to,Y))};
  Theorem branches[2];
  for (unsigned i=0;i<2;++i) {
    Symbol guard=and(boolean.True,choices[i]);
    Theorem middle=logic_extract(guard,choices[i]);
    Theorem integer=positive_exact(logic_close(rational_integer_identity(c.values[i].integer)));
    middle=rational_guarded_chain(middle,guarded_exact(guard,integer));
    middle=folded_binary_argument(code,middle,c.denominator,false);
    middle=folded_argument(normal,middle);
    middle=rational_guarded_chain(guarded_exact(guard,left),middle);
    middle=rational_guarded_chain(middle,guarded_exact(guard,proof_symm(c.values[i].equality)));
    branches[i]=logic_or_intro(matched(middle,endpoints[i]),endpoints[1-i],i!=0);
  }
  return logic_close(logic_or_cases(logic_from_truth(boolean.True,cases),branches[0],branches[1]));
}
static Theorem rational_le_reflexive(void) {
  Symbol min=require_rational_min(state),to=require_to_rat(state);
  Theorem fact=rational_fact("rat-min-idempotent",X,X,eq_value(term(min,X,X),un(to,X)));
  return rational_chain(fact,proof_symm(opened(require_rational_le(state),X,X)));
}
static Theorem rational_le_total(void) {
  Symbol min=require_rational_min(state),to=require_to_rat(state),le=require_rational_le(state);
  Symbol a=eq_value(term(min,X,Y),un(to,X)),b=eq_value(term(min,X,Y),un(to,Y));
  Theorem fact=rational_fact("rat-min-cases",X,Y,term(boolean.Or,a,b));
  Theorem right=proof_congruence(equality_axioms.Eq,rational_exact("rat-min-comm",X,Y),proof_refl(un(to,Y)));
  right=rational_chain(right,proof_symm(opened(le,Y,X)));
  return rational_chain(fact,proof_congruence(boolean.Or,proof_symm(opened(le,X,Y)),right));
}
static Theorem rational_le_antisymmetric(void) {
  Symbol le=require_rational_le(state),guard=and(term(le,X,Y),term(le,Y,X));
  Theorem first=rational_order_rewrite(logic_and_left(logic_assume(guard)),opened(le,X,Y));
  Theorem second=rational_order_rewrite(logic_and_right(logic_assume(guard)),opened(le,Y,X));
  Theorem result=rational_guarded_chain(logic_eq_symmetry(first),guarded_exact(guard,rational_exact("rat-min-comm",X,Y)));
  return proof_equation(rational_guarded_chain(result,second));
}
static Theorem rational_order_totalized_second(Symbol op,Symbol a,Symbol b,const char *commute) {
  Theorem t=rational_exact(commute,a,un(require_to_rat(state),b));
  t=rational_chain(t,rational_totalize_first(op,b,a));
  return rational_chain(t,rational_exact(commute,b,a));
}
static Theorem rational_le_transitive(void) {
  Symbol le=require_rational_le(state),min=require_rational_min(state);
  Symbol a=un(boolean.P0,X),b=un(boolean.P1,X),c=Y;
  Symbol ab=term(le,a,b),bc=term(le,b,c),guard=and(ab,bc);
  Theorem first=rational_order_rewrite(logic_extract(guard,ab),opened(le,a,b));
  Theorem second=rational_order_rewrite(logic_extract(guard,bc),opened(le,b,c));
  Theorem t=guarded_exact(guard,proof_symm(rational_totalize_first(min,a,c)));
  t=rational_guarded_chain(t,folded_binary_argument(min,logic_eq_symmetry(first),c,false));
  t=rational_guarded_chain(t,guarded_exact(guard,rational_exact("rat-min-assoc",term(boolean.Pair,a,b),c)));
  t=rational_guarded_chain(t,folded_binary_argument(min,second,a,true));
  t=rational_guarded_chain(t,guarded_exact(guard,rational_order_totalized_second(min,a,b,"rat-min-comm")));
  t=rational_guarded_chain(t,first);
  return proof_equation(rational_order_rewrite(t,proof_symm(opened(le,a,c))));
}
static Theorem rational_le_normalized(Symbol a,Symbol b) {
  Symbol le=require_rational_le(state),to=require_to_rat(state);
  Theorem t=opened(le,un(to,a),un(to,b));
  t=rational_chain(t,proof_congruence(equality_axioms.Eq,proof_symm(rational_exact("rat-min-normalize",a,b)),rational_exact("to-rat-idempotent",a,a)));
  return rational_chain(t,proof_symm(opened(le,a,b)));
}
static Theorem rational_le_translate_forward(Symbol a,Symbol b,Symbol c) {
  Symbol le=require_rational_le(state),add=require_rational_add(state),min=require_rational_min(state);
  Symbol guard=term(le,a,b),ac=term(add,a,c);
  Theorem selected=rational_order_rewrite(logic_assume(guard),opened(le,a,b));
  Theorem t=guarded_exact(guard,rational_exact("rat-min-translate",term(boolean.Pair,a,b),c));
  t=rational_guarded_chain(t,folded_binary_argument(add,selected,c,false));
  t=rational_guarded_chain(t,guarded_exact(guard,rational_totalize_first(add,a,c)));
  t=rational_guarded_chain(t,guarded_exact(guard,proof_symm(rational_closed_identity("rat-add-closed",add,a,c))));
  (void)min;
  return rational_order_rewrite(t,proof_symm(opened(le,ac,term(add,b,c))));
}
static Theorem rational_add_cancel_last(Symbol a,Symbol c) {
  Symbol add=require_rational_add(state),negative=un(require_rational_neg(state),c);
  Theorem t=rational_exact("rat-add-assoc",term(boolean.Pair,a,c),negative);
  t=rational_chain(t,proof_congruence(add,proof_refl(a),rational_exact("rat-add-neg",c,c)));
  return rational_chain(t,rational_exact("rat-add-zero",a,a));
}
static Theorem rational_le_translate(void) {
  Symbol a=un(boolean.P0,X),b=un(boolean.P1,X),c=Y,le=require_rational_le(state),add=require_rational_add(state);
  Symbol ac=term(add,a,c),bc=term(add,b,c),nc=un(require_rational_neg(state),c);
  Theorem forward=rational_le_translate_forward(a,b,c),backward=rational_le_translate_forward(ac,bc,nc);
  Theorem endpoints=proof_congruence(le,rational_add_cancel_last(a,c),rational_add_cancel_last(b,c));
  endpoints=rational_chain(endpoints,rational_le_normalized(a,b));
  backward=rational_order_rewrite(backward,endpoints);
  return eq_introduce(bool_implies_antisymm(backward,forward));
}
static Theorem rational_le_chain(Symbol a,Symbol b,Symbol c,Theorem first,Theorem second) {
  return use(rational_rule("rat-le-transitive",term(boolean.Pair,a,b),c),bool_implications_conjoin(first,second));
}
static Theorem rational_le_add(void) {
  Symbol a=un(boolean.P0,X),b=un(boolean.P1,X),c=un(boolean.P0,Y),d=un(boolean.P1,Y);
  Symbol le=require_rational_le(state),add=require_rational_add(state),ab=term(le,a,b),cd=term(le,c,d),guard=and(ab,cd);
  Theorem first=rational_order_rewrite(logic_extract(guard,ab),proof_symm(rational_exact("rat-le-translate",term(boolean.Pair,a,b),c)));
  Theorem second=rational_order_rewrite(logic_extract(guard,cd),proof_symm(rational_exact("rat-le-translate",term(boolean.Pair,c,d),b)));
  second=rational_order_rewrite(second,proof_congruence(le,rational_exact("rat-add-comm",c,b),rational_exact("rat-add-comm",d,b)));
  return proof_equation(rational_le_chain(term(add,a,c),term(add,b,c),term(add,b,d),first,second));
}
static Theorem rational_le_scale(void) {
  Symbol a=un(boolean.P0,X),b=un(boolean.P1,X),c=un(require_rational_pos(state),Y);
  Symbol le=require_rational_le(state),mul=require_rational_mul(state),guard=term(le,a,b);
  Theorem selected=rational_order_rewrite(logic_assume(guard),opened(le,a,b));
  Theorem t=guarded_exact(guard,rational_exact("rat-min-mul-nonnegative",X,Y));
  t=rational_guarded_chain(t,folded_binary_argument(mul,selected,c,false));
  t=rational_guarded_chain(t,guarded_exact(guard,rational_totalize_first(mul,a,c)));
  t=rational_guarded_chain(t,guarded_exact(guard,proof_symm(rational_closed_identity("rat-mul-closed",mul,a,c))));
  return proof_equation(rational_order_rewrite(t,proof_symm(opened(le,term(mul,a,c),term(mul,b,c)))));
}
static Theorem rational_less_le(void) {
  Symbol le=require_rational_le(state),less=require_rational_less(state),guard=term(less,X,Y);
  Symbol ab=term(le,X,Y),ba=term(le,Y,X),goal=ab;
  Theorem denied=rational_order_rewrite(logic_assume(guard),opened(less,X,Y));
  Theorem total=logic_from_truth(guard,rational_fact("rat-le-total",X,Y,term(boolean.Or,ab,ba)));
  Symbol yes=and(guard,ab),no=and(guard,ba);
  Theorem result=logic_or_cases(total,logic_extract(yes,goal),logic_contradiction(logic_extract(no,ba),logic_weaken(no,denied),goal));
  return proof_equation(result);
}
static Theorem rational_mul_cancel(void) {
  Symbol a=un(boolean.P0,X),b=un(boolean.P1,X),c=Y;
  Symbol mul=require_rational_mul(state),inverse=un(require_rational_inv(state),c),to=require_to_rat(state);
  Symbol nz=un(boolean.Not,eq_value(un(to,c),boolean.False));
  Symbol equal=eq_value(term(mul,a,c),term(mul,b,c)),guard=and(nz,equal);
  Theorem inverse_law=use(rational_rule("rat-mul-inv",c,c),logic_extract(guard,nz));
  Theorem middle=folded_binary_argument(mul,logic_extract(guard,equal),inverse,false);
  Theorem ends[2];Symbol args[]={a,b};
  for (unsigned i=0;i<2;++i) {
    Symbol v=args[i];
    Theorem t=guarded_exact(guard,rational_exact("rat-mul-assoc",term(boolean.Pair,v,c),inverse));
    t=rational_guarded_chain(t,folded_binary_argument(mul,inverse_law,v,true));
    ends[i]=rational_guarded_chain(t,guarded_exact(guard,rational_exact("rat-mul-one",v,v)));
  }
  return proof_equation(rational_guarded_chain(rational_guarded_chain(logic_eq_symmetry(ends[0]),middle),ends[1]));
}
static Theorem rational_less_add(void) {
  Symbol a=un(boolean.P0,X),b=un(boolean.P1,X),c=un(boolean.P0,Y),d=un(boolean.P1,Y);
  Symbol le=require_rational_le(state),less=require_rational_less(state),add=require_rational_add(state);
  Symbol ab=term(less,a,b),cd=term(le,c,d),guard=and(ab,cd);
  Symbol ac=term(add,a,c),bc=term(add,b,c),bd=term(add,b,d),opposite=term(le,bd,ac),local=and(guard,opposite);
  Theorem first=rational_order_rewrite(logic_extract(local,cd),proof_symm(rational_exact("rat-le-translate",term(boolean.Pair,c,d),b)));
  first=rational_order_rewrite(first,proof_congruence(le,rational_exact("rat-add-comm",c,b),rational_exact("rat-add-comm",d,b)));
  Theorem result=rational_le_chain(bc,bd,ac,first,logic_extract(local,opposite));
  result=rational_order_rewrite(result,rational_exact("rat-le-translate",term(boolean.Pair,b,a),c));
  Theorem denied=rational_order_rewrite(logic_extract(local,ab),opened(less,a,b));
  result=rational_deny(logic_contradiction(result,denied,boolean.False));
  return proof_equation(rational_order_rewrite(result,proof_symm(opened(less,ac,bd))));
}
static Theorem rational_less_scale(void) {
  Symbol a=un(boolean.P0,X),b=un(boolean.P1,X),part=require_rational_pos(state),c=un(part,Y);
  Symbol le=require_rational_le(state),less=require_rational_less(state),mul=require_rational_mul(state),min=require_rational_min(state);
  Symbol ab=term(less,a,b),nz=un(boolean.Not,eq_value(c,boolean.False)),guard=and(ab,nz);
  Symbol ac=term(mul,a,c),bc=term(mul,b,c),opposite=term(le,bc,ac),local=and(guard,opposite),m=term(min,b,a);
  Theorem selected=rational_order_rewrite(logic_extract(local,opposite),opened(le,bc,ac));
  Theorem t=guarded_exact(local,proof_symm(rational_exact("rat-min-mul-nonnegative",term(boolean.Pair,b,a),Y)));
  t=rational_guarded_chain(t,selected);
  t=rational_guarded_chain(t,guarded_exact(local,rational_closed_identity("rat-mul-closed",mul,b,c)));
  Theorem zero=proof_congruence(equality_axioms.Eq,rational_closed_identity("rat-pos-closed",part,Y,Y),proof_refl(boolean.False));
  zero=proof_congruence(boolean.Not,zero,zero);
  Theorem nonzero=rational_order_rewrite(logic_extract(local,nz),proof_symm(zero));
  t=use(rational_rule("rat-mul-cancel",term(boolean.Pair,m,b),c),bool_implications_conjoin(nonzero,t));
  t=rational_guarded_chain(guarded_exact(local,proof_symm(rational_closed_identity("rat-min-closed",min,b,a))),t);
  t=rational_order_rewrite(t,proof_symm(opened(le,b,a)));
  Theorem denied=rational_order_rewrite(logic_extract(local,ab),opened(less,a,b));
  t=rational_deny(logic_contradiction(t,denied,boolean.False));
  return proof_equation(rational_order_rewrite(t,proof_symm(opened(less,ac,bc))));
}
static Theorem rational_le_from_equality(Symbol a,Symbol b,Theorem equality) {
  Symbol guard=get_thm(equality)->x,to=require_to_rat(state),min=require_rational_min(state),le=require_rational_le(state);
  Theorem t=guarded_exact(guard,rational_exact("rat-min-normalize",a,b));
  t=rational_guarded_chain(t,folded_binary_argument(min,logic_eq_symmetry(equality),un(to,a),true));
  t=rational_guarded_chain(t,guarded_exact(guard,rational_exact("rat-min-idempotent",un(to,a),un(to,a))));
  t=rational_guarded_chain(t,guarded_exact(guard,rational_exact("to-rat-idempotent",a,a)));
  return rational_order_rewrite(t,proof_symm(opened(le,a,b)));
}
static Theorem rational_eq_order(void) {
  Symbol to=require_to_rat(state),guard=eq_value(un(to,X),un(to,Y));
  Theorem first=rational_le_from_equality(X,Y,logic_assume(guard));
  Theorem second=rational_le_from_equality(Y,X,logic_eq_symmetry(logic_assume(guard)));
  Theorem forward=bool_implications_conjoin(first,second),backward=rational_rule("rat-le-antisymmetric",X,Y);
  backward=matched(backward,get_thm(forward)->x);
  if(get_thm(backward)->x!=get_thm(forward)->y)
    backward=logic_change_guard(backward,fol_equal(get_thm(backward)->x,get_thm(forward)->y));
  return eq_introduce(bool_implies_antisymm(forward,backward));
}
static Theorem rational_less_translate(void) {
  Symbol a=un(boolean.P0,X),b=un(boolean.P1,X),less=require_rational_less(state),add=require_rational_add(state);
  Theorem t=opened(less,term(add,a,Y),term(add,b,Y));
  t=rational_chain(t,proof_diagonal_congruence(boolean.Not,rational_exact("rat-le-translate",term(boolean.Pair,b,a),Y)));
  return eq_introduce(rational_chain(t,proof_symm(opened(less,a,b))));
}
static Theorem rational_order_difference(bool strict) {
  Symbol compare=strict?require_rational_less(state):require_rational_le(state),negative=un(require_rational_neg(state),Y);
  Theorem t=proof_symm(rational_exact(strict?"rat-less-translate":"rat-le-translate",term(boolean.Pair,X,Y),negative));
  Theorem first=proof_symm(opened(require_rational_sub(state),X,Y)),second=rational_exact("rat-add-neg",Y,Y);
  return eq_introduce(rational_chain(t,proof_congruence(compare,first,second)));
}
static Theorem rational_less_irreflexive(void) {
  Symbol less=require_rational_less(state),comparison=term(require_rational_le(state),X,X);
  Theorem t=proof_diagonal_congruence(boolean.Not,opened(less,X,X));
  t=rational_chain(t,proof_equation_symm(proof_instantiate(boolean.involution,comparison,Y)));
  Theorem fact=rational_fact("rat-le-reflexive",X,X,comparison);
  return rational_chain(fact,proof_symm(t));
}

static Theorem comparison_negated(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol add=require_rational_add(state),neg=require_rational_neg(state),sum=term(add,a,b);
  const char *law=op==require_rational_le(state)?"rat-le-translate":"rat-less-translate";
  theory_require(op==require_rational_le(state) || op==require_rational_less(state),"rational comparison operator");
  Theorem t=proof_symm(rational_exact(law,term(boolean.Pair,un(neg,b),un(neg,a)),sum));
  Theorem left=rational_chain(rational_exact("rat-add-comm",un(neg,b),sum),rational_add_cancel_last(a,b));
  Theorem right=rational_exact("rat-add-comm",un(neg,a),sum);
  right=rational_chain(right,proof_congruence(add,rational_exact("rat-add-comm",a,b),proof_refl(un(neg,a))));
  right=rational_chain(right,rational_add_cancel_last(b,a));
  t=rational_chain(t,proof_congruence(op,left,right));
  return rational_chain(t,rational_comparison_normalized(state,op,a,b));
}
