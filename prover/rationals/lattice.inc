/* Max is defined by negation duality; its laws reuse the min proofs. */
static Theorem rational_max_negated(Symbol a,Symbol b) {
  Symbol max=require_rational_max(state),min=require_rational_min(state),neg=require_rational_neg(state);
  Symbol m=term(min,un(neg,a),un(neg,b));
  Theorem t=proof_congruence(neg,opened(max,a,b),opened(max,a,b));
  t=rational_chain(t,rational_exact("rat-neg-involution",m,m));
  return rational_chain(t,rational_closed_identity("rat-min-closed",min,un(neg,a),un(neg,b)));
}
static Theorem rational_min_negated(Symbol a,Symbol b) {
  Symbol max=require_rational_max(state),min=require_rational_min(state),neg=require_rational_neg(state);
  Theorem t=opened(max,un(neg,a),un(neg,b));
  Theorem inputs=proof_congruence(min,rational_exact("rat-neg-involution",a,a),rational_exact("rat-neg-involution",b,b));
  inputs=rational_chain(inputs,proof_symm(rational_exact("rat-min-normalize",a,b)));
  return proof_symm(rational_chain(t,proof_congruence(neg,inputs,inputs)));
}
static Theorem rational_max_idempotent(void) {
  Symbol max=require_rational_max(state),neg=require_rational_neg(state),n=un(neg,X);
  Theorem inner=rational_exact("rat-min-idempotent",n,n);
  inner=rational_chain(inner,rational_closed_identity("rat-neg-closed",neg,X,X));
  Theorem t=rational_chain(opened(max,X,X),proof_congruence(neg,inner,inner));
  return eq_introduce(rational_chain(t,rational_exact("rat-neg-involution",X,X)));
}
static Theorem rational_max_commutative(void) {
  Symbol max=require_rational_max(state),neg=require_rational_neg(state);
  Theorem inner=rational_exact("rat-min-comm",un(neg,X),un(neg,Y));
  Theorem t=rational_chain(opened(max,X,Y),proof_congruence(neg,inner,inner));
  return eq_introduce(rational_chain(t,proof_symm(opened(max,Y,X))));
}
static Theorem rational_max_associative(void) {
  Symbol max=require_rational_max(state),min=require_rational_min(state),neg=require_rational_neg(state);
  Symbol a=un(boolean.P0,X),b=un(boolean.P1,X),c=Y,na=un(neg,a),nb=un(neg,b),nc=un(neg,c);
  Theorem left=opened(max,term(max,a,b),c);
  Theorem inner=proof_congruence(min,rational_max_negated(a,b),proof_refl(nc));
  inner=rational_chain(inner,rational_exact("rat-min-assoc",term(boolean.Pair,na,nb),nc));
  left=rational_chain(left,proof_congruence(neg,inner,inner));
  Theorem right=opened(max,a,term(max,b,c));
  inner=proof_congruence(min,proof_refl(na),rational_max_negated(b,c));
  right=rational_chain(right,proof_congruence(neg,inner,inner));
  return eq_introduce(rational_chain(left,proof_symm(right)));
}
static Theorem rational_max_absorption(void) {
  Symbol max=require_rational_max(state),min=require_rational_min(state),neg=require_rational_neg(state),na=un(neg,X),nb=un(neg,Y);
  Theorem t=opened(max,X,term(min,X,Y));
  Theorem inner=proof_congruence(min,proof_refl(na),rational_min_negated(X,Y));
  inner=rational_chain(inner,rational_exact("rat-min-absorption",na,nb));
  inner=rational_chain(inner,rational_closed_identity("rat-neg-closed",neg,X,X));
  t=rational_chain(t,proof_congruence(neg,inner,inner));
  return eq_introduce(rational_chain(t,rational_exact("rat-neg-involution",X,X)));
}
static Theorem rational_max_translate(void) {
  Symbol max=require_rational_max(state),min=require_rational_min(state),neg=require_rational_neg(state),add=require_rational_add(state);
  Symbol a=un(boolean.P0,X),b=un(boolean.P1,X),c=Y,na=un(neg,a),nb=un(neg,b),nc=un(neg,c);
  Theorem t=opened(max,term(add,a,c),term(add,b,c));
  Theorem inner=proof_congruence(min,rational_exact("rat-neg-add",a,c),rational_exact("rat-neg-add",b,c));
  inner=rational_chain(inner,rational_exact("rat-min-translate",term(boolean.Pair,na,nb),nc));
  t=rational_chain(t,proof_congruence(neg,inner,inner));
  t=rational_chain(t,rational_exact("rat-neg-add",term(min,na,nb),nc));
  t=rational_chain(t,proof_congruence(add,proof_symm(opened(max,a,b)),rational_exact("rat-neg-involution",c,c)));
  Theorem total=rational_chain(rational_exact("rat-add-comm",term(max,a,b),un(require_to_rat(state),c)),rational_totalize_first(add,c,term(max,a,b)));
  total=rational_chain(total,rational_exact("rat-add-comm",c,term(max,a,b)));
  return eq_introduce(rational_chain(t,total));
}
/* Small identities stay in rational equational algebra, without choosing a
 * denominator. These also avoid preparing lattice machinery for trivial uses. */
static Theorem rational_unary_zero(Symbol op) {
  Symbol zero=boolean.False;
  Theorem integer=logic_from_truth(boolean.True,rational_integer_constant(zero));
  const char *law=op==require_rational_neg(state)?"rat-neg-integer":"rat-pos-integer";
  Theorem result=rational_compatible_unary(law,op,zero,integer);
  if(op==require_rational_neg(state))
    return rational_chain(result,rational_arithmetic_exact("int-neg-zero",X,Y,un(require_integer_neg(state),zero),zero));
  Symbol nat=un(require_natural(state),zero),eq=eq_value(un(require_to_nat(state),zero),zero);
  Theorem natural=set_fact("nat-zero",X,Y,nat);
  Theorem identity=arithmetic_fact("to-nat-identity",zero,zero,term(boolean.Impl,nat,eq));
  identity=positive_exact(bool_apply_implication(proof_as_application(identity,boolean.Impl,nat,eq),natural));
  return rational_chain(result,identity);
}
static Theorem rational_sub_zero(Symbol x) {
  Symbol sub=require_rational_sub(state),add=require_rational_add(state);
  Theorem t=opened(sub,x,boolean.False);
  t=rational_chain(t,proof_congruence(add,proof_refl(x),rational_unary_zero(require_rational_neg(state))));
  return rational_chain(t,rational_exact("rat-add-zero",x,x));
}
static Theorem rational_min_idempotent(void) {
  Symbol min=require_rational_min(state),to=require_to_rat(state),a=un(to,X);
  Theorem t=opened(min,X,X);
  Theorem rules[]={rational_exact("rat-sub-self",a,a),rational_unary_zero(require_rational_pos(state)),
    rational_sub_zero(a),rational_exact("to-rat-idempotent",X,X)};
  t=rational_chain(t,rational_rewrite(get_thm(t)->f,4,rules));
  return eq_introduce(rational_chain(t,rational_rewrite(get_thm(t)->f,4,rules)));
}
static Theorem rational_pos_nonnegative(void) {
  Symbol min=require_rational_min(state),pos=require_rational_pos(state),p=un(pos,X);
  Theorem t=rational_chain(rational_exact("rat-min-comm",boolean.False,p),opened(min,p,boolean.False));
  Theorem rules[]={rational_closed_identity("rat-pos-closed",pos,X,X),rational_constant_totalized(boolean.False),
    rational_sub_zero(p),rational_exact("rat-pos-idempotent",X,X),rational_exact("rat-sub-self",p,p)};
  for(unsigned i=0;i<3;++i) t=rational_chain(t,rational_rewrite(get_thm(t)->f,5,rules));
  return eq_introduce(t);
}

static Theorem rational_zero_subtract(Symbol x) {
  Symbol sub=require_rational_sub(state),neg=require_rational_neg(state),nx=un(neg,x);
  Theorem t=opened(sub,boolean.False,x);
  t=rational_chain(t,rational_exact("rat-add-comm",boolean.False,nx));
  t=rational_chain(t,rational_exact("rat-add-zero",nx,nx));
  return rational_chain(t,rational_closed_identity("rat-neg-closed",neg,x,x));
}
static Theorem maximum_zero_schema(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol max=require_rational_max(state),min=require_rational_min(state),neg=require_rational_neg(state),sub=require_rational_sub(state),pos=require_rational_pos(state);
  Symbol zero=boolean.False,nx=un(neg,x),px=un(pos,x);
  Theorem t=opened(max,x,zero);
  Theorem inner=proof_congruence(min,proof_refl(nx),rational_unary_zero(neg));
  inner=rational_chain(inner,rational_exact("rat-min-comm",nx,zero));
  inner=rational_chain(inner,opened(min,zero,nx));
  Theorem z=rational_constant_totalized(zero),n=rational_closed_identity("rat-neg-closed",neg,x,x);
  Theorem difference=proof_congruence(sub,z,n);
  difference=rational_chain(difference,rational_zero_subtract(nx));
  difference=rational_chain(difference,rational_exact("rat-neg-involution",x,x));
  Theorem part=proof_diagonal_congruence(pos,difference);
  part=rational_chain(part,proof_symm(rational_exact("rat-pos-normalize",x,x)));
  inner=rational_chain(inner,proof_congruence(sub,z,part));
  inner=rational_chain(inner,rational_zero_subtract(px));
  t=rational_chain(t,proof_diagonal_congruence(neg,inner));
  t=rational_chain(t,rational_exact("rat-neg-involution",px,px));
  return rational_chain(t,rational_closed_identity("rat-pos-closed",pos,x,x));
}

static Theorem rational_max_cases(void) {
  Symbol max=require_rational_max(state),neg=require_rational_neg(state),to=require_to_rat(state);
  Symbol a=X,b=Y,na=un(neg,a),nb=un(neg,b),value=term(max,a,b);
  Theorem cases=logic_from_truth(boolean.True,rational_truth(state,"rat-min-cases",na,nb));
  ThmBody alternatives=app(get_thm(cases)->y,boolean.Or);Theorem branches[2];Symbol inputs[]={a,b},atoms[]={alternatives.x,alternatives.y};
  for(unsigned i=0;i<2;++i) {
    Symbol g=and(boolean.True,atoms[i]);Theorem e=folded_argument(neg,logic_extract(g,atoms[i]));
    e=rational_guarded_chain(guarded_exact(g,opened(max,a,b)),e);
    Theorem end=proof_symm(rational_exact("rat-neg-normalize",un(neg,inputs[i]),un(neg,inputs[i])));
    end=rational_chain(end,rational_exact("rat-neg-involution",inputs[i],inputs[i]));
    e=rational_guarded_chain(e,guarded_exact(g,end));
    branches[i]=logic_or_intro(e,eq_value(value,un(to,inputs[1-i])),i!=0);
  }
  return logic_close(logic_or_cases(cases,branches[0],branches[1]));
}
