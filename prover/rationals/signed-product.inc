/* A polynomial identity over positive and negative parts. All transformations
 * use field equations; no fraction coordinates or sign case splits. */
static Theorem rational_sub_product(Symbol a,Symbol b,Symbol c) {
  Symbol mul=require_rational_mul(state),sub=require_rational_sub(state),neg=require_rational_neg(state),add=require_rational_add(state);
  Theorem t=rational_chain(rational_exact("rat-mul-comm",term(sub,a,b),c),proof_congruence(mul,proof_refl(c),opened(sub,a,b)));
  t=rational_chain(t,rational_exact("rat-distributive",term(boolean.Pair,c,a),un(neg,b)));
  Theorem right=rational_chain(rational_exact("rat-mul-comm",c,un(neg,b)),proof_symm(rational_negative_product(state,b,c)));
  t=rational_chain(t,proof_congruence(add,rational_exact("rat-mul-comm",c,a),right));
  return rational_chain(t,proof_symm(opened(sub,term(mul,a,c),term(mul,b,c))));
}
static Theorem rational_signed_product(void) {
  Symbol pos=require_rational_pos(state),neg=require_rational_neg(state),mul=require_rational_mul(state),add=require_rational_add(state),sub=require_rational_sub(state);
  Symbol a=un(pos,X),b=un(pos,un(neg,X)),c=un(pos,Y),d=un(pos,un(neg,Y));
  Symbol A=term(mul,a,c),B=term(mul,a,d),C=term(mul,b,c),D=term(mul,b,d),cd=term(sub,c,d);
  Theorem t=rational_exact("rat-mul-normalize",X,Y);
  t=rational_chain(t,proof_congruence(mul,proof_symm(rational_exact("rat-pos-decompose",X,X)),proof_symm(rational_exact("rat-pos-decompose",Y,Y))));
  t=rational_chain(t,rational_sub_product(a,b,cd));
  Theorem l=rational_chain(rational_exact("rat-mul-comm",a,cd),rational_sub_product(c,d,a));
  l=rational_chain(l,proof_congruence(sub,rational_exact("rat-mul-comm",c,a),rational_exact("rat-mul-comm",d,a)));
  Theorem r=rational_chain(rational_exact("rat-mul-comm",b,cd),rational_sub_product(c,d,b));
  r=rational_chain(r,proof_congruence(sub,rational_exact("rat-mul-comm",c,b),rational_exact("rat-mul-comm",d,b)));
  t=rational_chain(t,proof_congruence(sub,l,r));
  t=rational_chain(t,opened(sub,term(sub,A,B),term(sub,C,D)));
  r=proof_diagonal_congruence(neg,opened(sub,C,D));
  r=rational_chain(r,rational_exact("rat-neg-add",C,un(neg,D)));
  Theorem double_neg=rational_chain(rational_exact("rat-neg-involution",D,D),rational_operation_normalized(state,mul,b,d));
  r=rational_chain(r,proof_congruence(add,proof_refl(un(neg,C)),double_neg));
  r=rational_chain(r,rational_exact("rat-add-comm",un(neg,C),D));
  t=rational_chain(t,proof_congruence(add,opened(sub,A,B),r));
  t=rational_chain(t,proof_symm(rational_exact("rat-add-assoc",term(boolean.Pair,term(add,A,un(neg,B)),D),un(neg,C))));
  t=rational_chain(t,proof_congruence(add,rational_add_exchange(A,un(neg,B),D),proof_refl(un(neg,C))));
  t=rational_chain(t,rational_exact("rat-add-assoc",term(boolean.Pair,term(add,A,D),un(neg,B)),un(neg,C)));
  t=rational_chain(t,proof_congruence(add,proof_refl(term(add,A,D)),proof_symm(rational_exact("rat-neg-add",B,C))));
  t=rational_chain(t,proof_symm(opened(sub,term(add,A,D),term(add,B,C))));
  return eq_introduce(proof_symm(t));
}
