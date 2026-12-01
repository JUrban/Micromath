/* An unrestricted second operand leaves the first normalized endpoints.
 * The original range object itself need not be a pair. */
static Theorem meet_universal(const Ranges *r,Symbol box) {
  Symbol z=boolean.False,all=pair(z,z),meet=four_color_parts_require(r->s,PT_MEET);
  Symbol a=lo(r,box),b=hi(r,box),c=lo(r,all),d=hi(r,all);
  Theorem zero=four_color_structural_law(r->s,"nat-normal-zero",unary(r->norm,z),z);
  Theorem lo_zero=range_chain(fol_equal(c,unary(r->norm,z)),zero);
  Theorem hi_zero=range_chain(fol_equal(d,unary(r->norm,z)),zero);
  Theorem below=range_chain(opened(r->lt,a,z),proof_congruence(sets.In,proof_refl(a),zero));
  below=range_chain(below,set_empty(a));
  below=range_chain(proof_congruence(r->lt,proof_refl(a),lo_zero),below);
  Theorem lower=range_chain(ite_rewrite(below,lo_zero,proof_refl(a)),ite_false(z,a));

  Symbol finite_min=ite(term(r->lt,b,d),b,d),infinity=eq_value(b,z);
  Theorem inf=proof_congruence(equality_axioms.Eq,hi_zero,proof_refl(z));
  inf=range_chain(inf,proof_symm(proof_equation(eq_reflexive(z))));
  Theorem inner=proof_congruence(conditional.Ite,inf,proof_refl(pair(b,finite_min)));
  inner=range_chain(inner,ite_true(b,finite_min));
  Theorem upper=ite_rewrite(proof_refl(infinity),hi_zero,inner);
  upper=range_chain(upper,proof_congruence(conditional.Ite,eq_symmetric_values(b,z),proof_refl(pair(z,b))));
  upper=range_chain(upper,eq_select(z,b));
  Theorem both=proof_congruence(boolean.Pair,lower,upper);
  return proof_equation(eq_introduce(range_chain(opened(meet,box,all),both)));
}
