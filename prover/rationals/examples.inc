/* Concrete examples use the numeral library and the field laws, without
 * unfolding the chosen representative of 1/2. */
static Theorem rational_reduce_one(void) {
  Symbol two=definition_symbol(state,"set.Two"),zero=boolean.False;
  NumeralProver *numerals=numeral_prover_begin(state);
  Theorem natural=logic_from_truth(boolean.True,numeral_prove_natural(numerals,two));
  Theorem integer=rational_natural_integer(natural);
  Theorem positive=numeral_prove_less(numerals,zero,two);
  Symbol normalized=un(require_to_int(state),two),less=term(require_integer_less(state),zero,two);
  Symbol parts=and(un(require_natural(state),normalized),un(boolean.Not,eq_value(normalized,zero)));
  Theorem law=arithmetic_fact("int-positive-natural",two,two,term(boolean.Impl,less,parts));
  Theorem facts=bool_apply_implication(proof_as_application(law,boolean.Impl,less,parts),positive);
  Theorem nonzero=logic_and_right(logic_from_truth(boolean.True,facts));
  Theorem convert=rational_chain(positive_exact(logic_close(rational_integer_identity(integer))),proof_symm(rational_integer_totalization(integer)));
  convert=proof_congruence(equality_axioms.Eq,convert,proof_refl(zero));
  convert=proof_congruence(boolean.Not,convert,convert);
  nonzero=logic_rewrite(nonzero,convert);
  Theorem inverse=positive_exact(logic_close(use(rational_rule("rat-mul-inv",two,two),nonzero)));
  Theorem result=eq_introduce(rational_chain(opened(require_rational_div(state),two,two),inverse));
  numeral_prover_end(numerals);return result;
}
static Theorem rational_half_add(void) {
  Symbol two=definition_symbol(state,"set.Two"),one=boolean.True;
  Symbol add=require_rational_add(state),mul=require_rational_mul(state),div=require_rational_div(state),inv=un(require_rational_inv(state),two);
  NumeralProver *numerals=numeral_prover_begin(state);
  Theorem integer=logic_from_truth(boolean.True,rational_integer_constant(one));
  Theorem sum=rational_compatible_binary("rat-add-integer",add,one,one,integer,integer);
  sum=rational_chain(sum,numeral_prove_add(numerals,one,one));
  Theorem half=rational_chain(opened(div,one,two),rational_exact("rat-mul-comm",one,inv));
  Theorem result=proof_congruence(add,half,half);
  result=rational_chain(result,proof_symm(rational_exact("rat-distributive",term(boolean.Pair,inv,one),one)));
  result=rational_chain(result,proof_congruence(mul,proof_refl(inv),sum));
  result=rational_chain(result,rational_exact("rat-mul-comm",inv,two));
  result=rational_chain(result,proof_symm(opened(div,two,two)));
  result=eq_introduce(rational_chain(result,rational_exact("rat-reduce-one",X,Y)));
  numeral_prover_end(numerals);return result;
}
