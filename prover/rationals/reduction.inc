/* Untrusted factor planning. The resulting numeral products are proved below;
 * no GMP calculation grants a theorem. Compact towers need not be expanded:
 * above this planning budget the ordinary structural prover remains available. */
enum { RATIONAL_PLAN_BITS=65536 };
static bool rational_integer_value(Symbol s,mpz_t out,unsigned depth) {
  if (depth>64) return false;
  if (s==boolean.False || s==boolean.True || s==sets.Two) {
    mpz_set_ui(out,s==boolean.False?0:s==boolean.True?1:2);return true;
  }
  Theorem d=theory_node(s).definition;if (!d) return false;ThmBody h=*get_thm(d);
  Symbol square=require_integer_square(state),neg=require_integer_neg(state);
  Symbol radix=0;
  if (h.f!=square && h.f!=neg) {
    radix=definition_numeral_digicons_radix(state,h.f);
    if (!radix) return false;
  }
  mpz_t a,b;mpz_inits(a,b,NULL);bool ok=rational_integer_value(h.x,a,depth+1);
  if (ok && radix) {
    ok=rational_integer_value(radix,b,depth+1) &&
       mpz_sizeinbase(a,2)+mpz_sizeinbase(b,2)<RATIONAL_PLAN_BITS;
    if (ok) mpz_mul(a,a,b);
  }
  if (ok && radix) ok=rational_integer_value(h.y,b,depth+1);
  if (ok) {
    size_t bits=mpz_sizeinbase(a,2),other=mpz_sizeinbase(b,2);
    if (h.f==square) ok=bits<=RATIONAL_PLAN_BITS/2;
    else if (radix) ok=bits<RATIONAL_PLAN_BITS && other<RATIONAL_PLAN_BITS;
  }
  if (ok) {
    if (radix) mpz_add(out,a,b);
    else if (h.f==square) mpz_mul(out,a,a);
    else mpz_neg(out,a);
  }
  mpz_clears(a,b,NULL);return ok;
}
static Symbol rational_integer_symbol(RationalCalculator *c,const mpz_t value) {
  char *digits=mpz_get_str(NULL,10,value);theory_require(digits!=NULL,"coefficient digits");
  bool negative=digits[0]=='-';Symbol s=definition_numeral(c->definitions,digits+negative);free(digits);
  return negative?un(require_integer_neg(state),s):s;
}
/* Return n/g, d/g, g. Failure only disables an optimization. */
static bool rational_common_factor(RationalCalculator *c,Symbol n,Symbol d,Symbol *nn,Symbol *dd,Symbol *factor) {
  if (d==boolean.True || n==boolean.False) return false;
  mpz_t a,b,g;mpz_inits(a,b,g,NULL);
  bool ok=rational_integer_value(n,a,0) && rational_integer_value(d,b,0);
  if (ok) { mpz_gcd(g,a,b);ok=mpz_cmp_ui(g,1)>0; }
  if (ok) {
    mpz_divexact(a,a,g);mpz_divexact(b,b,g);
    *nn=rational_integer_symbol(c,a);*dd=rational_integer_symbol(c,b);*factor=rational_integer_symbol(c,g);
  }
  mpz_clears(a,b,g,NULL);return ok;
}
/* (n*g)*inv(d*g) = (n*inv(d))*(g*inv(g)), before using g != 0. */
static Theorem rational_cancel_factors_build(Symbol n,Symbol d,Symbol g) {
  Symbol mul=require_rational_mul(state),inv=require_rational_inv(state);
  Theorem t=proof_congruence(mul,proof_refl(term(mul,n,g)),rational_exact("rat-inv-mul",d,g));
  return rational_chain(t,rational_product_shuffle(n,g,un(inv,d),un(inv,g)));
}
static Theorem rational_cancel_factors(RationalCalculator *c,Symbol n,Symbol d,Symbol g) {
  const ProofRecipe recipe={.library=true,.name="rational cancel concrete factor.v1",.arity=3,.equation=true,.derive=rational_cancel_factors_build};
  proof_recipe_library_template(&recipe);
  Theorem t=proof_recipe_apply(&recipe,n,d,g);
  Symbol mul=require_rational_mul(state),v=term(mul,n,un(require_rational_inv(state),d));
  t=rational_chain(t,proof_congruence(mul,proof_refl(v),rational_number_inverse_unit(c,g)));
  t=rational_chain(t,rational_exact("rat-mul-one",v,v));
  return rational_chain(t,rational_closed_identity("rat-mul-closed",mul,n,un(require_rational_inv(state),d)));
}
/* N*inv(D) = n*inv(d), with the two exact factorization proofs supplied. */
static Theorem rational_factored_ratio(RationalCalculator *c,Symbol n,Symbol d,Symbol g,Theorem numerator,Theorem denominator) {
  Symbol mul=require_rational_mul(state),inv=require_rational_inv(state);
  Theorem t=proof_congruence(mul,proof_symm(numerator),proof_diagonal_congruence(inv,proof_symm(denominator)));
  return rational_chain(t,rational_cancel_factors(c,n,d,g));
}
static Theorem rational_reduce_expanded(RationalCalculator *c,RationalNumber a,RationalNumber *out) {
  Symbol n,d,g,inv=require_rational_inv(state);*out=a;
  if (!rational_common_factor(c,a.numerator,a.denominator,&n,&d,&g))
    return proof_refl(term(require_rational_mul(state),a.numerator,un(inv,a.denominator)));
  Theorem np=rational_number_product(c,n,g),dp=rational_number_product(c,d,g);
  theory_require(get_thm(np)->f==a.numerator && get_thm(dp)->f==a.denominator,"coefficient factorization");
  *out=(RationalNumber){n,d};return rational_factored_ratio(c,n,d,g,np,dp);
}
/* a/b * c/d = a/d * c/b in expanded multiplicative notation. */
static Theorem rational_cross_pairs_build(const Symbol *v) {
  Symbol a=v[0],b=v[1],c=v[2],d=v[3],mul=require_rational_mul(state);
  Theorem t=rational_product_shuffle(a,b,c,d);
  t=rational_chain(t,proof_congruence(mul,proof_refl(term(mul,a,c)),rational_exact("rat-mul-comm",b,d)));
  return rational_chain(t,proof_symm(rational_product_shuffle(a,d,c,b)));
}
static Theorem rational_cross_pairs(Symbol a,Symbol b,Symbol c,Symbol d) {
  const ProofRecipe recipe={.library=true,.name="rational cross cancellation pairs.v1",.arity=4,.equation=true,.derive_many=rational_cross_pairs_build};
  proof_recipe_library_template(&recipe);const Symbol args[]={a,b,c,d};return proof_recipe_apply_many(&recipe,args);
}
