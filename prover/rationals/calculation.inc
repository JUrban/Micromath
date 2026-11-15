/* Concrete coefficients use fraction algebra plus the signed numeral engine.
 * No representative is unfolded, and arithmetic planning grants no theorem. */
typedef struct { Symbol n;Theorem integer,identity,inverse; } RationalNumberFacts;
typedef struct { uint32_t key;Theorem theorem;RationalNumber result; } RationalCalculationCache;
struct RationalCalculator {
  DefinitionState *definitions;NumeralProver *numbers;
  RationalNumberFacts facts[256];size_t count;
  bool cache_small,small_initialized;Symbol small[16];TheoryRoots *small_roots;
  Theorem inverse_one;
  RationalCalculationCache small_cache[512];RationalCalculationStats stats;
};
static Theorem rational_number_apply(Theorem law,Theorem premise) {
  premise=proof_equation(premise);
  if (get_thm(premise)->f!=get_thm(law)->x)
    premise=proof_trans(premise,fol_equal(get_thm(premise)->f,get_thm(law)->x));
  return bool_apply_implication(law,premise);
}
static RationalNumberFacts *rational_number_facts(RationalCalculator *c,Symbol n) {
  for (size_t i=0;i<c->count;++i) if (c->facts[i].n==n) return c->facts+i;
  if (c->count==sizeof(c->facts)/sizeof(*c->facts)) return NULL;
  RationalNumberFacts *f=c->facts+c->count++;*f=(RationalNumberFacts){.n=n};return f;
}
static Theorem rational_number_integer(RationalCalculator *c,Symbol n) {
  RationalNumberFacts *f=rational_number_facts(c,n);
  if (f && f->integer) return f->integer;
  Theorem t=numeral_prove_integer(c->numbers,n);
  if (f) return f->integer=theory_retain(t);
  return t;
}
static Theorem rational_number_identity(RationalCalculator *c,Symbol n) {
  RationalNumberFacts *f=rational_number_facts(c,n);
  if (f && f->identity) return f->identity;
  Theorem t=rational_integer_totalization(logic_from_truth(boolean.True,rational_number_integer(c,n)));
  if (f) return f->identity=theory_retain(t);
  return t;
}
/* Prepare the exact integer application once. Concrete arithmetic needs only
 * numeral normalization, not a fresh proof of toInt identity from membership.
 * Keep the raw RHS application so template substitution cannot expand it. */
static Theorem rational_number_compatibility_derive(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol integer_op,to=require_to_int(state);const char *law;
  if (op==require_rational_mul(state)) { integer_op=require_integer_mul(state);law="rat-mul-integer"; }
  else if (op==require_rational_add(state)) { integer_op=require_integer_add(state);law="rat-add-integer"; }
  else {
    theory_require(op==require_rational_min(state),"numeric binary compatibility operation");
    integer_op=require_integer_min(state);law="rat-min-integer";
  }
  Theorem t=rational_exact(law,a,b);
  Symbol lhs=term(op,un(to,a),un(to,b)),rhs=term(integer_op,a,b);
  t=proof_trans(fol_equal(lhs,get_thm(t)->out),t);
  t=proof_trans(t,fol_equal(get_thm(t)->f,rhs));
  return proof_as_application(t,integer_op,a,b);
}
static Theorem rational_number_compatibility(Symbol op,Symbol a,Symbol b) {
  ProofRecipe r={.name="rational numeral binary compatibility.v1",.arity=2,
    .derive_for=rational_number_compatibility_derive,.parameter=op};
  return proof_equation(proof_recipe_apply(&r,a,b,Y));
}
/* Unary negation has the same normalized-input contract. */
static Theorem rational_number_negation_derive(Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol op=require_rational_neg(state),integer_op=require_integer_neg(state);
  Theorem t=rational_exact("rat-neg-integer",a,a);
  Symbol lhs=un(op,un(require_to_int(state),a)),rhs=un(integer_op,a);
  t=proof_trans(fol_equal(lhs,get_thm(t)->out),t);
  t=proof_trans(t,fol_equal(get_thm(t)->f,rhs));
  return proof_as_application(t,integer_op,a,a);
}
static Theorem rational_number_negation(Symbol a) {
  static const ProofRecipe recipe={.name="rational numeral negation compatibility.v1",.arity=1,
    .derive=rational_number_negation_derive};
  return proof_equation(proof_recipe_apply(&recipe,a,Y,Y));
}
static Theorem rational_number_product(RationalCalculator *c,Symbol a,Symbol b) {
  Theorem tx=numeral_prove_to_int(c->numbers,a),ty=a==b?tx:numeral_prove_to_int(c->numbers,b);
  Theorem inputs=proof_congruence(require_rational_mul(state),tx,ty);
  Theorem t=proof_trans(proof_symm(inputs),rational_number_compatibility(require_rational_mul(state),a,b));
  return proof_trans(t,numeral_prove_signed_mul(c->numbers,a,b));
}
static Theorem rational_number_sum(RationalCalculator *c,Symbol a,Symbol b) {
  Theorem tx=numeral_prove_to_int(c->numbers,a),ty=a==b?tx:numeral_prove_to_int(c->numbers,b);
  Theorem inputs=proof_congruence(require_rational_add(state),tx,ty);
  Theorem t=proof_trans(proof_symm(inputs),rational_number_compatibility(require_rational_add(state),a,b));
  return proof_trans(t,numeral_prove_signed_add(c->numbers,a,b));
}
static Theorem rational_number_inverse_unit(RationalCalculator *c,Symbol n) {
  RationalNumberFacts *f=rational_number_facts(c,n);
  if (f && f->inverse) return f->inverse;
  theory_require(numeral_compare(c->numbers,n,boolean.False)>0,"positive coefficient denominator");
  Symbol zero=boolean.False,less=term(require_integer_less(state),zero,n),ni=un(require_to_int(state),n);
  Symbol parts=and(un(require_natural(state),ni),un(boolean.Not,eq_value(ni,zero)));
  Theorem positive=numeral_prove_less(c->numbers,zero,n);
  Theorem law=arithmetic_fact("int-positive-natural",n,n,term(boolean.Impl,less,parts));
  Theorem facts=rational_number_apply(proof_as_application(law,boolean.Impl,less,parts),positive);
  Theorem nz=logic_and_right(logic_from_truth(boolean.True,facts));
  Theorem normalized=rational_chain(numeral_prove_to_int(c->numbers,n),proof_symm(rational_number_identity(c,n)));
  normalized=proof_congruence(equality_axioms.Eq,normalized,proof_refl(zero));
  nz=rational_order_rewrite(nz,proof_diagonal_congruence(boolean.Not,normalized));
  Theorem t=positive_exact(logic_close(use(rational_rule("rat-mul-inv",n,n),nz)));
  if (f) return f->inverse=theory_retain(t);
  return t;
}
static Theorem rational_number_inverse_one(RationalCalculator *c) {
  if (c->inverse_one) return c->inverse_one;
  Symbol one=boolean.True,inv=require_rational_inv(state),v=un(inv,one);
  Theorem left=rational_chain(rational_exact("rat-mul-comm",one,v),rational_exact("rat-mul-one",v,v));
  left=rational_chain(left,rational_closed_identity("rat-inv-closed",inv,one,one));
  return c->inverse_one=theory_retain(rational_chain(proof_symm(left),rational_number_inverse_unit(c,one)));
}
RationalCalculator *rational_calculator_begin(DefinitionState *s) {
  state=s;RationalCalculator *c=calloc(1,sizeof(*c));theory_require(c!=NULL,"rational calculator");
  c->definitions=s;c->numbers=numeral_prover_begin(s);c->cache_small=true;return c;
}
void rational_calculator_end(RationalCalculator *c) {
  if (c->inverse_one) theory_release(c->inverse_one);
  for (size_t i=0;i<c->count;++i) {
    if (c->facts[i].integer) theory_release(c->facts[i].integer);
    if (c->facts[i].identity) theory_release(c->facts[i].identity);
    if (c->facts[i].inverse) theory_release(c->facts[i].inverse);
  }
  for (size_t i=0;i<512;++i) if (c->small_cache[i].theorem) theory_release(c->small_cache[i].theorem);
  if (c->small_roots) theory_roots_end(c->small_roots);
  numeral_prover_end(c->numbers);free(c);
}
Symbol rational_number_value(RationalCalculator *c,RationalNumber a) {
  state=c->definitions;
  theory_require(numeral_compare(c->numbers,a.denominator,boolean.False)>0,"positive coefficient denominator");
  if (a.numerator==boolean.False || a.denominator==boolean.True) return a.numerator;
  return term(require_rational_div(state),a.numerator,a.denominator);
}
/* value = numerator * inverse(denominator), even for the abbreviated 0/1 cases. */
static Theorem rational_number_expand(RationalCalculator *c,RationalNumber a) {
  Symbol mul=require_rational_mul(state),inv=un(require_rational_inv(state),a.denominator);
  if (a.numerator==boolean.False) {
    Theorem t=rational_chain(rational_exact("rat-mul-comm",boolean.False,inv),rational_exact("rat-mul-zero",inv,inv));
    return proof_symm(t);
  }
  if (a.denominator==boolean.True) {
    Theorem t=proof_congruence(mul,proof_refl(a.numerator),rational_number_inverse_one(c));
    t=rational_chain(t,rational_exact("rat-mul-one",a.numerator,a.numerator));
    return proof_symm(rational_chain(t,rational_number_identity(c,a.numerator)));
  }
  return opened(require_rational_div(state),a.numerator,a.denominator);
}
static Theorem rational_inverse_product_derive(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol mul=require_rational_mul(state),inv=require_rational_inv(state);
  Symbol lhs=term(mul,un(inv,a),un(inv,b)),rhs=un(inv,term(mul,a,b));
  Theorem t=proof_symm(rational_exact("rat-inv-mul",a,b));
  t=proof_trans(fol_equal(lhs,get_thm(t)->out),t);
  t=proof_trans(t,fol_equal(get_thm(t)->f,rhs));
  return proof_as_application(t,inv,term(mul,a,b),term(mul,a,b));
}
static Theorem rational_number_inverse_product(RationalCalculator *c,Symbol a,Symbol b) {
  Symbol inv=require_rational_inv(state);proof_recipes_add_constructor(require_rational_mul(state));
  static const ProofRecipe recipe={.name="rational numeric inverse product.v1",.arity=2,.derive=rational_inverse_product_derive};
  Theorem t=proof_equation(proof_recipe_apply(&recipe,a,b,Y));
  return proof_trans(t,proof_diagonal_congruence(inv,rational_number_product(c,a,b)));
}
#include "reduction.inc"
static Theorem rational_number_finish(RationalCalculator *c,RationalNumber *a) {
  Symbol value=rational_number_value(c,*a);
  if (a->numerator==boolean.False) { a->denominator=boolean.True;return proof_refl(value); }
  if (a->denominator==boolean.True) return proof_refl(value);
  if (a->numerator==a->denominator) {
    Theorem t=rational_chain(rational_number_expand(c,*a),rational_number_inverse_unit(c,a->denominator));
    *a=(RationalNumber){boolean.True,boolean.True};return t;
  }
  RationalNumber reduced;Theorem t=rational_reduce_expanded(c,*a,&reduced);
  if (reduced.numerator==a->numerator && reduced.denominator==a->denominator) return proof_refl(value);
  t=rational_chain(rational_number_expand(c,*a),t);*a=reduced;
  return rational_chain(t,proof_symm(rational_number_expand(c,*a)));
}
static Theorem rational_calculate_negate_uncached(RationalCalculator *c,RationalNumber a,RationalNumber *out) {
  state=c->definitions;ScratchMark mark=theory_scratch_mark();
  Symbol neg=require_rational_neg(state),mul=require_rational_mul(state);
  Theorem normalized=proof_diagonal_congruence(neg,numeral_prove_to_int(c->numbers,a.numerator));
  Theorem integer=proof_trans(proof_symm(normalized),rational_number_negation(a.numerator));
  Theorem numerator=proof_trans(integer,numeral_prove_negate(c->numbers,a.numerator));
  *out=(RationalNumber){get_thm(numerator)->f,a.denominator};
  if (a.denominator==boolean.True || a.numerator==boolean.False) {
    if (out->numerator==boolean.False) out->denominator=boolean.True;
    return theory_scratch_return(mark,numerator);
  }
  Symbol inverse=un(require_rational_inv(state),a.denominator);
  Theorem t=proof_diagonal_congruence(neg,rational_number_expand(c,a));
  t=rational_chain(t,rational_negative_product(state,a.numerator,inverse));
  t=rational_chain(t,proof_congruence(mul,numerator,proof_refl(inverse)));
  t=rational_chain(t,proof_symm(rational_number_expand(c,*out)));
  return theory_scratch_return(mark,rational_chain(t,rational_number_finish(c,out)));
}
static Theorem rational_calculate_mul_uncached(RationalCalculator *c,RationalNumber a,RationalNumber b,RationalNumber *out) {
  state=c->definitions;ScratchMark mark=theory_scratch_mark();
  Symbol mul=require_rational_mul(state);
  if (a.denominator==boolean.True && b.denominator==boolean.True) {
    Theorem t=rational_number_product(c,a.numerator,b.numerator);*out=(RationalNumber){get_thm(t)->f,boolean.True};
    return theory_scratch_return(mark,t);
  }
  Symbol inv=require_rational_inv(state),ai=un(inv,a.denominator),bi=un(inv,b.denominator);
  Theorem t=proof_congruence(mul,rational_number_expand(c,a),rational_number_expand(c,b));
  RationalNumber ac,bc;
  Theorem ar=rational_reduce_expanded(c,(RationalNumber){a.numerator,b.denominator},&ac);
  Theorem br=rational_reduce_expanded(c,(RationalNumber){b.numerator,a.denominator},&bc);
  if (ac.numerator!=a.numerator || ac.denominator!=b.denominator || bc.numerator!=b.numerator || bc.denominator!=a.denominator) {
    t=rational_chain(t,rational_cross_pairs(a.numerator,ai,b.numerator,bi));
    t=rational_chain(t,proof_congruence(mul,ar,br));
    a=ac;b=bc;ai=un(inv,a.denominator);bi=un(inv,b.denominator);
  }
  t=rational_chain(t,rational_product_shuffle(a.numerator,ai,b.numerator,bi));
  Theorem n=rational_number_product(c,a.numerator,b.numerator),d=rational_number_inverse_product(c,a.denominator,b.denominator);
  t=rational_chain(t,proof_congruence(mul,n,d));
  *out=(RationalNumber){get_thm(n)->f,app(get_thm(d)->f,inv).x};
  t=rational_chain(t,proof_symm(rational_number_expand(c,*out)));
  t=rational_chain(t,rational_number_finish(c,out));
  return theory_scratch_return(mark,t);
}
static Theorem rational_calculate_add_fallback(RationalCalculator *c,RationalNumber a,RationalNumber b,RationalNumber *out) {
  state=c->definitions;ScratchMark mark=theory_scratch_mark();
  Symbol add=require_rational_add(state),mul=require_rational_mul(state);
  if (a.denominator==boolean.True && b.denominator==boolean.True) {
    Theorem t=rational_number_sum(c,a.numerator,b.numerator);*out=(RationalNumber){get_thm(t)->f,boolean.True};
    return theory_scratch_return(mark,t);
  }
  Symbol inv=require_rational_inv(state),ai=un(inv,a.denominator),bi=un(inv,b.denominator);
  Symbol an=term(mul,a.numerator,b.denominator),bn=term(mul,b.numerator,a.denominator),sum=term(add,an,bn),ip=term(mul,ai,bi);
  Theorem unfold=proof_congruence(add,rational_number_expand(c,a),rational_number_expand(c,b));
  Theorem reverse=rational_chain(rational_exact("rat-mul-comm",sum,ip),rational_exact("rat-distributive",term(boolean.Pair,ip,an),bn));
  Theorem terms[2];RationalNumber inputs[]={a,b};Symbol ns[]={an,bn};
  for (unsigned i=0;i<2;++i) {
    RationalNumber v=inputs[i];Symbol other=i?a.denominator:b.denominator,vi=un(inv,v.denominator),oi=un(inv,other);
    Theorem part=rational_exact("rat-mul-comm",ip,ns[i]);
    if (i) part=rational_chain(part,proof_congruence(mul,proof_refl(ns[i]),rational_exact("rat-mul-comm",ai,bi)));
    part=rational_chain(part,rational_product_shuffle(v.numerator,other,vi,oi));
    part=rational_chain(part,proof_congruence(mul,proof_refl(term(mul,v.numerator,vi)),rational_number_inverse_unit(c,other)));
    part=rational_chain(part,rational_exact("rat-mul-one",term(mul,v.numerator,vi),term(mul,v.numerator,vi)));
    terms[i]=rational_chain(part,rational_closed_identity("rat-mul-closed",mul,v.numerator,vi));
  }
  reverse=rational_chain(reverse,proof_congruence(add,terms[0],terms[1]));
  Theorem t=rational_chain(unfold,proof_symm(reverse));
  Theorem na=rational_number_product(c,a.numerator,b.denominator),nb=rational_number_product(c,b.numerator,a.denominator);
  Theorem numerator=proof_congruence(add,na,nb);
  numerator=rational_chain(numerator,rational_number_sum(c,get_thm(na)->f,get_thm(nb)->f));
  Theorem denominator=rational_number_inverse_product(c,a.denominator,b.denominator);
  t=rational_chain(t,proof_congruence(mul,numerator,denominator));
  *out=(RationalNumber){get_thm(numerator)->f,app(get_thm(denominator)->f,inv).x};
  t=rational_chain(t,proof_symm(rational_number_expand(c,*out)));
  t=rational_chain(t,rational_number_finish(c,out));
  return theory_scratch_return(mark,t);
}
/* Lift a fraction to an already chosen denominator. Only the exact products
 * below justify the planner's claimed divisibility and numerator scaling. */
static Theorem rational_common_denominator(RationalCalculator *c,RationalNumber a,Symbol factor,Symbol denominator,Symbol *numerator) {
  if (factor==boolean.True) {
    theory_require(a.denominator==denominator,"common denominator identity");
    *numerator=a.numerator;return rational_number_expand(c,a);
  }
  Theorem np=rational_number_product(c,a.numerator,factor),dp=rational_number_product(c,a.denominator,factor);
  theory_require(get_thm(dp)->f==denominator,"common denominator multiple");*numerator=get_thm(np)->f;
  Theorem scaled=rational_factored_ratio(c,a.numerator,a.denominator,factor,np,dp);
  return rational_chain(rational_number_expand(c,a),proof_symm(scaled));
}
static Theorem rational_add_common_build(Symbol a,Symbol b,Symbol inverse) {
  Symbol add=require_rational_add(state),sum=term(add,a,b);
  Theorem t=rational_exact("rat-mul-comm",sum,inverse);
  t=rational_chain(t,rational_exact("rat-distributive",term(boolean.Pair,inverse,a),b));
  t=rational_chain(t,proof_congruence(add,rational_exact("rat-mul-comm",inverse,a),rational_exact("rat-mul-comm",inverse,b)));
  return proof_symm(t);
}
static Theorem rational_calculate_add_uncached(RationalCalculator *c,RationalNumber a,RationalNumber b,RationalNumber *out) {
  state=c->definitions;
  if (a.denominator==boolean.True && b.denominator==boolean.True) return rational_calculate_add_fallback(c,a,b,out);
  Symbol denominator=a.denominator,af=boolean.True,bf=boolean.True;
  if (a.denominator!=b.denominator) {
    mpz_t ad,bd,g;mpz_inits(ad,bd,g,NULL);
    bool ok=rational_integer_value(a.denominator,ad,0) && rational_integer_value(b.denominator,bd,0);
    if (ok) {
      mpz_gcd(g,ad,bd);mpz_divexact(ad,ad,g);bf=rational_integer_symbol(c,ad);
      mpz_mul(ad,ad,bd);denominator=rational_integer_symbol(c,ad);
      mpz_divexact(bd,bd,g);af=rational_integer_symbol(c,bd);
    }
    mpz_clears(ad,bd,g,NULL);if (!ok) return rational_calculate_add_fallback(c,a,b,out);
  }
  ScratchMark mark=theory_scratch_mark();Symbol an,bn,mul=require_rational_mul(state),add=require_rational_add(state),inv=un(require_rational_inv(state),denominator);
  Theorem at=rational_common_denominator(c,a,af,denominator,&an),bt=rational_common_denominator(c,b,bf,denominator,&bn);
  Theorem t=proof_congruence(add,at,bt);
  const ProofRecipe recipe={.library=true,.name="rational common denominator addition.v1",.arity=3,.equation=true,.derive=rational_add_common_build};
  proof_recipe_library_template(&recipe);t=rational_chain(t,proof_recipe_apply(&recipe,an,bn,inv));
  Theorem sum=rational_number_sum(c,an,bn);*out=(RationalNumber){get_thm(sum)->f,denominator};
  t=rational_chain(t,proof_congruence(mul,sum,proof_refl(inv)));
  t=rational_chain(t,proof_symm(rational_number_expand(c,*out)));
  return theory_scratch_return(mark,rational_chain(t,rational_number_finish(c,out)));
}
Theorem rational_number_normalized(RationalCalculator *c,RationalNumber a) {
  state=c->definitions;Symbol v=rational_number_value(c,a);
  if (v==a.numerator) return rational_number_identity(c,v);
  return rational_closed_identity("rat-div-closed",require_rational_div(state),a.numerator,a.denominator);
}
Theorem rational_number_times_denominator(RationalCalculator *c,RationalNumber a) {
  state=c->definitions;ScratchMark mark=theory_scratch_mark();
  Symbol mul=require_rational_mul(state),inverse=un(require_rational_inv(state),a.denominator);
  Theorem t=proof_congruence(mul,rational_number_expand(c,a),proof_refl(a.denominator));
  t=rational_chain(t,rational_exact("rat-mul-assoc",term(boolean.Pair,a.numerator,inverse),a.denominator));
  Theorem unit=rational_chain(rational_exact("rat-mul-comm",inverse,a.denominator),rational_number_inverse_unit(c,a.denominator));
  t=rational_chain(t,proof_congruence(mul,proof_refl(a.numerator),unit));
  t=rational_chain(t,rational_exact("rat-mul-one",a.numerator,a.numerator));
  return theory_scratch_return(mark,rational_chain(t,rational_number_identity(c,a.numerator)));
}
static Theorem rational_calculate_inverse_uncached(RationalCalculator *c,RationalNumber a,RationalNumber *out) {
  state=c->definitions;ScratchMark mark=theory_scratch_mark();
  Symbol value=rational_number_value(c,a),inv=require_rational_inv(state),inverse=un(inv,value),one=boolean.True;
  if (a.numerator==boolean.False) {
    *out=(RationalNumber){boolean.False,one};
    return theory_scratch_return(mark,rational_exact("rat-inv-zero",X,Y));
  }
  Symbol magnitude=a.numerator;bool negative=false;Theorem definition=theory_node(magnitude).definition;
  if (definition && get_thm(definition)->f==require_integer_neg(state)) {
    magnitude=get_thm(definition)->x;negative=true;
  }
  *out=(RationalNumber){negative?un(require_integer_neg(state),a.denominator):a.denominator,magnitude};
  Symbol candidate=rational_number_value(c,*out);
  RationalNumber product;Theorem unit=rational_calculate_mul(c,a,*out,&product);
  theory_require(product.numerator==one && product.denominator==one,"reciprocal product is one");
  Theorem true_unit=proof_equation(eq_introduce(unit));
  Theorem nonzero=rational_number_apply(rational_rule("rat-unit-nonzero",value,candidate),true_unit);
  Theorem inverse_unit=rational_number_apply(rational_rule("rat-mul-inv",value,value),nonzero);
  Theorem premises=logic_close(bool_implications_conjoin(logic_from_truth(one,inverse_unit),logic_from_truth(one,true_unit)));
  Theorem unique=positive_exact(rational_number_apply(rational_rule("rat-inverse-unique",term(boolean.Pair,value,inverse),candidate),premises));
  Theorem t=rational_chain(proof_symm(rational_closed_identity("rat-inv-closed",inv,value,value)),unique);
  t=rational_chain(t,rational_number_normalized(c,*out));
  return theory_scratch_return(mark,rational_chain(t,rational_number_finish(c,out)));
}
static Theorem rational_calculate_div_uncached(RationalCalculator *c,RationalNumber a,RationalNumber b,RationalNumber *out) {
  state=c->definitions;ScratchMark mark=theory_scratch_mark();
  Symbol mul=require_rational_mul(state),av=rational_number_value(c,a),bv=rational_number_value(c,b);
  RationalNumber inverse;Theorem inv=rational_calculate_inverse(c,b,&inverse);
  Theorem t=opened(require_rational_div(state),av,bv);
  t=rational_chain(t,proof_congruence(mul,proof_refl(av),inv));
  t=rational_chain(t,rational_calculate_mul(c,a,inverse,out));
  return theory_scratch_return(mark,t);
}

void rational_calculator_cache_small(RationalCalculator *c,bool enabled) { c->cache_small=enabled; }
RationalCalculationStats rational_calculator_stats(const RationalCalculator *c) { return c->stats; }
static bool rational_small_integer(RationalCalculator *c,Symbol n,int *value) {
  for (unsigned i=0;i<16;++i) if (c->small[i]==n) { *value=(int)i;return true; }
  Theorem d=theory_node(n).definition;
  if (!d || get_thm(d)->f!=require_integer_neg(state)) return false;
  Symbol magnitude=get_thm(d)->x;
  for (unsigned i=1;i<16;++i) if (c->small[i]==magnitude) { *value=-(int)i;return true; }
  return false;
}
static bool rational_small_key(RationalCalculator *c,unsigned op,RationalNumber a,RationalNumber b,uint32_t *key,int values[4]) {
  if (!c->small_initialized) {
    for (unsigned i=0;i<16;++i) c->small[i]=definition_numeral_u64(c->definitions,i);
    c->small_roots=theory_roots(c->small,16);c->small_initialized=true;
  }
  if (!rational_small_integer(c,a.numerator,values) || !rational_small_integer(c,a.denominator,values+1) ||
      !rational_small_integer(c,b.numerator,values+2) || !rational_small_integer(c,b.denominator,values+3) || values[1]<=0 || values[3]<=0) return false;
  *key=((((op*32+(unsigned)(values[0]+15))*16+(unsigned)values[1])*32+(unsigned)(values[2]+15))*16+(unsigned)values[3]);
  return true;
}
static Theorem rational_calculation_derive(RationalCalculator *c,unsigned op,RationalNumber a,RationalNumber b,RationalNumber *out) {
  switch (op) {
    case 0:return rational_calculate_add_uncached(c,a,b,out);
    case 1:return rational_calculate_mul_uncached(c,a,b,out);
    case 2:return rational_calculate_inverse_uncached(c,a,out);
    case 4:return rational_calculate_negate_uncached(c,a,out);
    default:return rational_calculate_div_uncached(c,a,b,out);
  }
}
static Theorem rational_calculation(RationalCalculator *c,unsigned op,RationalNumber a,RationalNumber b,RationalNumber *out) {
  state=c->definitions;++c->stats.requests;
  uint32_t key;int values[4];
  if (!c->cache_small || !rational_small_key(c,op,a,b,&key,values)) return rational_calculation_derive(c,op,a,b,out);
  size_t slot=(key*UINT32_C(2654435761))&511;
  while (c->small_cache[slot].theorem && c->small_cache[slot].key!=key) slot=(slot+1)&511;
  if (c->small_cache[slot].theorem) {
    ++c->stats.hits;*out=c->small_cache[slot].result;return c->small_cache[slot].theorem;
  }
  char name[120];snprintf(name,sizeof(name),"lemma.rational.small.%u.%d_%d.%d_%d.v2",op,values[0],values[1],values[2],values[3]);
  Theorem t=lemma_find(name,NULL);
  if (t) {
    Symbol f=op==0?require_rational_add(state):op==1?require_rational_mul(state):op==2?require_rational_inv(state):op==4?require_rational_neg(state):require_rational_div(state);
    Symbol av=rational_number_value(c,a),bv=(op==2 || op==4)?av:rational_number_value(c,b);
    ThmBody h=*get_thm(t);
    theory_require(h.out==term(f,av,bv) && h.x==X && h.y==Y,"cached rational calculation statement");
    Theorem d=theory_node(h.f).definition;
    *out=d && get_thm(d)->f==require_rational_div(state)?(RationalNumber){get_thm(d)->x,get_thm(d)->y}:(RationalNumber){h.f,boolean.True};
    ++c->stats.loaded;++c->stats.hits;
  } else {
    t=rational_calculation_derive(c,op,a,b,out);++c->stats.builds;
  }
  if (c->stats.entries<256) {
    /* Nested calculations may have occupied the old probe position. */
    slot=(key*UINT32_C(2654435761))&511;
    while (c->small_cache[slot].theorem) slot=(slot+1)&511;
    c->small_cache[slot]=(RationalCalculationCache){key,theory_retain(t),*out};++c->stats.entries;
    lemma_store_publish(name,t);
  } else ++c->stats.full;
  return t;
}
Theorem rational_calculate_add(RationalCalculator *c,RationalNumber a,RationalNumber b,RationalNumber *out) { return rational_calculation(c,0,a,b,out); }
Theorem rational_calculate_mul(RationalCalculator *c,RationalNumber a,RationalNumber b,RationalNumber *out) { return rational_calculation(c,1,a,b,out); }
Theorem rational_calculate_inverse(RationalCalculator *c,RationalNumber a,RationalNumber *out) { return rational_calculation(c,2,a,(RationalNumber){boolean.False,boolean.True},out); }
Theorem rational_calculate_div(RationalCalculator *c,RationalNumber a,RationalNumber b,RationalNumber *out) { return rational_calculation(c,3,a,b,out); }
Theorem rational_calculate_negate(RationalCalculator *c,RationalNumber a,RationalNumber *out) { return rational_calculation(c,4,a,(RationalNumber){boolean.False,boolean.True},out); }

Theorem rational_natural_positive_part(RationalCalculator *c,Symbol n) {
  state=c->definitions;ScratchMark mark=theory_scratch_mark();
  Symbol nat=un(require_natural(state),n),tn=un(require_to_nat(state),n),part=require_rational_pos(state);
  Symbol statement=term(boolean.Impl,nat,eq_value(tn,n));
  Theorem law=arithmetic_fact("to-nat-identity",n,n,statement);
  Theorem fixed=positive_exact(rational_number_apply(proof_as_application(law,boolean.Impl,nat,eq_value(tn,n)),numeral_prove_natural(c->numbers,n)));
  Theorem t=proof_symm(proof_diagonal_congruence(part,numeral_prove_to_int(c->numbers,n)));
  t=rational_chain(t,rational_exact("rat-pos-integer",n,n));
  return theory_scratch_return(mark,rational_chain(t,fixed));
}
static Theorem rational_positive_nonzero_derive(Symbol n,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol zero=boolean.False,less=term(require_integer_less(state),zero,n),ni=un(require_to_int(state),n);
  Symbol parts=and(un(require_natural(state),ni),un(boolean.Not,eq_value(ni,zero)));
  Theorem law=arithmetic_fact("int-positive-natural",n,n,term(boolean.Impl,less,parts));
  return logic_and_right(proof_as_application(law,boolean.Impl,less,parts));
}
Theorem rational_natural_nonzero(RationalCalculator *c,Symbol n) {
  state=c->definitions;ScratchMark mark=theory_scratch_mark();
  theory_require(numeral_compare(c->numbers,n,boolean.False)>0,"nonzero natural coefficient");
  Symbol zero=boolean.False;
  static const ProofRecipe recipe={.name="rational numeral positive nonzero.v1",.arity=1,.derive=rational_positive_nonzero_derive};
  Theorem law=proof_recipe_apply(&recipe,n,Y,Y);
  Theorem t=rational_number_apply(law,numeral_prove_less(c->numbers,zero,n));
  Theorem equality=proof_congruence(equality_axioms.Eq,numeral_prove_to_int(c->numbers,n),proof_refl(zero));
  return theory_scratch_return(mark,rational_chain(t,proof_diagonal_congruence(boolean.Not,equality)));
}
Theorem rational_natural_not_le_zero(RationalCalculator *c,Symbol n) {
  state=c->definitions;ScratchMark mark=theory_scratch_mark();
  Symbol min=require_rational_min(state);
  Theorem inputs=proof_congruence(min,numeral_prove_to_int(c->numbers,n),numeral_prove_to_int(c->numbers,boolean.False));
  Theorem minimum=proof_trans(proof_symm(inputs),rational_number_compatibility(min,n,boolean.False));
  minimum=proof_trans(minimum,numeral_prove_min(c->numbers,n,boolean.False));
  Theorem t=opened(require_rational_le(state),n,boolean.False);
  t=rational_chain(t,proof_congruence(equality_axioms.Eq,minimum,rational_number_identity(c,n)));
  t=rational_chain(t,eq_symmetric_values(boolean.False,n));
  Theorem no=rational_natural_nonzero(c,n);
  return theory_scratch_return(mark,rational_chain(no,proof_symm(proof_diagonal_congruence(boolean.Not,t))));
}
