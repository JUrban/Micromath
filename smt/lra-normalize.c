#include "lra-normalize.h"
#include "linear-normalize.h"
#include "prover/rationals/theorems.h"
#include "prover/arithmetic/numerals.h"
#include "prover/logic/fol.h"
#include <stdlib.h>
#include <string.h>
struct LraNormalizer { DefinitionState *s;RationalCalculator *calculator;LinearNormalizer *linear;Theorem negative_one; };
static RationalNumber rat(LinearNumber n) { return (RationalNumber){n.numerator,n.denominator}; }
static LinearNumber lin(RationalNumber n) { return (LinearNumber){n.numerator,n.denominator}; }
static Theorem equation(void *p,const char *name,Symbol a,Symbol b) {
  char key[100];snprintf(key,sizeof(key),"rat-%s",name);
  return rational_equation(((LraNormalizer *)p)->s,!strcmp(name,"normalize-idempotent")?"to-rat-idempotent":key,a,b);
}
static Theorem open_term(void *p,Symbol op,Symbol a,Symbol b) { return rational_open(((LraNormalizer *)p)->s,op,a,b); }
static Theorem normalized(void *p,Symbol op,Symbol a,Symbol b) { return rational_operation_normalized(((LraNormalizer *)p)->s,op,a,b); }
static Symbol value(void *p,LinearNumber n) { return rational_number_value(((LraNormalizer *)p)->calculator,rat(n)); }
static Theorem number_normalized(void *p,LinearNumber n) { return rational_number_normalized(((LraNormalizer *)p)->calculator,rat(n)); }
static Theorem add(void *p,LinearNumber a,LinearNumber b,LinearNumber *out) {
  RationalNumber r;Theorem t=rational_calculate_add(((LraNormalizer *)p)->calculator,rat(a),rat(b),&r);*out=lin(r);return t;
}
static Theorem mul(void *p,LinearNumber a,LinearNumber b,LinearNumber *out) {
  RationalNumber r;Theorem t=rational_calculate_mul(((LraNormalizer *)p)->calculator,rat(a),rat(b),&r);*out=lin(r);return t;
}
static Theorem inverse(void *p,LinearNumber a,LinearNumber *out) {
  RationalNumber r;Theorem t=rational_calculate_inverse(((LraNormalizer *)p)->calculator,rat(a),&r);*out=lin(r);return t;
}
static Theorem chain(Theorem a,Theorem b) {
  if (get_thm(a)->f!=get_thm(b)->out) a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}
static Theorem negative_product(void *p,Symbol v) {
  LraNormalizer *n=p;Symbol neg=require_rational_neg(n->s),mul=require_rational_mul(n->s);
  if (!n->negative_one) {
    NumeralProver *numbers=numeral_prover_begin(n->s);
    Theorem t=proof_symm(proof_diagonal_congruence(neg,numeral_prove_to_int(numbers,boolean.True)));
    t=chain(t,equation(n,"neg-integer",boolean.True,boolean.True));n->negative_one=theory_retain(t);numeral_prover_end(numbers);
  }
  Theorem one=chain(equation(n,"mul-comm",boolean.True,v),equation(n,"mul-one",v,v));
  one=chain(one,linear_identity(n->linear,v));
  Theorem t=proof_diagonal_congruence(neg,proof_symm(one));
  t=chain(t,rational_negative_product(n->s,boolean.True,v));
  return chain(t,proof_congruence(mul,n->negative_one,proof_refl(v)));
}
LraNormalizer *lra_normalizer_begin(DefinitionState *s) {
  LraNormalizer *n=calloc(1,sizeof(*n));theory_require(n!=NULL,"rational normalizer");n->s=s;n->calculator=rational_calculator_begin(s);
  LinearArithmetic a={.data=n,.add=require_rational_add(s),.mul=require_rational_mul(s),.sub=require_rational_sub(s),.div=require_rational_div(s),
    .neg=require_rational_neg(s),.inv=require_rational_inv(s),.to=require_to_rat(s),.minus=unary(require_integer_neg(s),boolean.True),
    .exchange_key="rational add exchange.v1",.shuffle_key="rational add shuffle.v1",.equation=equation,.open=open_term,.normalized=normalized,
    .negative_product=negative_product,.value=value,.number_normalized=number_normalized,.add_numbers=add,.mul_numbers=mul,.inverse_number=inverse};
  n->linear=linear_normalizer_begin(&a);return n;
}
void lra_normalizer_end(LraNormalizer *n) { if (n->negative_one) theory_release(n->negative_one);linear_normalizer_end(n->linear);rational_calculator_end(n->calculator);free(n); }
RationalCalculator *lra_normalizer_calculator(LraNormalizer *n) { return n->calculator; }
Theorem lra_rational_identity(LraNormalizer *n,Symbol v) { return linear_identity(n->linear,v); }
Theorem lra_linear_constant(LraNormalizer *n,Symbol v,RationalNumber *out) { LinearNumber r;Theorem t=linear_constant(n->linear,v,&r);*out=rat(r);return t; }
