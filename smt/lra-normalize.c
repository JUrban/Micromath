#include "lra-normalize.h"
#include "linear-normalize.h"
#include "prover/logic/bool.h"
#include "prover/rationals/theorems.h"
#include <stdlib.h>
#include <string.h>
struct LraNormalizer { DefinitionState *s;RationalCalculator *calculator;LinearNormalizer *linear; };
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
static Theorem negate_number(void *p,LinearNumber a,LinearNumber *out) {
  RationalNumber r;Theorem t=rational_calculate_negate(((LraNormalizer *)p)->calculator,rat(a),&r);
  *out=lin(r);return t;
}
static bool read_number(void *p,Symbol v,LinearNumber *out) {
  RationalNumber r;if (!rational_number_read(((LraNormalizer *)p)->calculator,v,&r)) return false;
  *out=lin(r);return true;
}
static bool constant_is_zero(void *p,Symbol expression) {
  return rational_expression_is_zero(((LraNormalizer *)p)->calculator,expression);
}
static Theorem negative_factor(void *p,Symbol a,Symbol b) {
  return rational_negative_product(((LraNormalizer *)p)->s,a,b);
}
LraNormalizer *lra_normalizer_begin(DefinitionState *s) {
  LraNormalizer *n=calloc(1,sizeof(*n));theory_require(n!=NULL,"rational normalizer");n->s=s;n->calculator=rational_calculator_begin(s);
  LinearArithmetic a={.data=n,.add=require_rational_add(s),.mul=require_rational_mul(s),.sub=require_rational_sub(s),.div=require_rational_div(s),
    .neg=require_rational_neg(s),.inv=require_rational_inv(s),.to=require_to_rat(s),.numeral_neg=require_integer_neg(s),
    .exchange_key="rational add exchange.v1",.shuffle_key="rational add shuffle.application.v1",.collect_key="rational linear collect.v1",.equation=equation,.open=open_term,.normalized=normalized,
    .read_number=read_number,.constant_is_zero=constant_is_zero,.negative_factor=negative_factor,.negate_number=negate_number,.value=value,.number_normalized=number_normalized,.add_numbers=add,.mul_numbers=mul,.inverse_number=inverse};
  n->linear=linear_normalizer_begin(&a);return n;
}
void lra_normalizer_end(LraNormalizer *n) { linear_normalizer_end(n->linear);rational_calculator_end(n->calculator);free(n); }
RationalCalculator *lra_normalizer_calculator(LraNormalizer *n) { return n->calculator; }
Theorem lra_rational_identity(LraNormalizer *n,Symbol v) { return linear_identity(n->linear,v); }
Theorem lra_linear_constant(LraNormalizer *n,Symbol v,RationalNumber *out) { LinearNumber r;Theorem t=linear_constant(n->linear,v,&r);*out=rat(r);return t; }

Theorem lra_linear_constant_expression(LraNormalizer *n,Symbol v) { return linear_constant_expression(n->linear,v); }

Theorem lra_polynomial_expression(LraNormalizer *n,Symbol v) { return linear_polynomial_expression(n->linear,v); }
