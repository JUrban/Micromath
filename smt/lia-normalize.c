#include "lia-normalize.h"
#include "prover/logic/fol.h"
#include <string.h>
#include <stdlib.h>
static Theorem chain(Theorem a,Theorem b) {
  if (get_thm(a)->f!=get_thm(b)->out) a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}
static Theorem equation(void *data,const char *name,Symbol a,Symbol b) {
  LiaNormalizer *n=data;char key[100];snprintf(key,sizeof(key),"int-%s",name);
  const char *mapped=!strcmp(name,"normalize-idempotent")?"to-int-idempotent":!strcmp(name,"add-zero")?"int-add-zero-right":key;
  Theorem t=integer_equation(n->s,mapped,a,b);
  if (!strcmp(name,"mul-one") || !strcmp(name,"mul-one-left")) {
    Theorem one=proof_symm(arithmetic_successor_zero(n->s));Symbol mul=require_integer_mul(n->s);
    Theorem prefix=!strcmp(name,"mul-one")?proof_congruence(mul,proof_refl(a),one):proof_congruence(mul,one,proof_refl(a));
    t=chain(prefix,t);
  }
  return t;
}
static Theorem open_term(void *p,Symbol op,Symbol a,Symbol b) { return integer_open(((LiaNormalizer *)p)->s,op,a,b); }
static Theorem normalized(void *p,Symbol op,Symbol a,Symbol b) { return integer_normalized(((LiaNormalizer *)p)->s,term(op,a,b)); }
static Symbol value(void *p,LinearNumber a) { (void)p;theory_require(a.denominator==boolean.True,"integer coefficient");return a.numerator; }
static Theorem number_normalized(void *p,LinearNumber a) { return numeral_prove_to_int(((LiaNormalizer *)p)->numbers,value(p,a)); }
static Theorem add(void *p,LinearNumber a,LinearNumber b,LinearNumber *out) {
  Theorem t=numeral_prove_signed_add(((LiaNormalizer *)p)->numbers,value(p,a),value(p,b));*out=(LinearNumber){get_thm(t)->f,boolean.True};return t;
}
static Theorem mul(void *p,LinearNumber a,LinearNumber b,LinearNumber *out) {
  Theorem t=numeral_prove_signed_mul(((LiaNormalizer *)p)->numbers,value(p,a),value(p,b));*out=(LinearNumber){get_thm(t)->f,boolean.True};return t;
}
static Theorem negate_number(void *p,LinearNumber a,LinearNumber *out) {
  Theorem t=numeral_prove_negate(((LiaNormalizer *)p)->numbers,value(p,a));
  *out=(LinearNumber){get_thm(t)->f,boolean.True};return t;
}
static Theorem negative_factor(void *p,Symbol a,Symbol b) {
  return proof_symm(equation(p,"mul-neg-left",a,b));
}
LiaNormalizer *lia_normalizer_begin(DefinitionState *s) {
  LiaNormalizer *n=calloc(1,sizeof(*n));theory_require(n!=NULL,"integer normalizer");n->s=s;n->numbers=numeral_prover_begin(s);
  LinearArithmetic a={.data=n,.add=require_integer_add(s),.mul=require_integer_mul(s),.sub=require_integer_sub(s),
    .neg=require_integer_neg(s),.to=require_to_int(s),.numeral_neg=require_integer_neg(s),
    .exchange_key="integer linear add exchange.v1",.shuffle_key="integer linear add shuffle.v1",.collect_key="integer linear collect.v1",.equation=equation,.open=open_term,.normalized=normalized,
    .negative_factor=negative_factor,.negate_number=negate_number,.value=value,.number_normalized=number_normalized,.add_numbers=add,.mul_numbers=mul};
  n->linear=linear_normalizer_begin(&a);return n;
}
void lia_normalizer_end(LiaNormalizer *n) { linear_normalizer_end(n->linear);numeral_prover_end(n->numbers);free(n); }
Theorem lia_equal(LiaNormalizer *n,Symbol a,Symbol b) {
  if (a==b) return proof_refl(a);
  Symbol boundaries[]={require_integer_add(n->s),require_integer_mul(n->s),require_integer_neg(n->s),require_to_int(n->s)};
  FolMatchOptions options={.work_limit=64,.boundaries=boundaries,.boundary_count=4};
  Theorem same=fol_match_with(a,b,&options);if (same) return same;
  Symbol add=require_integer_add(n->s),neg=require_integer_neg(n->s);
  Symbol residual=term(add,a,unary(neg,b));LinearNumber zero;
  Theorem t=linear_constant(n->linear,residual,&zero);
  theory_require(zero.numerator==boolean.False,"integer linear identity residual is zero");
  t=proof_congruence(add,t,proof_refl(b));
  Theorem left=integer_add_cancel(n->s,a,b);
  t=chain(proof_symm(left),t);t=chain(t,equation(n,"add-zero-left",b,b));
  t=chain(proof_symm(linear_identity(n->linear,a)),t);
  return chain(t,linear_identity(n->linear,b));
}
