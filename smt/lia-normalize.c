#include "lia-normalize.h"
#include "prover/logic/fol.h"
#include <string.h>
#include <stdlib.h>
struct LiaComparison { Symbol from,to;Theorem proof; };
struct LiaEquality { Symbol a,b;Theorem proof; };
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
  const char *cache=getenv("MICROMATH_LIA_NORMALIZATION_CACHE");
  if (!cache || strcmp(cache,"0")) {
    n->equalities=calloc(LIA_EQUALITY_CACHE_CAPACITY,sizeof(*n->equalities));
    theory_require(n->equalities!=NULL,"integer equality cache");
  }
  LinearArithmetic a={.data=n,.add=require_integer_add(s),.mul=require_integer_mul(s),.sub=require_integer_sub(s),
    .neg=require_integer_neg(s),.to=require_to_int(s),.numeral_neg=require_integer_neg(s),
    .exchange_key="integer linear add exchange.v1",.shuffle_key="integer linear add shuffle.application.v1",.collect_key="integer linear collect.v1",.equation=equation,.open=open_term,.normalized=normalized,
    .negative_factor=negative_factor,.negate_number=negate_number,.value=value,.number_normalized=number_normalized,.add_numbers=add,.mul_numbers=mul};
  n->linear=linear_normalizer_begin(&a);return n;
}
void lia_normalizer_end(LiaNormalizer *n) {
  for (size_t i=0;i<n->equality_count;++i) theory_release(n->equalities[i].proof);
  free(n->equalities);
  for (size_t i=0;i<n->comparison_capacity;++i) if (n->comparisons[i].proof) theory_release(n->comparisons[i].proof);
  free(n->comparisons);linear_normalizer_end(n->linear);numeral_prover_end(n->numbers);free(n);
}
static Theorem equal_uncached(LiaNormalizer *n,Symbol a,Symbol b,bool *normalized) {
  Symbol boundaries[]={require_integer_add(n->s),require_integer_mul(n->s),require_integer_neg(n->s),require_to_int(n->s)};
  FolMatchOptions options={.work_limit=64,.boundaries=boundaries,.boundary_count=4};
  Theorem same=fol_match_with(a,b,&options);if (same) return same;
  *normalized=true;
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
static Theorem equality_copy(Theorem source) {
  ScratchMark mark=theory_scratch_mark();ThmBody h=*get_thm(source);
  theory_require(h.x==X && h.y==Y,"cached integer equality form");
  Theorem x=proof_refl(X),y=proof_refl(Y),out=proof_refl(h.out),result=theory_scratch_reserve(1);
  theory_require(rule_substitute1(source,x,y,out,result),"copy cached integer equality");
  return theory_scratch_return(mark,result);
}
Theorem lia_equal(LiaNormalizer *n,Symbol a,Symbol b) {
  if (a==b) return proof_refl(a);
  for (size_t i=0;i<n->equality_count;++i) if (n->equalities[i].a==a && n->equalities[i].b==b) {
    LiaEquality hit=n->equalities[i];
    memmove(n->equalities+1,n->equalities,i*sizeof(*n->equalities));n->equalities[0]=hit;
    ++n->equality_hits;return equality_copy(hit.proof);
  }
  ScratchMark mark=theory_scratch_mark();bool normalized=false;
  Theorem result=equal_uncached(n,a,b,&normalized);
  if (n->equalities && normalized) {
    ThmBody h=*get_thm(result);
    theory_require(h.out==a && h.f==b && h.x==X && h.y==Y,"integer equality cache endpoints");
    /* Keep a separate checked copy: neither eviction nor caller scratch
     * reset may invalidate the other's handle. The theorem itself roots
     * both key expressions and their definitions across collection. */
    Theorem owned=theory_retain(equality_copy(result));
    if (n->equality_count==LIA_EQUALITY_CACHE_CAPACITY) {
      theory_release(n->equalities[--n->equality_count].proof);++n->equality_evictions;
    }
    memmove(n->equalities+1,n->equalities,n->equality_count*sizeof(*n->equalities));
    n->equalities[0]=(LiaEquality){a,b,owned};++n->equality_count;++n->equality_builds;
  }
  return theory_scratch_return(mark,result);
}
static size_t comparison_bucket(Symbol from,Symbol to,size_t mask) {
  uint64_t h=from*UINT64_C(0x9e3779b97f4a7c15);h=(h^to)*UINT64_C(0xbf58476d1ce4e5b9);
  return (size_t)(h^(h>>32))&mask;
}
/* Exact expression keys distinguish strict conversion from translation.
 * Each retained equality roots its own keys; no named proof metadata. */
static size_t comparison_find(LiaNormalizer *n,Symbol from,Symbol to) {
  if (!n->comparison_capacity || n->comparison_count>=n->comparison_capacity/2) {
    size_t capacity=n->comparison_capacity?n->comparison_capacity*2:128;
    theory_require(capacity>n->comparison_capacity && capacity<=SIZE_MAX/sizeof(*n->comparisons),"comparison cache capacity");
    LiaComparison *table=calloc(capacity,sizeof(*table));theory_require(table!=NULL,"comparison cache allocation");
    for (size_t i=0;i<n->comparison_capacity;++i) if (n->comparisons[i].proof) {
      LiaComparison e=n->comparisons[i];size_t k=comparison_bucket(e.from,e.to,capacity-1);
      while (table[k].proof) k=(k+1)&(capacity-1);
      table[k]=e;
    }
    free(n->comparisons);n->comparisons=table;n->comparison_capacity=capacity;
  }
  size_t k=comparison_bucket(from,to,n->comparison_capacity-1);
  while (n->comparisons[k].proof) {
    LiaComparison e=n->comparisons[k];if (e.from==from && e.to==to) break;
    k=(k+1)&(n->comparison_capacity-1);
  }
  return k;
}
Theorem lia_discrete_equal(LiaNormalizer *n,Symbol a,Symbol b) {
  Symbol to=term(require_integer_less(n->s),a,b);
  Symbol from=term(require_integer_le(n->s),term(require_integer_add(n->s),a,boolean.True),b);
  size_t k=comparison_find(n,from,to);if (n->comparisons[k].proof) return n->comparisons[k].proof;
  ScratchMark mark=theory_scratch_mark();
  Theorem t=theory_retain(proof_symm(integer_less_discrete_equal(n->s,a,b)));
  ThmBody h=*get_thm(t);
  theory_require(h.out==from && h.f==to && h.x==X && h.y==Y,"strict conversion equality endpoints");
  n->comparisons[k]=(LiaComparison){from,to,t};++n->comparison_count;
  theory_scratch_reset(mark);return t;
}
Theorem lia_compare_equal(LiaNormalizer *n,Symbol a,Symbol b,Symbol c,Symbol d) {
  Symbol le=require_integer_le(n->s),add=require_integer_add(n->s),neg=require_integer_neg(n->s);
  if (a==c && b==d) return proof_refl(term(le,a,b));
  Symbol from=term(le,a,b),to=term(le,c,d);size_t k=comparison_find(n,from,to);
  if (n->comparisons[k].proof) return n->comparisons[k].proof;
  ScratchMark mark=theory_scratch_mark();Symbol nb=unary(neg,b),nd=unary(neg,d);
  Symbol diff=term(add,a,nb),wanted=term(add,c,nd);
  Theorem t=proof_symm(integer_le_translate(n->s,a,b,nb));
  t=chain(t,proof_congruence(le,lia_equal(n,diff,wanted),integer_equation(n->s,"int-add-neg",b,b)));
  Theorem back=proof_symm(integer_le_translate(n->s,c,d,nd));
  back=chain(back,proof_congruence(le,proof_refl(wanted),integer_equation(n->s,"int-add-neg",d,d)));
  t=theory_retain(chain(t,proof_symm(back)));
  n->comparisons[k]=(LiaComparison){from,to,t};++n->comparison_count;theory_scratch_reset(mark);return t;
}
