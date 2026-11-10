#include "lra-conflicts.h"
#include "assumptions.h"
#include "lra-boolean.h"
#include "definitions/numerals.h"
#include "prover/rationals/theorems.h"
#include "prover/logic/fol.h"
#include <stdlib.h>
typedef struct { Symbol value;bool strict;Theorem proof; } Bound;
typedef struct { DefinitionState *s;RationalCalculator *numbers;Symbol guard,le,less,add,mul,sub,pos; } Proof;
static Theorem chain(Theorem a,Theorem b) {
  if (get_thm(a)->f!=get_thm(b)->out) a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}
static Theorem rewrite(Theorem proof,Theorem equality) {
  if (get_thm(proof)->y!=get_thm(equality)->out) proof=logic_rewrite(proof,fol_equal(get_thm(proof)->y,get_thm(equality)->out));
  return logic_rewrite(proof,equality);
}
static Theorem apply(Theorem law,Theorem premise) {
  if (get_thm(premise)->y!=get_thm(law)->x) premise=logic_rewrite(premise,fol_equal(get_thm(premise)->y,get_thm(law)->x));
  return bool_implication_transitive(premise,law);
}
static int premise_literal(const void *premises,size_t index) {
  return ((const LraPremise *)premises)[index].literal;
}

static Bound weaken(Proof *p,Bound a) {
  if (a.strict) {
    Theorem law=rational_implication(p->s,"rat-less-le",a.value,boolean.False);a.proof=apply(law,a.proof);
    a.proof=logic_rewrite(a.proof,fol_equal(get_thm(a.proof)->y,term(p->le,a.value,boolean.False)));a.strict=false;
  }
  return a;
}
static Bound scale(Proof *p,Bound a,Symbol factor) {
  if (factor==boolean.True) return a;
  Symbol part=unary(p->pos,factor),compare=a.strict?p->less:p->le;
  Theorem fixed=rational_natural_positive_part(p->numbers,factor),premise=a.proof;
  if (a.strict) {
    Theorem nonzero=rational_natural_nonzero(p->numbers,factor);
    Theorem convert=proof_congruence(equality_axioms.Eq,proof_symm(fixed),proof_refl(boolean.False));
    nonzero=chain(nonzero,proof_diagonal_congruence(boolean.Not,convert));
    premise=bool_implications_conjoin(premise,logic_from_truth(p->guard,nonzero));
  }
  Theorem law=rational_implication(p->s,a.strict?"rat-less-scale":"rat-le-scale",term(boolean.Pair,a.value,boolean.False),factor);
  Theorem result=apply(law,premise);
  Theorem left=proof_congruence(p->mul,proof_refl(a.value),fixed);
  Theorem right=chain(rational_equation(p->s,"rat-mul-comm",boolean.False,part),rational_equation(p->s,"rat-mul-zero",part,part));
  result=rewrite(result,proof_congruence(compare,left,right));
  return (Bound){term(p->mul,a.value,factor),a.strict,result};
}
static Bound premise(Proof *p,const LraPremise *hint,mpz_srcptr coefficient,Theorem assumption) {
  Symbol compare=hint->strict?p->less:p->le,literal=lra_literal(hint->literal),target=term(compare,hint->left,hint->right);
  Theorem orientation;
  if (hint->literal>0) orientation=fol_equal(literal,target);
  else if (hint->strict) orientation=proof_symm(rational_open(p->s,p->less,hint->left,hint->right));
  else {
    Theorem inner=rational_open(p->s,p->less,hint->right,hint->left);
    orientation=proof_diagonal_congruence(boolean.Not,inner);
    orientation=chain(orientation,proof_equation_symm(proof_instantiate(boolean.involution,target,Y)));
  }
  Theorem proof=rewrite(assumption,orientation);
  proof=rewrite(proof,rational_equation(p->s,hint->strict?"rat-less-difference":"rat-le-difference",hint->left,hint->right));
  char *text=mpz_get_str(NULL,10,coefficient);theory_require(text!=NULL,"integer Farkas coefficient");
  Symbol weight=definition_numeral(p->s,text);free(text);
  return scale(p,(Bound){term(p->sub,hint->left,hint->right),hint->strict,proof},weight);
}
static Bound combine(Proof *p,Bound *parts,size_t lo,size_t hi) {
  if (hi-lo==1) return parts[lo];
  size_t mid=lo+(hi-lo)/2;Bound a=combine(p,parts,lo,mid),b=combine(p,parts,mid,hi);
  if (b.strict && !a.strict) { Bound tmp=a;a=b;b=tmp; }
  if (a.strict) b=weaken(p,b);
  Theorem law=rational_implication(p->s,a.strict?"rat-less-add":"rat-le-add",term(boolean.Pair,a.value,boolean.False),term(boolean.Pair,b.value,boolean.False));
  Theorem result=apply(law,bool_implications_conjoin(a.proof,b.proof));
  RationalNumber zero={boolean.False,boolean.True},output;
  Theorem sumzero=rational_calculate_add(p->numbers,zero,zero,&output);
  Symbol value=term(p->add,a.value,b.value);
  result=rewrite(result,proof_congruence(a.strict?p->less:p->le,proof_refl(value),sumzero));
  return (Bound){value,a.strict,result};
}
static Bound factored_sum(Proof *p,LraNormalizer *normal,const LraConflict *c,const Theorem *assumptions) {
  Bound *groups=calloc(c->factor_group_count,sizeof(*groups));theory_require(groups!=NULL,"factored Farkas groups");
  mpz_t cofactor;mpz_init(cofactor);
  for (size_t i=0;i<c->factor_group_count;++i) {
    const LraFactorGroup *g=c->factor_groups+i;
    Bound *parts=calloc(g->count,sizeof(*parts));theory_require(parts!=NULL,"factored Farkas pieces");
    for (size_t j=0;j<g->count;++j) {
      const LraPremise *h=c->premises+g->members[j];
      theory_require(mpz_divisible_p(h->weight,g->factor),"planned Farkas factor");mpz_divexact(cofactor,h->weight,g->factor);
      parts[j]=premise(p,h,cofactor,assumptions[g->members[j]]);
    }
    Bound sum=combine(p,parts,0,g->count);free(parts);
    if (g->count>1) {
      Theorem collected=lra_polynomial_expression(normal,sum.value);
      sum.proof=rewrite(sum.proof,proof_congruence(sum.strict?p->less:p->le,collected,proof_refl(boolean.False)));
      sum.value=get_thm(collected)->f;
      char *digits=mpz_get_str(NULL,10,g->factor);theory_require(digits!=NULL,"Farkas common factor");
      Symbol factor=definition_numeral(p->s,digits);free(digits);sum=scale(p,sum,factor);
      if (getenv("MICROMATH_LRA_FACTORS_TRACE")) gmp_fprintf(stderr,"Factor group line %zu: %zu premises, factor %Zd\n",c->line,g->count,g->factor);
    }
    groups[i]=sum;
  }
  mpz_clear(cofactor);Bound result=combine(p,groups,0,c->factor_group_count);free(groups);return result;
}
Theorem lra_prove_conflict(DefinitionState *s,LraNormalizer *normal,const LraConflict *c,Symbol *clause) {
  ScratchMark mark=theory_scratch_mark();
  Proof p={.s=s,.numbers=lra_normalizer_calculator(normal),.guard=smt_conflict_guard(c->premises,c->count,premise_literal)};
  p.le=require_rational_le(s);p.less=require_rational_less(s);p.add=require_rational_add(s);p.mul=require_rational_mul(s);p.sub=require_rational_sub(s);p.pos=require_rational_pos(s);
  theory_require(c->count<SIZE_MAX/sizeof(size_t),"conflict assumption count");
  size_t *prefix=calloc(c->count+1,sizeof(*prefix));theory_require(prefix!=NULL,"conflict assumption selection");
  for (size_t i=0;i<c->count;++i) prefix[i+1]=prefix[i]+(mpz_sgn(c->premises[i].weight)!=0);
  Theorem *assumptions=smt_conflict_assumptions(p.guard,c->count,prefix);free(prefix);
  Bound sum;
  if (c->factor_group_count) sum=factored_sum(&p,normal,c,assumptions);
  else {
    Bound *parts=calloc(c->count,sizeof(*parts));theory_require(parts!=NULL,"Farkas proof pieces");size_t count=0;
    for (size_t i=0;i<c->count;++i) if (mpz_sgn(c->premises[i].weight)) parts[count++]=premise(&p,c->premises+i,c->premises[i].weight,assumptions[i]);
    if (c->sum_order) {
      Bound *ordered=calloc(count,sizeof(*ordered));theory_require(ordered!=NULL,"denominator grouped proof pieces");
      for (size_t i=0;i<count;++i) ordered[i]=parts[c->sum_order[i]];
      free(parts);parts=ordered;
    }
    theory_require(count!=0,"nonzero Farkas multiplier");sum=combine(&p,parts,0,count);free(parts);
  }
  smt_conflict_assumptions_end(assumptions,c->count);
  RationalNumber constant;Theorem collected=lra_linear_constant_expression(normal,sum.value);
  Theorem positive=rational_expression_positive(p.numbers,get_thm(collected)->f);
  if (!positive) {
    Theorem evaluated=lra_linear_constant(normal,get_thm(collected)->f,&constant);
    collected=chain(collected,evaluated);
  }
  sum.proof=rewrite(sum.proof,proof_congruence(sum.strict?p.less:p.le,collected,proof_refl(boolean.False)));
  sum.value=get_thm(collected)->f;
  Theorem denied;
  if (positive) {
    sum=weaken(&p,sum);denied=positive;
  } else if (constant.numerator==boolean.False) {
    theory_require(sum.strict,"zero contradiction requires strictness");
    denied=rational_truth(s,"rat-less-irreflexive",boolean.False,boolean.False);
  } else {
    sum=weaken(&p,sum);sum=scale(&p,sum,constant.denominator);
    if (constant.denominator!=boolean.True) {
      Theorem unscaled=rational_number_times_denominator(p.numbers,constant);
      sum.proof=rewrite(sum.proof,proof_congruence(p.le,unscaled,proof_refl(boolean.False)));
    }
    denied=rational_natural_not_le_zero(p.numbers,constant.numerator);
  }
  Theorem contradiction=logic_refute(sum.proof,logic_from_truth(p.guard,denied));
  Theorem result=chain(contradiction,smt_conflict_complement(p.guard,c->premises,c->count,premise_literal));*clause=get_thm(result)->f;
  return theory_scratch_return(mark,result);
}
