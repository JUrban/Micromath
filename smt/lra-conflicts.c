#include "lra-conflicts.h"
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
static Symbol conjunction(const LraConflict *c,size_t lo,size_t hi) {
  if (hi-lo==1) return lra_literal(c->premises[lo].literal);
  size_t mid=lo+(hi-lo+1)/2;Symbol a=conjunction(c,lo,mid),b=conjunction(c,mid,hi);return term(boolean.And,a,b);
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
static Bound premise(Proof *p,const LraPremise *hint) {
  Symbol compare=hint->strict?p->less:p->le,literal=lra_literal(hint->literal),target=term(compare,hint->left,hint->right);
  Theorem orientation;
  if (hint->literal>0) orientation=fol_equal(literal,target);
  else if (hint->strict) orientation=proof_symm(rational_open(p->s,p->less,hint->left,hint->right));
  else {
    Theorem inner=rational_open(p->s,p->less,hint->right,hint->left);
    orientation=proof_diagonal_congruence(boolean.Not,inner);
    orientation=chain(orientation,proof_equation_symm(proof_instantiate(boolean.involution,target,Y)));
  }
  Theorem proof=rewrite(logic_extract(p->guard,literal),orientation);
  proof=rewrite(proof,rational_equation(p->s,hint->strict?"rat-less-difference":"rat-le-difference",hint->left,hint->right));
  char *text=mpz_get_str(NULL,10,hint->weight);theory_require(text!=NULL,"integer Farkas coefficient");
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
static Theorem complement_clause(const LraConflict *c,size_t lo,size_t hi) {
  if (hi-lo==1) {
    int lit=c->premises[lo].literal;Symbol value=lra_literal(lit);
    if (lit>0) return proof_refl(unary(boolean.Not,value));
    return proof_equation_symm(proof_instantiate(boolean.involution,lra_literal(-lit),Y));
  }
  size_t mid=lo+(hi-lo+1)/2;Symbol a=conjunction(c,lo,mid),b=conjunction(c,mid,hi);
  Theorem t=bool_not_and(a,b),left=complement_clause(c,lo,mid),right=complement_clause(c,mid,hi);
  return chain(t,proof_congruence(boolean.Or,left,right));
}
Theorem lra_prove_conflict(DefinitionState *s,LraNormalizer *normal,const LraConflict *c,Symbol *clause) {
  ScratchMark mark=theory_scratch_mark();
  Proof p={.s=s,.numbers=lra_normalizer_calculator(normal),.guard=conjunction(c,0,c->count)};
  p.le=require_rational_le(s);p.less=require_rational_less(s);p.add=require_rational_add(s);p.mul=require_rational_mul(s);p.sub=require_rational_sub(s);p.pos=require_rational_pos(s);
  Bound *parts=calloc(c->count,sizeof(*parts));theory_require(parts!=NULL,"Farkas proof pieces");size_t count=0;
  for (size_t i=0;i<c->count;++i) if (mpz_sgn(c->premises[i].weight)) parts[count++]=premise(&p,c->premises+i);
  theory_require(count!=0,"nonzero Farkas multiplier");Bound sum=combine(&p,parts,0,count);free(parts);
  RationalNumber constant;Theorem collected=lra_linear_constant(normal,sum.value,&constant);
  sum.proof=rewrite(sum.proof,proof_congruence(sum.strict?p.less:p.le,collected,proof_refl(boolean.False)));
  sum.value=get_thm(collected)->f;
  Theorem denied;
  if (constant.numerator==boolean.False) {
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
  Theorem result=chain(contradiction,complement_clause(c,0,c->count));*clause=get_thm(result)->f;
  return theory_scratch_return(mark,result);
}
