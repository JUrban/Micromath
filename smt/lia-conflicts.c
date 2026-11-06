#include "lia-conflicts.h"
#include "linear-bridges.h"
#include "prover/logic/fol.h"
#include <stdlib.h>
typedef struct { Symbol left,right;Theorem proof; } Bound;
typedef struct { DefinitionState *s;LiaNormalizer *normal;Symbol guard,le,less,add,mul,neg; } Proof;
static Theorem chain(Theorem a,Theorem b) {
  if (get_thm(a)->f!=get_thm(b)->out) a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}
static Theorem rewrite(Theorem t,Theorem eq) {
  if (get_thm(t)->y!=get_thm(eq)->out) t=logic_rewrite(t,fol_equal(get_thm(t)->y,get_thm(eq)->out));
  return logic_rewrite(t,eq);
}
static Theorem apply(Theorem law,Theorem p) {
  p=logic_rewrite(p,fol_equal(get_thm(p)->y,get_thm(law)->x));return bool_implication_transitive(p,law);
}
static Symbol conjunction(const LiaConflict *c,size_t lo,size_t hi) {
  if (hi-lo==1) return lra_literal(c->premises[lo].literal);
  size_t mid=lo+(hi-lo+1)/2;
  Symbol a=conjunction(c,lo,mid),b=conjunction(c,mid,hi);return term(boolean.And,a,b);
}
static Bound premise(Proof *p,const LiaPremise *hint) {
  Symbol compare=hint->strict?p->less:p->le,literal=lra_literal(hint->literal),target=term(compare,hint->left,hint->right);Theorem orientation;
  if (hint->literal>0) orientation=fol_equal(literal,target);
  else if (!hint->strict) orientation=proof_symm(integer_open(p->s,p->le,hint->left,hint->right));
  else {
    orientation=proof_diagonal_congruence(boolean.Not,integer_open(p->s,p->le,hint->right,hint->left));
    orientation=chain(orientation,proof_equation_symm(proof_instantiate(boolean.involution,target,Y)));
  }
  Theorem result=rewrite(logic_extract(p->guard,literal),orientation);Symbol left=hint->left;
  if (hint->strict) { result=apply(integer_less_discrete(p->s,left,hint->right),result);left=term(p->add,left,boolean.True); }
  return (Bound){left,hint->right,result};
}
static Bound scale(Proof *p,Bound a,Symbol weight) {
  if (weight==boolean.True) return a;
  Theorem number=logic_from_truth(p->guard,numeral_prove_natural(p->normal->numbers,weight));
  Theorem result=apply(integer_le_scale(p->s,a.left,a.right,weight),bool_implications_conjoin(a.proof,number));
  return (Bound){term(p->mul,a.left,weight),term(p->mul,a.right,weight),result};
}
static Bound combine(Proof *p,const LiaCut *cut,Bound *bounds,size_t lo,size_t hi) {
  if (hi-lo==1) { LiaReference r=cut->references[lo];return scale(p,bounds[r.index],r.weight); }
  size_t mid=lo+(hi-lo)/2;Bound a=combine(p,cut,bounds,lo,mid),b=combine(p,cut,bounds,mid,hi);
  Theorem result=apply(integer_le_add(p->s,a.left,a.right,b.left,b.right),bool_implications_conjoin(a.proof,b.proof));
  return (Bound){term(p->add,a.left,b.left),term(p->add,a.right,b.right),result};
}
/* Match inequalities by cancelling a single balanced residual. Translating
 * the same difference back on both sides avoids separately normalizing them. */
static Bound match(Proof *p,Bound a,Symbol left,Symbol right) {
  if (a.left==left && a.right==right) return a;
  Symbol opposite=unary(p->neg,a.right),difference=term(p->add,a.left,opposite);
  Symbol wanted=term(p->add,left,unary(p->neg,right));
  Theorem translate=integer_le_translate(p->s,a.left,a.right,opposite);
  Theorem first=rewrite(a.proof,proof_symm(translate));
  Theorem zero=integer_equation(p->s,"int-add-neg",a.right,a.right);
  first=rewrite(first,proof_congruence(p->le,lia_equal(p->normal,difference,wanted),zero));
  Theorem back=integer_le_translate(p->s,left,right,unary(p->neg,right));
  Theorem backzero=integer_equation(p->s,"int-add-neg",right,right);
  back=chain(proof_symm(back),proof_congruence(p->le,proof_refl(wanted),backzero));
  first=rewrite(first,proof_symm(back));return (Bound){left,right,first};
}
static Bound cut(Proof *p,const LiaCut *c,Bound *bounds) {
  Bound total=combine(p,c,bounds,0,c->count);
  Symbol left=term(p->mul,c->expression,c->divisor);
  total=match(p,total,left,c->bound);
  if (c->divisor==boolean.True) {
    Theorem one=proof_congruence(p->mul,proof_refl(c->expression),proof_symm(arithmetic_successor_zero(p->s)));
    one=chain(one,integer_equation(p->s,"int-mul-one",c->expression,c->expression));
    one=chain(one,linear_identity(p->normal->linear,c->expression));
    return (Bound){c->expression,c->quotient,rewrite(total.proof,proof_congruence(p->le,one,proof_refl(c->bound)))};
  }
  Theorem number=logic_from_truth(p->guard,numeral_prove_natural(p->normal->numbers,c->divisor));
  Theorem sum=numeral_prove_signed_add(p->normal->numbers,c->quotient,boolean.True);
  Theorem product=numeral_prove_signed_mul(p->normal->numbers,get_thm(sum)->f,c->divisor);
  Theorem threshold=chain(proof_congruence(p->mul,sum,proof_refl(c->divisor)),product);
  theory_require(get_thm(threshold)->f==c->threshold,"cut threshold witness");
  Theorem strict=integer_numeral_less(p->s,p->normal->numbers,c->bound,c->threshold);
  strict=chain(strict,proof_congruence(p->less,proof_refl(c->bound),proof_symm(threshold)));
  Theorem facts=bool_implications_conjoin(bool_implications_conjoin(total.proof,number),logic_from_truth(p->guard,strict));
  Theorem result=apply(integer_round_cut(p->s,c->expression,c->divisor,c->quotient,c->bound),facts);
  return (Bound){c->expression,c->quotient,result};
}
static Theorem complement(const LiaConflict *c,size_t lo,size_t hi) {
  if (hi-lo==1) {
    int lit=c->premises[lo].literal;return lit>0?proof_refl(unary(boolean.Not,lra_literal(lit))):proof_equation_symm(proof_instantiate(boolean.involution,lra_literal(-lit),Y));
  }
  
  size_t mid=lo+(hi-lo+1)/2;Theorem t=bool_not_and(conjunction(c,lo,mid),conjunction(c,mid,hi));
  Theorem a=complement(c,lo,mid),b=complement(c,mid,hi);return chain(t,proof_congruence(boolean.Or,a,b));
}
Theorem lia_prove_conflict(DefinitionState *s,LiaNormalizer *n,const LiaConflict *c,Symbol *clause) {
  ScratchMark mark=theory_scratch_mark();Proof p={s,n,conjunction(c,0,c->count),require_integer_le(s),require_integer_less(s),require_integer_add(s),require_integer_mul(s),require_integer_neg(s)};
  size_t count=c->count+c->cut_count;Bound *bounds=calloc(count,sizeof(*bounds));theory_require(bounds!=NULL,"integer cut facts");
  for (size_t i=0;i<c->count;++i) { ScratchMark m=theory_scratch_mark();bounds[i]=premise(&p,c->premises+i);bounds[i].proof=theory_retain(bounds[i].proof);theory_scratch_reset(m); }
  for (size_t i=0;i<c->cut_count;++i) { ScratchMark m=theory_scratch_mark();bounds[c->count+i]=cut(&p,c->cuts+i,bounds);bounds[c->count+i].proof=theory_retain(bounds[c->count+i].proof);theory_scratch_reset(m); }
  Bound last=bounds[c->conclusion];
  /* Final contradiction can reference a premise directly as well as a cut. */
  Symbol diff=term(p.add,last.left,unary(p.neg,last.right));LinearNumber constant;
  Theorem zero=linear_constant(n->linear,diff,&constant);
  Theorem shifted=integer_le_translate(s,last.left,last.right,unary(p.neg,last.right));
  Theorem final=rewrite(last.proof,proof_symm(shifted));
  final=rewrite(final,proof_congruence(p.le,zero,integer_equation(s,"int-add-neg",last.right,last.right)));
  Bound normalized={get_thm(zero)->f,boolean.False,final};
  Theorem positive=integer_numeral_less(s,n->numbers,boolean.False,constant.numerator);
  Theorem negative=rewrite(normalized.proof,integer_open(s,p.le,constant.numerator,boolean.False));
  Theorem result=logic_refute(logic_from_truth(p.guard,positive),negative);
  result=chain(result,complement(c,0,c->count));*clause=get_thm(result)->f;
  for (size_t i=0;i<count;++i) theory_release(bounds[i].proof);
  free(bounds);
  return theory_scratch_return(mark,result);
}
static Theorem bridge_identity(void *n,Symbol v) { return linear_identity(((LiaNormalizer *)n)->linear,v); }
static Theorem bridge_order(void *n,Symbol a,Symbol b) { return integer_eq_order(((LiaNormalizer *)n)->s,a,b); }
void lia_prepare_bridges(DefinitionState *s,LiaNormalizer *normal) {
  LinearBridges b={normal,require_integer_add(s),require_integer_mul(s),0,require_integer_le(s),require_integer_less(s),bridge_identity,bridge_order};linear_prepare_bridges(&b);
}
void lia_prepare(DefinitionState *s) {
  static const char *names[]={"to-int-idempotent","int-add-comm","int-add-assoc","int-add-zero-right","int-add-neg","int-mul-comm","int-mul-assoc","int-mul-one","int-mul-zero","int-distributive","int-mul-neg-left"};
  for (size_t i=0;i<sizeof(names)/sizeof(*names);++i) { ScratchMark m=theory_scratch_mark();require_arithmetic_theorem(s,arithmetic_challenge(names[i]));theory_scratch_reset(m); }
  NumeralProver *numbers=numeral_prover_begin(s);numeral_prover_prepare_mul(numbers);numeral_prover_end(numbers);
  ScratchMark m=theory_scratch_mark();integer_round_cut(s,X,Y,X,Y);integer_le_add(s,X,Y,X,Y);integer_eq_order(s,X,Y);integer_add_cancel(s,X,Y);theory_scratch_reset(m);
}
