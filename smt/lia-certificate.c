#include "lia-certificate.h"
#include "definitions/numerals.h"
#include "definitions/arithmetic.h"
#include <ctype.h>
#include <stdarg.h>
#include <stdlib.h>
#include <string.h>
static const char *path;
static _Noreturn void error(size_t line,const char *fmt,...) {
  fprintf(stderr,"%s:%zu: ",path,line);va_list args;va_start(args,fmt);vfprintf(stderr,fmt,args);va_end(args);fputc('\n',stderr);exit(EXIT_FAILURE);
}
static void *alloc(size_t n,size_t size) {
  if (size && n>SIZE_MAX/size) error(0,"allocation overflow");
  void *p=calloc(n?n:1,size);if (!p) error(0,"out of memory");return p;
}
#include "linear-polynomial.inc"
static DefinitionState *state;
static Symbol integer(const mpz_t z) {
  mpz_t n;mpz_init(n);mpz_abs(n,z);char *str=mpz_get_str(NULL,10,n);Symbol v=definition_numeral(state,str);free(str);mpz_clear(n);
  return mpz_sgn(z)<0?definition_unary(state,require_integer_neg(state),v):v;
}
bool lia_chains_enabled(void) {
  const char *mode=getenv("MICROMATH_LIA_CHAINS");return !mode || strcmp(mode,"0");
}
static LiaDifference difference(Polynomial p) {
  if (!lia_chains_enabled()) return (LiaDifference){0};
  Symbol zero=definition_symbol(state,"bool.False"),left=zero,right=zero;
  mpz_t offset;mpz_init(offset);bool valid=true;
  for (size_t i=0;i<p.count && valid;++i) {
    Monomial *t=p.terms+i;
    if (t->variable==SIZE_MAX) mpz_neg(offset,mpq_numref(t->coefficient));
    else if (mpq_cmp_si(t->coefficient,1,1)==0 && left==zero) left=lra_variable(t->variable).s;
    else if (mpq_cmp_si(t->coefficient,-1,1)==0 && right==zero) right=lra_variable(t->variable).s;
    else valid=false;
  }
  LiaDifference out={0};
  if (valid && left!=right) out=(LiaDifference){true,left,right,integer(offset)};
  mpz_clear(offset);return out;
}
static Polynomial clone(Polynomial p) {
  Polynomial out={.count=p.count,.terms=alloc(p.count,sizeof(*p.terms))};
  for (size_t i=0;i<p.count;++i) { out.terms[i].variable=p.terms[i].variable;mpq_init(out.terms[i].coefficient);mpq_set(out.terms[i].coefficient,p.terms[i].coefficient); }return out;
}
static void integral(Polynomial p,size_t line) {
  for (size_t i=0;i<p.count;++i) if (mpz_cmp_ui(mpq_denref(p.terms[i].coefficient),1)) error(line,"integer coefficient required");
}
static Symbol expression(Polynomial p,size_t lo,size_t hi) {
  if (lo==hi) return definition_symbol(state,"bool.False");
  if (hi-lo==1) {
    Monomial *t=p.terms+lo;Symbol coefficient=integer(mpq_numref(t->coefficient));
    if (t->variable==SIZE_MAX) return coefficient;
    Symbol v=lra_variable(t->variable).s;
    return mpq_cmp_ui(t->coefficient,1,1)==0?v:definition_term(state,require_integer_mul(state),coefficient,v);
  }
  size_t mid=lo+(hi-lo)/2;Symbol a=expression(p,lo,mid),b=expression(p,mid,hi);return definition_term(state,require_integer_add(state),a,b);
}
static Polynomial premise(const LraExpr *e,LiaPremise *out) {
  LraValue v=lra_compile(e);if (v.sort!=LRA_BOOL) error(e->line,"Boolean premise required");out->literal=v.lit;
  bool negative=false;while (lra_form(e,"not")) { if (e->n!=2) error(e->line,"not arity");negative=!negative;e=e->items[1]; }
  bool lt=lra_form(e,"<"),le=lra_form(e,"<="),gt=lra_form(e,">"),ge=lra_form(e,">=");
  if (e->n!=3 || (!lt && !le && !gt && !ge)) error(e->line,"expected binary signed integer inequality");
  bool swap=(gt || ge)!=negative;out->strict=(lt || gt)!=negative;
  const LraExpr *a=e->items[swap?2:1],*b=e->items[swap?1:2];out->left=lra_compile(a).s;out->right=lra_compile(b).s;
  mpq_t q;mpq_init(q);mpq_set_si(q,-1,1);Polynomial result=sum(polynomial(a),scale(polynomial(b),q));
  if (out->strict) { mpq_set_ui(q,1,1);result=sum(result,single(SIZE_MAX,q)); }mpq_clear(q);integral(result,e->line);return result;
}
static const char *name(const LraExpr *e) { if (!e->text || e->string || !*e->text) error(e->line,"expected local name");return e->text; }
/* Conflict-local names are indexed once; long cut DAGs do not scan all
 * preceding steps at each reference. Entries hold index+1. */
static size_t *name_slots,name_mask;
static size_t index_of(const char **names,size_t count,const LraExpr *e,bool fresh) {
  const char *key=name(e);uint64_t hash=UINT64_C(14695981039346656037);
  for (const unsigned char *p=(const unsigned char *)key;*p;++p) { hash^=*p;hash*=UINT64_C(1099511628211); }
  size_t slot=(size_t)hash&name_mask;
  while (name_slots[slot]) {
    size_t i=name_slots[slot]-1;
    if (!strcmp(names[i],key)) {
      if (fresh) error(e->line,"duplicate local name '%s'",key);
      if (i>=count) error(e->line,"forward local reference '%s'",key);
      return i;
    }
    slot=(slot+1)&name_mask;
  }
  if (!fresh) error(e->line,"unknown local reference '%s'",key);
  name_slots[slot]=count+1;return count;
}
static void natural_literal(const LraExpr *e,mpz_t out,bool nonzero) {
  if (!e->text || e->quoted || e->string || !*e->text || strspn(e->text,"0123456789")!=strlen(e->text) || mpz_set_str(out,e->text,10) || (nonzero && !mpz_sgn(out))) error(e->line,"expected %s integer literal",nonzero?"positive":"nonnegative");
}
/* The floor is unchanged if a truncated divisor still supplies an upper
 * threshold above B. Keep at most four leading bits, making multiplication
 * mostly shifts. This is only a proof-plan hint; replay proves both bounds. */
static Symbol round_lower_divisor(const mpz_t bound,const mpz_t divisor,const mpz_t quotient) {
  const char *mode=getenv("MICROMATH_LIA_ROUNDING");
  if ((mode && !strcmp(mode,"0")) || mpz_sgn(quotient)<=0 || mpz_cmp_ui(quotient,15)>0 || mpz_sizeinbase(divisor,2)<32) return 0;
  /* A cold comparison template costs more than the saved multiplication for
   * short divisors. Force mode 1 is for measurement; automatic use is reserved
   * for large products with a non-power-of-two small multiplier. Native
   * digiCons products are cheaper below roughly 4096 bits. */
  unsigned long multiplier=mpz_get_ui(quotient)+1;
  if ((!mode || strcmp(mode,"1")) && (mpz_sizeinbase(divisor,2)<4096 || !(multiplier&(multiplier-1)))) return 0;
  mpz_t lower,threshold;mpz_inits(lower,threshold,NULL);Symbol result=0;size_t bits=mpz_sizeinbase(divisor,2);
  for (size_t keep=1;keep<=4;++keep) {
    mpz_fdiv_q_2exp(lower,divisor,bits-keep);mpz_mul_2exp(lower,lower,bits-keep);
    if (!mpz_cmp(lower,divisor)) continue;
    mpz_add_ui(threshold,quotient,1);mpz_mul(threshold,threshold,lower);
    if (mpz_cmp(bound,threshold)<0) { result=integer(lower);break; }
  }
  mpz_clears(lower,threshold,NULL);return result;
}
static LiaConflict conflict(const LraExpr *e) {
  if (!lra_form(e,"conflict-lia") || e->n!=3 || !lra_form(e->items[1],"premises") || !lra_form(e->items[2],"proof")) error(e->line,"expected conflict-lia with premises and proof");
  const LraExpr *ps=e->items[1],*proof=e->items[2];if (ps->n<2 || proof->n<2) error(e->line,"empty conflict");
  LiaConflict c={.count=ps->n-1};c.premises=alloc(c.count,sizeof(*c.premises));c.cuts=alloc(proof->n-1,sizeof(*c.cuts));
  if (c.count>SIZE_MAX-proof->n) error(e->line,"too many local steps");
  size_t cap=c.count+proof->n;
  const char **names=alloc(cap,sizeof(*names));Polynomial *polys=alloc(cap,sizeof(*polys));
  size_t slots=16;while (slots/2<cap) { if (slots>SIZE_MAX/2) error(e->line,"too many local names");slots*=2; }
  name_mask=slots-1;name_slots=alloc(slots,sizeof(*name_slots));
  for (size_t i=0;i<c.count;++i) {
    const LraExpr *p=ps->items[i+1];if (p->n!=2 || p->text) error(p->line,"expected (name inequality)");
    index_of(names,i,p->items[0],true);names[i]=name(p->items[0]);polys[i]=premise(p->items[1],c.premises+i);
    c.premises[i].difference=difference(polys[i]);
  }
  bool done=false;mpz_t divisor,k,bound,quotient,threshold;mpz_inits(divisor,k,bound,quotient,threshold,NULL);mpq_t factor;mpq_init(factor);
  for (size_t i=1;i<proof->n;++i) {
    const LraExpr *step=proof->items[i];size_t used=c.count+c.cut_count;
    if (done) error(step->line,"step after contradiction");
    if (lra_form(step,"contradiction")) {
      if (step->n!=2) error(step->line,"contradiction arity");
      c.conclusion=index_of(names,used,step->items[1],false);
      Polynomial p=polys[c.conclusion];if (p.count!=1 || p.terms[0].variable!=SIZE_MAX || mpq_sgn(p.terms[0].coefficient)<=0) error(step->line,"referenced bound is not a contradiction");done=true;continue;
    }
    if (!lra_form(step,"cut") || step->n<4) error(step->line,"expected (cut name divisor (reference weight) ...)");
    index_of(names,used,step->items[1],true);names[used]=name(step->items[1]);natural_literal(step->items[2],divisor,true);
    LiaCut *cut=c.cuts+c.cut_count;cut->divisor=integer(divisor);cut->references=alloc(step->n-3,sizeof(*cut->references));Polynomial combined={0};
    for (size_t j=3;j<step->n;++j) {
      const LraExpr *ref=step->items[j];if (ref->n!=2 || ref->text) error(ref->line,"expected (reference weight)");
      size_t index=index_of(names,used,ref->items[0],false);natural_literal(ref->items[1],k,false);
      if (!mpz_sgn(k)) continue;
      cut->references[cut->count++]=(LiaReference){index,integer(k)};
      mpq_set_z(factor,k);combined=sum(combined,scale(clone(polys[index]),factor));
    }
    if (!cut->count) error(step->line,"cut needs a nonzero weight");
    mpz_set_ui(bound,0);size_t variables=combined.count;
    if (variables && combined.terms[variables-1].variable==SIZE_MAX) { --variables;mpz_neg(bound,mpq_numref(combined.terms[variables].coefficient)); }
    for (size_t j=0;j<variables;++j) {
      mpz_ptr coefficient=mpq_numref(combined.terms[j].coefficient);
      if (!mpz_divisible_p(coefficient,divisor)) error(step->line,"divisor does not divide every variable coefficient");
      mpz_divexact(coefficient,coefficient,divisor);
    }
    cut->expression=expression(combined,0,variables);cut->bound=integer(bound);
    mpz_fdiv_q(quotient,bound,divisor);cut->quotient=integer(quotient);mpz_add_ui(threshold,quotient,1);mpz_mul(threshold,threshold,divisor);cut->threshold=integer(threshold);
    cut->round_lower_divisor=round_lower_divisor(bound,divisor,quotient);
    // The normalized cut is E - floor(B/d) <= 0.
    if (variables!=combined.count) { mpq_clear(combined.terms[variables].coefficient);combined.count=variables; }
    mpq_set_z(factor,quotient);mpq_neg(factor,factor);polys[used]=sum(combined,single(SIZE_MAX,factor));
    cut->difference=difference(polys[used]);
    ++c.cut_count;
  }
  if (!done) error(proof->line,"missing final contradiction");
  for (size_t i=0;i<c.count+c.cut_count;++i) poly_free(polys[i]);
  free(polys);free(names);free(name_slots);name_slots=NULL;mpq_clear(factor);mpz_clears(divisor,k,bound,quotient,threshold,NULL);return c;
}
LiaCertificate lia_certificate_read(DefinitionState *s,FILE *in,const char *file) {
  state=s;path=file;LraExpr *root=lra_read_certificate(in,file);LiaCertificate result={0};
  if (root->n!=1) error(1,"expected a single certificate");
  const LraExpr *whole=root->items[0],*conflicts=NULL;
  if (lra_form(whole,"conflict-lia")) { result.count=1;result.conflicts=alloc(1,sizeof(*result.conflicts));result.conflicts[0]=conflict(whole); }
  else {
    if (!lra_form(whole,"primo-conflicts")) error(whole->line,"expected primo-conflicts or conflict-lia");
    bool version=false,logic=false,signature=false,cnf=false;
    for (size_t i=1;i<whole->n;++i) {
      const LraExpr *e=whole->items[i];
      if (lra_form(e,"version") && !version && e->n==2 && lra_atom(e->items[1],"2")) version=true;
      else if (lra_form(e,"logic") && !logic && e->n==2 && lra_atom(e->items[1],"QF_LIA")) logic=true;
      else if (lra_form(e,"signature") && !signature) {
        signature=true;for (size_t j=1;j<e->n;++j) {
          const LraExpr *d=e->items[j];if (!lra_form(d,"declare-fun") || d->n!=4 || d->items[2]->text || d->items[2]->n || (!lra_atom(d->items[3],"Int") && !lra_atom(d->items[3],"Bool"))) error(d->line,"unsupported declaration");
          size_t index=lra_find_variable(name(d->items[1]));bool integer=lra_atom(d->items[3],"Int");
          if ((!index && integer) || (index && ((lra_variable(index-1).sort==LRA_REAL)!=integer))) error(d->line,"source/certificate sort mismatch");
        }
      } else if (lra_form(e,"cnf") && !cnf) cnf=true; /* Only the source challenge is trusted. */
      else if (lra_form(e,"conflicts") && !conflicts) conflicts=e;
      else error(e->line,"unexpected or duplicate section");
    }
    if (!version || !logic || !signature || !cnf || !conflicts) error(whole->line,"expected version 2 QF_LIA certificate");
    result.count=conflicts->n-1;result.conflicts=alloc(result.count,sizeof(*result.conflicts));
    for (size_t i=0;i<result.count;++i) result.conflicts[i]=conflict(conflicts->items[i+1]);
  }
  lra_expr_free(root);return result;
}
static void difference_symbols(LiaDifference d,SmtSymbolVisitor visit,void *context) {
  if (d.valid) { visit(context,d.left);visit(context,d.right);visit(context,d.offset); }
}
void lia_conflict_visit_symbols(const LiaConflict *c,SmtSymbolVisitor visit,void *context) {
  for (size_t i=0;i<c->count;++i) {
    const LiaPremise *p=c->premises+i;
    visit(context,p->left);visit(context,p->right);
    difference_symbols(p->difference,visit,context);
  }
  for (size_t i=0;i<c->cut_count;++i) {
    const LiaCut *cut=c->cuts+i;
    visit(context,cut->divisor);visit(context,cut->expression);visit(context,cut->bound);
    visit(context,cut->quotient);visit(context,cut->threshold);visit(context,cut->round_lower_divisor);
    difference_symbols(cut->difference,visit,context);
    for (size_t j=0;j<cut->count;++j) visit(context,cut->references[j].weight);
  }
}
void lia_certificate_free(LiaCertificate *c) {
  for (size_t i=0;i<c->count;++i) { LiaConflict *p=c->conflicts+i;for (size_t j=0;j<p->cut_count;++j) free(p->cuts[j].references);free(p->cuts);free(p->premises); }
  free(c->conflicts);memset(c,0,sizeof(*c));
}
