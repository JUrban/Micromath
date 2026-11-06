#include "lra-certificate.h"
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
/* Sparse polynomials stay ordered by source variable index, with the constant
 * last. Merging is linear, and cancelled terms are dropped immediately. */
typedef struct { size_t variable;mpq_t coefficient; } Monomial;
typedef struct { Monomial *terms;size_t count; } Polynomial;
static void poly_free(Polynomial p) { for (size_t i=0;i<p.count;++i) mpq_clear(p.terms[i].coefficient);free(p.terms); }
static Polynomial single(size_t v,const mpq_t q) {
  Polynomial p={0};if (!mpq_sgn(q)) return p;
  p.terms=alloc(1,sizeof(*p.terms));p.count=1;p.terms[0].variable=v;mpq_init(p.terms[0].coefficient);mpq_set(p.terms[0].coefficient,q);return p;
}
static Polynomial sum(Polynomial a,Polynomial b) {
  if (a.count>SIZE_MAX-b.count) error(0,"polynomial size overflow");
  Polynomial p={.terms=alloc(a.count+b.count,sizeof(*p.terms))};size_t i=0,j=0;
  while (i<a.count || j<b.count) {
    Monomial *t=p.terms+p.count;mpq_init(t->coefficient);
    if (j==b.count || (i<a.count && a.terms[i].variable<b.terms[j].variable)) {
      t->variable=a.terms[i].variable;mpq_set(t->coefficient,a.terms[i++].coefficient);
    } else if (i==a.count || b.terms[j].variable<a.terms[i].variable) {
      t->variable=b.terms[j].variable;mpq_set(t->coefficient,b.terms[j++].coefficient);
    } else {
      t->variable=a.terms[i].variable;mpq_add(t->coefficient,a.terms[i++].coefficient,b.terms[j++].coefficient);
    }
    if (mpq_sgn(t->coefficient)) ++p.count;else mpq_clear(t->coefficient);
  }
  poly_free(a);poly_free(b);return p;
}
static Polynomial scale(Polynomial p,const mpq_t k) {
  if (!mpq_sgn(k)) { poly_free(p);return (Polynomial){0}; }
  for (size_t i=0;i<p.count;++i) mpq_mul(p.terms[i].coefficient,p.terms[i].coefficient,k);
  return p;
}
static bool scalar(Polynomial p,mpq_t result) {
  if (!p.count) { mpq_set_ui(result,0,1);return true; }
  if (p.count==1 && p.terms[0].variable==SIZE_MAX) { mpq_set(result,p.terms[0].coefficient);return true; }
  return false;
}
static bool numeric(const LraExpr *e,mpq_t value) {
  if (!e->text || e->quoted || e->string || !isdigit((unsigned char)e->text[0])) return false;
  size_t n=strlen(e->text),dot=n;
  char *digits=alloc(n+1,1);size_t written=0;
  for (size_t i=0;i<n;++i) {
    char c=e->text[i];
    if (c=='.' && dot==n) dot=i;
    else if (c>='0' && c<='9') digits[written++]=c;
    else error(e->line,"invalid numeric literal");
  }
  if (!written || dot==0 || dot==n-1) error(e->line,"invalid decimal");
  if (mpz_set_str(mpq_numref(value),digits,10)) error(e->line,"invalid integer");
  free(digits);
  mpz_ui_pow_ui(mpq_denref(value),10,dot==n?0:n-dot-1);mpq_canonicalize(value);return true;
}
static Polynomial polynomial(const LraExpr *e) {
  mpq_t q;mpq_init(q);Polynomial result={0};
  if (numeric(e,q)) result=single(SIZE_MAX,q);
  else if (e->text) {
    size_t index=lra_find_variable(e->text);
    if (!index || lra_variable(index-1).sort!=LRA_REAL) error(e->line,"expected source Real variable '%s'",e->text);
    mpq_set_ui(q,1,1);result=single(index-1,q);
  } else if (lra_form(e,"+") || lra_form(e,"-")) {
    bool minus=lra_form(e,"-");if (e->n<(minus?2u:3u)) error(e->line,"too few sum operands");
    for (size_t i=1;i<e->n;++i) {
      Polynomial next=polynomial(e->items[i]);
      if (minus && (i>1 || e->n==2)) { mpq_set_si(q,-1,1);next=scale(next,q); }
      result=sum(result,next);
    }
  } else if (lra_form(e,"*") || lra_form(e,"/")) {
    if (e->n<3) error(e->line,"too few product operands");
    bool divide=lra_form(e,"/");result=polynomial(e->items[1]);
    for (size_t i=2;i<e->n;++i) {
      Polynomial next=polynomial(e->items[i]);
      if (scalar(next,q)) {
        if (divide) { if (!mpq_sgn(q)) error(e->line,"division by zero");mpq_inv(q,q); }
        result=scale(result,q);poly_free(next);
      } else if (!divide && scalar(result,q)) { poly_free(result);result=scale(next,q); }
      else error(e->line,"nonlinear arithmetic in conflict");
    }
  } else error(e->line,"unsupported linear arithmetic expression in conflict");
  mpq_clear(q);return result;
}
static bool weight(const LraExpr *e,mpq_t q) {
  if (numeric(e,q)) return mpz_cmp_ui(mpq_denref(q),1)==0 && mpq_sgn(q)>=0;
  if (!lra_form(e,"/") || e->n!=3) return false;
  mpq_t a,b;mpq_inits(a,b,NULL);
  bool ok=numeric(e->items[1],a) && numeric(e->items[2],b) && mpz_cmp_ui(mpq_denref(a),1)==0 && mpz_cmp_ui(mpq_denref(b),1)==0 && mpq_sgn(a)>=0 && mpq_sgn(b)>0;
  if (ok) mpq_div(q,a,b);
  mpq_clears(a,b,NULL);return ok;
}
static Polynomial premise(const LraExpr *e,LraPremise *out) {
  LraValue v=lra_compile(e);if (v.sort!=LRA_BOOL) error(e->line,"conflict premise must be Boolean");out->literal=v.lit;
  bool negative=false;
  while (lra_form(e,"not")) { if (e->n!=2) error(e->line,"not arity");negative=!negative;e=e->items[1]; }
  bool lt=lra_form(e,"<"),le=lra_form(e,"<="),gt=lra_form(e,">"),ge=lra_form(e,">=");
  if (e->n!=3 || (!lt && !le && !gt && !ge)) error(e->line,"conflict premise must be a binary signed inequality");
  bool swap=(gt || ge)!=negative;out->strict=(lt || gt)!=negative;
  const LraExpr *a=e->items[swap?2:1],*b=e->items[swap?1:2];
  out->left=lra_compile(a).s;out->right=lra_compile(b).s;
  Polynomial left=polynomial(a),right=polynomial(b);mpq_t minus;mpq_init(minus);mpq_set_si(minus,-1,1);
  right=scale(right,minus);mpq_clear(minus);return sum(left,right);
}
LraCertificate lra_certificate_read(FILE *in,const char *file) {
  path=file;LraExpr *root=lra_read(in,file);
  if (root->n!=1 || !lra_form(root->items[0],"primo-conflicts")) error(1,"expected primo-conflicts");
  const LraExpr *whole=root->items[0],*version=NULL,*logic=NULL,*signature=NULL,*cnf=NULL,*conflicts=NULL;
  for (size_t i=1;i<whole->n;++i) {
    const LraExpr *e=whole->items[i];const LraExpr **slot=
      lra_form(e,"version")?&version:lra_form(e,"logic")?&logic:lra_form(e,"signature")?&signature:lra_form(e,"cnf")?&cnf:lra_form(e,"conflicts")?&conflicts:NULL;
    if (!slot || *slot) error(e->line,"unexpected or duplicate certificate section");
    *slot=e;
  }
  if (!version || version->n!=2 || !lra_atom(version->items[1],"2") || !logic || logic->n!=2 || !lra_atom(logic->items[1],"QF_LRA") || !signature || !cnf || !conflicts) error(whole->line,"expected version 2 QF_LRA certificate with signature, cnf and conflicts");
  for (size_t i=1;i<signature->n;++i) {
    const LraExpr *e=signature->items[i];
    if (!lra_form(e,"declare-fun") || e->n!=4 || !e->items[1]->text || e->items[1]->string || e->items[2]->text || e->items[2]->n || (!lra_atom(e->items[3],"Bool") && !lra_atom(e->items[3],"Real"))) error(e->line,"unsupported certificate declaration");
    size_t index=lra_find_variable(e->items[1]->text);
    if (index && ((lra_variable(index-1).sort==LRA_REAL)!=lra_atom(e->items[3],"Real"))) error(e->line,"source/certificate variable sort mismatch");
    /* Producer Boolean auxiliaries belong only to its ignored CNF. */
    if (!index && lra_atom(e->items[3],"Real")) error(e->line,"unknown source Real variable '%s'",e->items[1]->text);
  }
  LraCertificate result={.count=conflicts->n-1,.conflicts=alloc(conflicts->n-1,sizeof(*result.conflicts))};
  for (size_t i=0;i<result.count;++i) {
    const LraExpr *e=conflicts->items[i+1];if (!lra_form(e,"conflict-lra") || e->n<2) error(e->line,"expected nonempty conflict-lra");
    LraConflict *c=result.conflicts+i;c->count=e->n-1;c->line=e->line;c->premises=alloc(c->count,sizeof(*c->premises));mpq_init(c->constant);
    mpq_t *weights=alloc(c->count,sizeof(*weights));mpz_t common;mpz_init_set_ui(common,1);
    for (size_t j=0;j<c->count;++j) {
      const LraExpr *item=e->items[j+1];if (item->text || item->n!=2) error(item->line,"expected (inequality weight)");
      mpq_init(weights[j]);if (!weight(item->items[1],weights[j])) error(item->line,"expected nonnegative rational weight with positive denominator");
      mpz_lcm(common,common,mpq_denref(weights[j]));
    }
    Polynomial combined={0};
    for (size_t j=0;j<c->count;++j) {
      LraPremise *p=c->premises+j;mpz_init(p->weight);
      mpz_divexact(p->weight,common,mpq_denref(weights[j]));mpz_mul(p->weight,p->weight,mpq_numref(weights[j]));
      Polynomial next=premise(e->items[j+1]->items[0],p);mpq_set_z(weights[j],p->weight);combined=sum(combined,scale(next,weights[j]));
      c->strict|=p->strict && mpz_sgn(p->weight)>0;mpq_clear(weights[j]);
    }
    free(weights);mpz_clear(common);
    /* A zero-weight premise is unnecessary. Prove the stronger clause without
     * it, so an irrelevant atom cannot obstruct the later SAT refutation. */
    size_t used=0;
    for (size_t j=0;j<c->count;++j) {
      if (!mpz_sgn(c->premises[j].weight)) mpz_clear(c->premises[j].weight);
      else { if (used!=j) c->premises[used]=c->premises[j];++used; }
    }
    c->count=used;
    if (combined.count>1 || (combined.count && combined.terms[0].variable!=SIZE_MAX)) error(e->line,"weighted variables do not cancel");
    if (combined.count) mpq_set(c->constant,combined.terms[0].coefficient);
    poly_free(combined);
    if (mpq_sgn(c->constant)<0 || (!mpq_sgn(c->constant) && !c->strict)) error(e->line,"weighted sum is not a contradiction (strictness requires positive weight)");
  }
  lra_expr_free(root);return result;
}
void lra_certificate_free(LraCertificate *c) {
  for (size_t i=0;i<c->count;++i) {
    for (size_t j=0;j<c->conflicts[i].count;++j) mpz_clear(c->conflicts[i].premises[j].weight);
    free(c->conflicts[i].premises);mpq_clear(c->conflicts[i].constant);
  }
  free(c->conflicts);memset(c,0,sizeof(*c));
}
