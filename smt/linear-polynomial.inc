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
    if (!index || lra_variable(index-1).sort!=LRA_REAL) error(e->line,"expected source numeric variable '%s'",e->text);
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
