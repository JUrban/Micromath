/* Untrusted bounded search for shared weight/source-factor quotients. A plan
 * changes only how inequalities are combined; every resulting cancellation
 * and positive scaling still has an ordinary kernel proof. */
enum { FACTOR_BASE_LIMIT=48,FACTOR_LIMIT=1024,FACTOR_QUOTIENT_LIMIT=32768,FACTOR_GROUP_LIMIT=128 };
typedef struct { unsigned long values[FACTOR_LIMIT];size_t count; } FactorChoices;
typedef struct { mpz_t value;size_t premise; } FactorQuotient;
static void factor_choice(FactorChoices *f,unsigned long v,size_t limit) {
  if (!v || f->count==limit) return;
  for (size_t i=0;i<f->count;++i) if (f->values[i]==v) return;
  f->values[f->count++]=v;
}
static void factor_source(FactorChoices *f,const LraExpr *e) {
  mpq_t q;mpq_init(q);
  if (numeric(e,q)) {
    if (mpz_fits_ulong_p(mpq_numref(q)) && mpz_cmp_ui(mpq_numref(q),65536)<=0)
      factor_choice(f,mpz_get_ui(mpq_numref(q)),FACTOR_BASE_LIMIT);
    if (mpz_fits_ulong_p(mpq_denref(q)) && mpz_cmp_ui(mpq_denref(q),65536)<=0)
      factor_choice(f,mpz_get_ui(mpq_denref(q)),FACTOR_BASE_LIMIT);
  } else if (!e->text) for (size_t i=1;i<e->n;++i) factor_source(f,e->items[i]);
  mpq_clear(q);
}
static int factor_quotient_compare(const void *a,const void *b) {
  const FactorQuotient *x=a,*y=b;int order=mpz_cmp(x->value,y->value);
  return order?order:x->premise<y->premise?-1:x->premise>y->premise;
}
static void factor_plan(LraConflict *c,const LraExpr *source) {
  const char *mode=getenv("MICROMATH_LRA_FACTORS");
  if ((mode && !strcmp(mode,"0")) || c->count<2) return;
  bool large=false;for (size_t i=0;i<c->count;++i) large|=mpz_sizeinbase(c->premises[i].weight,2)>=16;
  if (!large) return;
  FactorChoices choices={0};for (unsigned long i=1;i<=16;++i) factor_choice(&choices,i,FACTOR_BASE_LIMIT);
  for (size_t i=1;i<source->n;++i) factor_source(&choices,source->items[i]->items[0]);
  size_t base=choices.count;
  for (size_t i=0;i<base;++i) for (size_t j=i;j<base;++j)
    if (choices.values[i]<=UINT32_MAX/choices.values[j]) factor_choice(&choices,choices.values[i]*choices.values[j],FACTOR_LIMIT);
  FactorQuotient *q=alloc(FACTOR_QUOTIENT_LIMIT,sizeof(*q));size_t count=0;
  /* Budget exhaustion disables further candidate discovery, never a clause
   * or proof. All premises not selected below retain their original weight. */
  for (size_t i=0;i<c->count && count<FACTOR_QUOTIENT_LIMIT;++i)
    for (size_t j=0;j<choices.count && count<FACTOR_QUOTIENT_LIMIT;++j)
      if (mpz_divisible_ui_p(c->premises[i].weight,choices.values[j])) {
        mpz_init(q[count].value);mpz_divexact_ui(q[count].value,c->premises[i].weight,choices.values[j]);
        q[count++].premise=i;
      }
  qsort(q,count,sizeof(*q),factor_quotient_compare);
  bool *used=alloc(c->count,sizeof(*used));size_t assigned=0;
  LraFactorGroup *groups=alloc(c->count,sizeof(*groups));size_t group_count=0;
  while (assigned<c->count && group_count<FACTOR_GROUP_LIMIT) {
    size_t best=SIZE_MAX,best_end=0,best_members=0;double best_score=0;
    for (size_t i=0;i<count;) {
      size_t end=i+1;while (end<count && !mpz_cmp(q[i].value,q[end].value)) ++end;
      size_t members=0;for (size_t j=i;j<end;++j) members+=!used[q[j].premise];
      size_t bits=mpz_sizeinbase(q[i].value,2);
      double score=members>1?(double)(members-1)*(double)bits:0;
      if (members>1 && bits>=16 && score>best_score) {best=i;best_end=end;best_members=members;best_score=score;}
      i=end;
    }
    if (best==SIZE_MAX) break;
    LraFactorGroup *g=groups+group_count++;mpz_init_set(g->factor,q[best].value);g->members=alloc(best_members,sizeof(*g->members));
    for (size_t i=best;i<best_end;++i) if (!used[q[i].premise]) {
      size_t member=q[i].premise;used[member]=true;g->members[g->count++]=member;++assigned;
    }
  }
  if (group_count) {
    /* Singletons stay last, ordered as in the certificate. */
    for (size_t i=0;i<c->count;++i) if (!used[i]) {
      LraFactorGroup *g=groups+group_count++;mpz_init_set_ui(g->factor,1);g->count=1;g->members=alloc(1,sizeof(*g->members));g->members[0]=i;
    }
    c->factor_groups=groups;c->factor_group_count=group_count;
  } else free(groups);
  free(used);for (size_t i=0;i<count;++i) mpz_clear(q[i].value);free(q);
}
