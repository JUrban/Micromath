#include "filter-embed-template.inc"
/* CNF-relative literal filters. The ordinary predicate is kept
 * separately: the opposite of C AND a is C AND NOT a, not NOT(C AND a). */
static Theorem fcnf(Filter *f) {
  if (f->cnf_fixed) return f->cnf_fixed;
  ScratchMark mark=theory_scratch_mark();
  Theorem result;
  if (f==filter_cnf) result=fcached_idempotent(f);
  else if (f->left) {
    result=fs1(fcnf(f->left),fargument(f->right,false),f->definition,f->definition);
  } else {
    theory_require(f->plain!=NULL,"embedded literal CNF containment");
    result=ffold(filter_cnf,f->s,embed_apply(EMBED_CONTAINMENT,f,NULL));
  }
  f->cnf_fixed=theory_retain(result);
  theory_scratch_reset(mark);
  return f->cnf_fixed;
}

static Theorem fembed_partition(Filter *p,Filter *n) {
  p->partition=theory_retain(embed_apply(EMBED_COVERAGE,p,n));return p->partition;
}
static Theorem fembed_opposites(Filter *p,Filter *n) {
  Theorem raw=embed_apply(EMBED_ANNIHILATION,p,n);
  p->opposite_zero=theory_retain(fs2(p->form,f_unary_at(p,n->s),fargument(n,true),raw));
  return p->opposite_zero;
}
static Theorem fembed_dual(Filter *pos,Filter *neg) {
  if(!pos->dual) {
    bool negative=pos->literal_index&1;
    pos->dual=theory_retain(embed_apply(negative?EMBED_NEGATIVE_DUAL:EMBED_POSITIVE_DUAL,negative?neg:pos,negative?pos:neg));
  }
  return pos->dual;
}
