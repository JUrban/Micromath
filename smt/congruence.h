#ifndef SMT_CONGRUENCE_H
#define SMT_CONGRUENCE_H
#include "primo.h"
typedef struct Congruence Congruence;
enum { CC_ASSUME, CC_REFL, CC_SYM, CC_TRANS, CC_CONG };
typedef struct {
  unsigned kind;
  size_t a,b, first,second, *children,count,reverse;
} CCStep;
typedef struct {
  bool contradiction;
  size_t witness,root,terms,merges,congruences,step_count;
  const CCStep *steps;
} CCResult;
Congruence *cc_new(const Primo *problem);
/* Returned explanation belongs to the workspace until its next check. */
CCResult cc_check(Congruence *, const PrimoClause *, bool explain);
void cc_free(Congruence *);
#endif
