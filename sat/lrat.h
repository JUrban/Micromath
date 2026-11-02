#ifndef SAT_LRAT_H
#define SAT_LRAT_H
#include "theory.h"
/* One replay session. Caller owns variables and keeps premise theorems live.
 * Initial literals additionally allow 0=false and INT64_MIN=true, preserving
 * the source tree while DIMACS omits false and represents tautologies by v|!v.
 * LRAT additions accept ordinary nonzero variable literals only. */
void sat_lrat_begin(Symbol cnf,size_t count,const Symbol *variables);
void sat_lrat_add(uint64_t id,const int64_t *literals,size_t count,Symbol clause,
                  Theorem premise,bool globally_true);
/* Returns False=cnf(X,Y). No recording/scope ownership is taken here. */
Theorem sat_lrat_replay(FILE *input,const char *path);
void sat_lrat_end(void);
#endif
