#ifndef MICROMATH_SAT_FILTER_BACKEND_H
#define MICROMATH_SAT_FILTER_BACKEND_H
#include "lrat-internal.h"

/* Private backend facade. Clause records belong to LRAT; filter certificates
 * belong to this backend. begin/end bracket one active LRAT session. */
void filter_begin(void);
void filter_end(void);
void filter_note_input(Clause *c);
void filter_native_input(Clause *c,const size_t *positions,Theorem zero,bool unit);
void filter_release_clause(Clause *c);
bool filter_has_contradiction(void);
void filter_rup(Reader *r, Clause *c, Numbers hints);
Theorem filter_finish(void);
bool filter_lazy_defer(Reader *r, Clause *c, Numbers *hints);
void filter_retire_clause(Clause *c, uint64_t round);

/* Proof-free demand accounting during the LRAT goal scan. */
void filter_small_plan_record(Clause *c);
void filter_small_plan_clear(void);
#endif
