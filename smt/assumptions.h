#ifndef MICROMATH_SMT_ASSUMPTIONS_H
#define MICROMATH_SMT_ASSUMPTIONS_H
#include "prover/core/theory.h"

/* Read signed premise IDs without copying domain-specific premise arrays.
 * count must be nonzero; the reader preserves source order and polarity. */
typedef int (*SmtPremiseLiteral)(const void *premises,size_t index);
Symbol smt_conflict_guard(const void *premises,size_t count,SmtPremiseLiteral literal);
/* Prove Not(guard)=clause, where clause is the same balanced tree with OR
 * nodes and complemented literals. guard must come from the same premises
 * via smt_conflict_guard. Returns an ordinary scratch theorem. */
Theorem smt_conflict_complement(Symbol guard,const void *premises,size_t count,
                                SmtPremiseLiteral literal);

/* Extract selected premises from an already constructed conflict guard.
 * count is nonzero. The conjunction splits every [lo,hi) at
 * lo + ceil((hi-lo)/2), preserving premise order. prefix has count+1 entries,
 * starts at zero, and increments by one exactly for selected premises.
 * Returns count owned theorem handles: True=Impl(guard,premise) for selected
 * leaves, zero otherwise. They survive scratch reset until released below.
 * Does not assume roundedness, admit premises, or normalize arithmetic. */
Theorem *smt_conflict_assumptions(Symbol guard,size_t count,const size_t *prefix);
void smt_conflict_assumptions_end(Theorem *assumptions,size_t count);
#endif
