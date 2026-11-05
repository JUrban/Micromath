#ifndef SMT_PROVING_CONFLICTS_H
#define SMT_PROVING_CONFLICTS_H
#include "congruence.h"
#include "prover/logic/eq.h"
/* Borrow the input and its interpreted declarations/terms. Requires equality
 * metadata and a caller-owned recipe scope when proving; no new axioms. */
void smt_conflicts_begin(const Primo *,const Symbol *declarations,const Symbol *terms,bool meet);
/* Define the balanced disjunction of negated assumptions, with a fresh root. */
Symbol smt_conflict_clause(size_t index);
/* Result is True=clause(X,Y), valid without any CNF assumption. */
Theorem smt_prove_conflict(size_t index,const CCResult *explanation);
const uint64_t *smt_conflict_costs(void); /* assumptions,symmetry,transitivity,pairs,functions,preparation,closure,join */
void smt_conflicts_end(void);
#endif
