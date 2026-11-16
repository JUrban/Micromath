#ifndef MICROMATH_TPTP_FORMULA_ORDER_H
#define MICROMATH_TPTP_FORMULA_ORDER_H
#include "prover/core/theory.h"
/* Syntax-only head inspection; a head describes an existing application.
 * The callback must keep predicate and object operators opaque. */
typedef bool (*TptpFormulaHead)(Symbol,ThmBody *);
/* Prove the unconditional order A=And(A,B), or return zero. Searches only
 * structural weakening, connective variance and quantifier monotonicity,
 * optionally after checked negation normal form conversion. It never assumes
 * equality of bodies merely because they agree at a particular witness.
 * budget bounds distinct relation pairs and signed normalization nodes;
 * depth bounds recursion. Each successful relation is proved once per call.
 * Returned proofs have scratch lifetime; failure releases temporary facts. */
Theorem tptp_formula_order(Symbol a,Symbol b,TptpFormulaHead,size_t budget,unsigned depth);
/* Specialized fallback for a rearranged clause/conjunction. Index both DAGs
 * and apply fixed semilattice lemmas; do not normalize predicate definitions
 * or search Boolean assignments. Duplicate occurrences may be contracted. */
Theorem tptp_formula_permutation(Symbol a,Symbol b,TptpFormulaHead,size_t budget,unsigned depth);
/* Match an implication-chain continuation to its disjunctive clause using
 * checked implication expansion and structural permutation, without search. */
Theorem tptp_clause_equivalence(Symbol a,Symbol b,TptpFormulaHead,size_t budget,unsigned depth);
#endif
