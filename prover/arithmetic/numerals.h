#ifndef MICROMATH_NUMERAL_PROVER_H
#define MICROMATH_NUMERAL_PROVER_H
#include "definitions/definition.h"

typedef struct NumeralProver NumeralProver;
typedef struct {
  uint64_t additions,small_requests,small_hits,small_builds;
  uint64_t multiplications,product_requests,product_hits,product_builds,shifts;
  uint64_t work_hits,work_peak;
  uint64_t signed_requests,signed_hits,signed_builds;
  uint64_t natural_requests,natural_hits,order_requests,order_hits;
} NumeralProofStats;
/* One context in an active prover/lemma-store session. Inputs are the canonical
 * symbols returned by definitions/numerals.h, not arbitrary arithmetic terms.
 * The context roots parsed terms until end. Returned proofs use scratch;
 * retain them normally if needed across resets. */
NumeralProver *numeral_prover_begin(DefinitionState *);
/* Optional eager preparation, independent of the operands. Proof entry points
 * call it lazily. */
void numeral_prover_prepare(NumeralProver *);
/* Exact kernel equality intAdd(a,b) = result(X,Y). The RHS is canonical.
 * On-demand cache for 0<=a,b<16; named cache entries survive theory saves. */
Theorem numeral_prove_add(NumeralProver *,Symbol a,Symbol b);
/* Rearrange the MSB-first Horner expression h := 2*h+bit into a numeral.
 * Splits bit blocks structurally; performs no numeral addition/multiplication. */
Theorem numeral_prove_binary(NumeralProver *,const unsigned char *bits,size_t count);
/* Exact kernel equality intMul(a,b) = result(X,Y), also canonical.
 * Has its own on-demand 0..15 factor cache, saved with named lemmas. */
Theorem numeral_prove_mul(NumeralProver *,Symbol a,Symbol b);
/* Signed canonical numerals additionally allow intNeg(n) for n>0. The
 * outputs use the same representation, with zero always represented by false.
 * On-demand signed add/mul tables include operands -16 through 16 and survive
 * theory saves. Results are not restricted to that range. */
Theorem numeral_prove_signed_add(NumeralProver *,Symbol a,Symbol b);
Theorem numeral_prove_signed_mul(NumeralProver *,Symbol a,Symbol b);
Theorem numeral_prove_negate(NumeralProver *,Symbol); /* intNeg(n)=canonical -n */
Theorem numeral_prove_integer(NumeralProver *,Symbol n); /* True=integer(n) */
Theorem numeral_prove_to_int(NumeralProver *,Symbol n);  /* toInt(n)=n */
/* Exact order of canonical nonnegative numerals, without expanding their
 * potentially enormous radix powers or invoking the kernel. */
int numeral_compare(NumeralProver *,Symbol a,Symbol b);
/* Canonical bigger-smaller; useful as an addition witness for comparison. */
Symbol numeral_difference(NumeralProver *,Symbol bigger,Symbol smaller);
/* True = natural(n)(X,Y), derived by closure of natural addition/product. */
Theorem numeral_prove_natural(NumeralProver *,Symbol n);
/* True = not(intLess(n,0))(X,Y). */
Theorem numeral_prove_nonnegative(NumeralProver *,Symbol n);
/* For a<=b, prove True = not(intLess(b,a))(X,Y). */
Theorem numeral_prove_leq(NumeralProver *,Symbol a,Symbol b);
/* Exact equations intMin(a,b)=min(a,b), intMax(a,b)=max(a,b).
 * The output is one of the canonical operand symbols. */
Theorem numeral_prove_min(NumeralProver *,Symbol a,Symbol b);
Theorem numeral_prove_max(NumeralProver *,Symbol a,Symbol b);
/* For a<b, prove True = intLess(a,b)(X,Y). */
Theorem numeral_prove_less(NumeralProver *,Symbol a,Symbol b);
/* Additional multiplication preparation; addition-only users do not pay it. */
void numeral_prover_prepare_mul(NumeralProver *);
NumeralProofStats numeral_prover_stats(const NumeralProver *);
/* Diagnostic switch for both small caches; enabled by default.
 * General library recipes stay shared. */
void numeral_prover_cache_small(NumeralProver *,bool enabled);
/* Bounded sharing within each multiplication (up to 4096 facts), default on.
 * All these temporary reservations are released before returning. */
void numeral_prover_share_work(NumeralProver *,bool enabled);
void numeral_prover_end(NumeralProver *);
#endif
