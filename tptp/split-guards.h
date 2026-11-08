#ifndef MICROMATH_TPTP_SPLIT_GUARDS_H
#define MICROMATH_TPTP_SPLIT_GUARDS_H
#include "prover/logic/meet.h"

typedef struct SplitGuards SplitGuards;
typedef struct SplitGuard SplitGuard;
/* Closed activation literals only. All independence and projection facts are
 * proved by kernel rules; interning is only a proof-generation cache. */
SplitGuards *split_guards_begin(Symbol base, Theorem independent_x);
/* Change the base condition while sharing unconditional independence laws.
 * The parent must outlive this scope. */
SplitGuards *split_guards_with_base(SplitGuards *parent, Symbol base);
void split_guards_end(SplitGuards *);
SplitGuard *split_guard_intern(SplitGuards *, const Symbol *, size_t);
Symbol split_guard_value(const SplitGuard *);
Theorem split_guard_mask(const SplitGuard *);
Theorem split_guard_base(const SplitGuard *);
size_t split_guard_size(const SplitGuard *);
Symbol split_guard_literal(const SplitGuard *, size_t);
Theorem split_guard_member(const SplitGuard *, size_t);
/* Zero means that the target is not a syntactic subset of the source. */
Theorem split_guard_inclusion(SplitGuards *, SplitGuard *from, SplitGuard *to);
/* Facts prove G<=base and G<=each sorted member of the requested guard. */
Theorem split_guard_conjoin(const SplitGuard *, Theorem base, const Theorem *);
/* M=M(arguments,Y), using cached independence, without visiting M's body. */
Theorem split_guard_instance(const SplitGuard *, Symbol arguments);
typedef struct { size_t sets, intern_hits, inclusions, inclusion_hits; } SplitGuardStats;
SplitGuardStats split_guards_stats(const SplitGuards *);
#endif
