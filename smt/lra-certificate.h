#ifndef MICROMATH_LRA_CERTIFICATE_H
#define MICROMATH_LRA_CERTIFICATE_H
#include "lra-encoding.h"
#include <gmp.h>
/* Untrusted arithmetic planning only. These checks do not admit theorems;
 * every accepted conflict still has to be derived by the kernel prover. */
typedef struct {
  int literal;
  Symbol left,right; /* normalized orientation left <= right, or left < right */
  bool strict;
  mpz_t weight;      /* common denominators cleared, nonnegative integer */
} LraPremise;
typedef struct { mpz_t factor;size_t *members,count; } LraFactorGroup;
typedef struct {
  LraPremise *premises;size_t count,line;
  mpq_t constant; /* weighted sum of left-right, after all variables cancel */
  bool strict;
  LraFactorGroup *factor_groups;size_t factor_group_count;
  size_t *sum_order; /* Optional denominator grouping; clause literals stay ordered. */
} LraConflict;
typedef struct { LraConflict *conflicts;size_t count; } LraCertificate;
LraCertificate lra_certificate_read(FILE *,const char *path);
void lra_certificate_free(LraCertificate *);
/* All symbols retained by this conflict; numeric weights own GMP values. */
void lra_conflict_visit_symbols(const LraConflict *,SmtSymbolVisitor,void *context);
#endif
