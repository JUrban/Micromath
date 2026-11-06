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
typedef struct {
  LraPremise *premises;size_t count,line;
  mpq_t constant; /* weighted sum of left-right, after all variables cancel */
  bool strict;
} LraConflict;
typedef struct { LraConflict *conflicts;size_t count; } LraCertificate;
LraCertificate lra_certificate_read(FILE *,const char *path);
void lra_certificate_free(LraCertificate *);
#endif
