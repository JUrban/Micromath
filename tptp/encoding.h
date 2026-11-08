#ifndef TPTP_ENCODING_H
#define TPTP_ENCODING_H
#include "problem.h"
#include "theorem-dump.h"

/* Append only fresh definitions, select the challenge role, and retain stable
 * tptp.* identifiers for the later proof translator. Requires quantifiers. */
void tptp_encode(TpProblem *, TheoremMetadata *);
#endif
