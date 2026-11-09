#ifndef MICROMATH_TPTP_PROOF_FORMS_H
#define MICROMATH_TPTP_PROOF_FORMS_H
#include "ir.h"
/* Elaborate partial rule applications and proof-valued continuations to
 * the replayer's fast lambda forms. Pure syntax: introduces no kernel facts.
 * Run before building any caches indexed by the IR's node count. */
void tptp_proof_forms(Ir *, unsigned depth_limit);
#endif
