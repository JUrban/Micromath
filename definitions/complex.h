#ifndef MICROMATH_COMPLEX_DEFINITIONS_H
#define MICROMATH_COMPLEX_DEFINITIONS_H
#include "definition.h"
/* Requires at least one universe, including on metadata cache hits. */
/* cpxPair normalizes both coordinates with toReal and preserves the first
 * coordinate when the second is zero. */
Symbol require_complex_pair(DefinitionState *);
/* Internal raw coordinate decoder; meaningful only for nonreal complexes. */
Symbol require_complex_payload(DefinitionState *);
Symbol require_complex(DefinitionState *);
Symbol require_to_cpx(DefinitionState *);
/* Both projections return reals, and zero for objects outside complexes. */
Symbol require_complex_real_part(DefinitionState *);
Symbol require_complex_imag_part(DefinitionState *);
Symbol require_complex_set(DefinitionState *);
Symbol require_imaginary_unit(DefinitionState *);
Symbol require_complex_add(DefinitionState *);
Symbol require_complex_neg(DefinitionState *);
Symbol require_complex_sub(DefinitionState *);
Symbol require_complex_mul(DefinitionState *);
Symbol require_complex_conj(DefinitionState *);
Symbol require_complex_norm_squared(DefinitionState *);
Symbol require_complex_inv(DefinitionState *);
Symbol require_complex_div(DefinitionState *);
const DefinitionChallenge *complex_challenges(size_t *);
const DefinitionChallenge *complex_challenge(const char *);
#endif
