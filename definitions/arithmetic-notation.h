#ifndef MICROMATH_ARITHMETIC_NOTATION_H
#define MICROMATH_ARITHMETIC_NOTATION_H
#include "theorem-dump.h"
/* Presentation only: assign operators to the selected arithmetic layer,
 * removing arithmetic infixes inherited from other layers. */
void definition_real_notation(TheoremMetadata *);
void definition_complex_notation(TheoremMetadata *);
/* Assign each available binary arithmetic operator its domain suffix. */
void definition_typed_arithmetic_notation(TheoremMetadata *);
#endif
