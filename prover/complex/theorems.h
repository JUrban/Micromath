#ifndef MICROMATH_COMPLEX_THEOREMS_H
#define MICROMATH_COMPLEX_THEOREMS_H
#include "definitions/complex.h"
bool complex_proof_available(const DefinitionChallenge *);
Theorem require_complex_theorem(DefinitionState *,const DefinitionChallenge *);
/* Coordinate interface for topology and other clients; exact kernel equations. */
Theorem complex_equation(DefinitionState *,const char *,Symbol,Symbol);
/* realPart/imagPart(toCpx(x)) = realPart/imagPart(x). */
Theorem complex_projection_normalized(DefinitionState *,bool imaginary,Symbol);
Theorem complex_coordinate_normalized(DefinitionState *,bool imaginary,Symbol);
Theorem complex_operation_coordinate(DefinitionState *,Symbol operation,bool imaginary,Symbol,Symbol);
Theorem complex_truth(DefinitionState *,const char *,Symbol,Symbol);
Theorem complex_pair_input_normalized(DefinitionState *,Symbol,Symbol,bool second);
#endif
