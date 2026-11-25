#ifndef MICROMATH_FOUR_COLOR_OBSERVATIONS_H
#define MICROMATH_FOUR_COLOR_OBSERVATIONS_H
#include "scans.h"
/* A finite weighted scan, factored as predicate(X) && Y. Weights must be
 * substitution-independent for the transition proofs (not for definitions).
 * Terminal states accept just the empty list, or reject every list. */
typedef struct { Symbol predicate,symbol,weight,next[3]; bool terminal,accept; } FourColorObservation;
FourColorObservation four_color_observation_terminal(DefinitionState *,FourColorScans *,bool accept);
FourColorObservation four_color_observation_step(DefinitionState *,FourColorScans *,Symbol weight,const FourColorObservation children[3]);
#endif
