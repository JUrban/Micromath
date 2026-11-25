#ifndef MICROMATH_FOUR_COLOR_OBSERVATION_PROVER_H
#define MICROMATH_FOUR_COLOR_OBSERVATION_PROVER_H
#include "definitions/four-color/observations.h"
#include "scans.h"
typedef struct FourColorObservationProofs FourColorObservationProofs;
FourColorObservationProofs *four_color_observation_proofs_begin(FourColorScans *,FourColorScanProofs *);
/* Borrowed cached raw laws, including on first request. Weight constancy is
 * checked by kernel substitution. No semantic observer assumption is used.
 * mode 0: result = state(False,Y); mode 1..4:
 * weight && next = state(consColor(X,X),Y), or False for invalid input.
 * mode 5: state = state(toList,Y); never normalizes the accumulator. */
Theorem four_color_observation_law(FourColorObservationProofs *,FourColorObservation,unsigned mode);
void four_color_observation_proofs_end(FourColorObservationProofs *);
#endif
