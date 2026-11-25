#ifndef MICROMATH_FOUR_COLOR_COMPATIBILITY_PROVER_H
#define MICROMATH_FOUR_COLOR_COMPATIBILITY_PROVER_H
#include "definitions/four-color/compatibility.h"
#include "scans.h"
/* Borrowed cached laws from the shared scan compiler. No new preparation,
 * assumptions or per-graph theorem cache. Define all states before begin. */
Theorem four_color_compatibility_empty(FourColorScanProofs *,FourColorCompatibilities *,unsigned);
Theorem four_color_compatibility_cons(FourColorScanProofs *,FourColorCompatibilities *,unsigned,unsigned);
Theorem four_color_compatibility_normalized(FourColorScanProofs *,FourColorCompatibilities *,unsigned);
#endif
