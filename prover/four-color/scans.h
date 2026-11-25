#ifndef MICROMATH_FOUR_COLOR_SCAN_PROVER_H
#define MICROMATH_FOUR_COLOR_SCAN_PROVER_H
#include "definitions/four-color/scans.h"
typedef struct FourColorScanProofs FourColorScanProofs;
typedef struct { uint64_t requests,hits,states,applications; } FourColorScanStats;
FourColorScanProofs *four_color_scan_proofs_begin(DefinitionState *,FourColorScans *);
/* The same checked compiler for other finite acyclic scans built from the
 * shared vocabulary. The definition DAG must predate proofs_begin. All these
 * laws, including normalization, are ordinary proofs with no extra axioms.
 * Returned handles are borrowed from the cache until proofs_end, including
 * the first request; they survive the caller resetting its scratch scope. */
Theorem four_color_scan_empty_law(FourColorScanProofs *,Symbol);
Theorem four_color_scan_cons_law(FourColorScanProofs *,Symbol,unsigned color);
Theorem four_color_scan_normalized_law(FourColorScanProofs *,Symbol);
/* Raw unary law, derived from normalization without changing node metadata. */
Theorem four_color_scan_unary_law(FourColorScanProofs *,Symbol);
/* Count wrappers check the expected result: value = state(0,0), or
 * successor = state(consColor,consColor). No new assumptions. */
Theorem four_color_count_empty(FourColorScanProofs *,unsigned);
Theorem four_color_count_cons(FourColorScanProofs *,unsigned,unsigned color);
/* True/False = eq(color[a],color[b]), shared finite ordinal table. */
Theorem four_color_scan_color_equal(FourColorScanProofs *,unsigned,unsigned);
FourColorScanStats four_color_scan_stats(const FourColorScanProofs *);
void four_color_scan_proofs_end(FourColorScanProofs *);
#endif
