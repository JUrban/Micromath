#ifndef MICROMATH_FOUR_COLOR_OCCURRENCE_PROOF_H
#define MICROMATH_FOUR_COLOR_OCCURRENCE_PROOF_H
#include "experiment/structure-proof.h"
namespace fourcolor {
struct OccurrenceClosureCost {uint64_t preparation=0,instantiation=0,closure=0;};
/* All results have scratch lifetime. The caller supplies a fixed mathematical
 * transport theorem; this module creates no assumptions. */
Theorem occurrence_candidate(DefinitionState*,StructureProof*,Theorem transport);
/* Consume the kernel-universal !Candidate(actualArgs,Y) theorem, and the
 * occurrence implication above, concluding configurationExcluded(source). */
Theorem occurrence_exclude(DefinitionState*,Theorem occurrence,Theorem no_candidate,OccurrenceClosureCost* = nullptr);
}
#endif
