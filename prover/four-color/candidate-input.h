#ifndef MICROMATH_FOUR_COLOR_CANDIDATE_INPUT_H
#define MICROMATH_FOUR_COLOR_CANDIDATE_INPUT_H
#include "semantic-input.h"
#include "boundary-input.h"
namespace fourcolor {
/* Cached global roundedness, independent of graph shape. */
Theorem candidate_rounding(Symbol candidate,Symbol args,Symbol colors);
struct CandidateInputCost {
 SemanticInputStats clauses;
 uint64_t boundary=0,context=0,packing=0,closure=0;
};
/* True = Impl(diagramColorCandidate((code,(contracts,order)),colors),
 *             exists(input.predicate)).
 * The witness is the balanced tuple of the arbitrary coloring's rounded
 * low/high observations. No bit/descriptor correspondence is assumed. */
Theorem compile_candidate_input(DefinitionState*,StructureProof*,ExtensionCode&,
 const DiagramInput&,Symbol colors,BoundaryLemmas,CandidateInputCost* = nullptr);
}
#endif
