#ifndef MICROMATH_FOUR_COLOR_SEMANTIC_INPUT_PROOFS_H
#define MICROMATH_FOUR_COLOR_SEMANTIC_INPUT_PROOFS_H
#include "definitions/four-color/diagram-input.h"
#include "experiment/structure-proof.h"
#include "palette-compiler.h"
namespace fourcolor {
struct SemanticInputStats {
 uint64_t preparation=0,onehot=0,edges=0,palette_preparation=0,palette=0,assembly=0;
 PaletteCompilationStats palette_compilation;
};
/* Call after structure_prove, with semantic and palette queries enabled.
 * Returns a scratch theorem True = Impl(And(graphContractColoring(actual
 * graph,actual contracts,colors),paletteNormal(actual order,colors)),proper).
 * The target must be the exact base CNF from DiagramInput::from_bits on the
 * rounded colorLow/colorHigh observations of this coloring's vertex values.
 * Every clause and the final conjunction are checked against the target;
 * no semantic/Boolean node correspondence is assumed. */
Theorem compile_semantic_input(DefinitionState*,StructureProof*,Symbol colors,
                              const DiagramInputBody&,SemanticInputStats* = nullptr);
}
#endif
