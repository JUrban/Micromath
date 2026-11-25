#ifndef MICROMATH_FOUR_COLOR_PALETTE_COMPILER_H
#define MICROMATH_FOUR_COLOR_PALETTE_COMPILER_H
#include "experiment/structure-proof.h"
#include <cstdint>
#include <memory>
#include <vector>
namespace fourcolor {
/* These are subcounts of applications(), not additional costs. Preparation
 * derives free-order/free-coloring prefixes; applications supplies graph reads.
 * At most three prefixes per supported vertex count survive in a shared run. */
struct PaletteCompilationStats {
 uint64_t preparation=0,applications=0,builds=0,shared_hits=0,instances=0;
};
/* Exact lex-leader clauses, under paletteNormal(actualOrder,colors).
 * Interval/table facts and prepared templates are owned by this compiler;
 * returned handles are borrowed until destruction. */
class PaletteCompiler {
 struct Impl;std::unique_ptr<Impl> p;
public:
 PaletteCompiler(DefinitionState*,StructureProof*,Symbol colors);
 ~PaletteCompiler();
 const std::vector<Theorem>& clauses() const;
 uint64_t preparation() const;
 uint64_t applications() const;
 PaletteCompilationStats compilation() const;
};
}
#endif
