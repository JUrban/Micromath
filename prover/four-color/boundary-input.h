#ifndef MICROMATH_FOUR_COLOR_BOUNDARY_INPUT_PROOFS_H
#define MICROMATH_FOUR_COLOR_BOUNDARY_INPUT_PROOFS_H
#include "bit-path.h"
namespace fourcolor {
// Borrowed fixed library laws; all must outlive the compiler.
struct BoundaryLemmas {BitPathLemmas paths;Theorem empty,cons,transport;};
struct BoundaryInputProof {
 Symbol bits;
 Theorem agreement; // True = boundaryColorCheck(groups,(colors,bits))
 Theorem bad; // diagramCodeBad(code,bits) = semanticBoundaryBad(code,colors)
 uint64_t preparation=0,rows=0,assembly=0;
 BitPathCost paths;
};
class BoundaryInputCompiler {
 struct Impl;std::unique_ptr<Impl> p;
public:
 BoundaryInputCompiler(DefinitionState*,BoundaryLemmas);
 ~BoundaryInputCompiler();
 // Results are caller scratch. Codes use the actual cons-list group format;
 // every concrete descriptor read is proved, never assumed from host layout.
 BoundaryInputProof compile(Symbol code,Symbol colors);
};
}
#endif
