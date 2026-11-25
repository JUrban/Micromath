#ifndef MICROMATH_PROVER_FOUR_COLOR_DIAGRAM_INPUT_H
#define MICROMATH_PROVER_FOUR_COLOR_DIAGRAM_INPUT_H
#include "definitions/four-color/diagram-input.h"
namespace fourcolor {
struct DiagramSelectionCost { uint64_t preparation=0,evaluation=0,closure=0; };
// Native pointwise evaluation of the exact compiled binder program. Global
// context laws are prepared once; the body is processed as a shared DAG.
// Returns let(root,predicate) = expected(X,Y), checking the endpoint exactly.
Theorem diagram_input_evaluate(DefinitionState*,const DiagramInput&,Symbol root,
                               Symbol expected,DiagramSelectionCost* = nullptr);
// The input must be the checked equation False = input.bad(X,Y), at the
// actual chosen witness. Returns True = !exists(input.predicate)(X,Y).
// Scratch lifetime. No admissions; the one semantic context law is derived
// from ordinary definitions and cached by the normal FOL infrastructure.
Theorem diagram_input_refute(DefinitionState*,const DiagramInput&,Theorem,
                             DiagramSelectionCost* = nullptr);
}
#endif
