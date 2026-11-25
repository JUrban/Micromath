#ifndef MICROMATH_FOUR_COLOR_EXPERIMENT_BOUNDARY_INPUT_LAWS_H
#define MICROMATH_FOUR_COLOR_EXPERIMENT_BOUNDARY_INPUT_LAWS_H
#include "../boundary-input.h"
#include "diagram-certificate.h"
namespace fourcolor {
// Three fixed list/semantic interfaces; use existing path laws when available.
BoundaryLemmas declare_boundary_input_laws(DefinitionState*,BitPathLemmas,DiagramAdmission);
}
#endif
