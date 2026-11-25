#ifndef MICROMATH_FOUR_COLOR_EXPERIMENT_BIT_PATH_LAWS_H
#define MICROMATH_FOUR_COLOR_EXPERIMENT_BIT_PATH_LAWS_H
#include "../bit-path.h"
#include "diagram-certificate.h"
namespace fourcolor {
// Isolated global mathematical prefix; call before reading any instance.
BitPathLemmas declare_bit_path_laws(DefinitionState*,DiagramAdmission);
}
#endif
