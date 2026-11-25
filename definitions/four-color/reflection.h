#ifndef MICROMATH_FOUR_COLOR_REFLECTION_H
#define MICROMATH_FOUR_COLOR_REFLECTION_H
#include "structure.h"
/* Input X=(original structural data, reflected structural data).
 * Only the four fields used by configurationExcluded are inspected. Auxiliary
 * witnesses, vertex labels and contraction lists are deliberately irrelevant.
 * The check verifies finite permutations and ring reversal, not reducibility. */
enum { RF_DART_ROW=SC_OPS,RF_DART_ALL,RF_RING_ROW,RF_RING_ALL,
       RF_CHECK,RF_CONCLUSION,RF_OPS };
Symbol four_color_reflection_require(DefinitionState*,unsigned);
const char *four_color_reflection_name(unsigned);
bool four_color_reflection_fold(unsigned,unsigned*,unsigned*);
#endif
