#ifndef MICROMATH_FOUR_COLOR_MASK_LAWS_H
#define MICROMATH_FOUR_COLOR_MASK_LAWS_H
#include "definitions/definition.h"
/* Shared, ordinary finitary proofs in the compiler's native application
 * shape. Prepare after recording starts; the expected body is checked exactly. */
enum FourColorMaskLaw {
 FC_MASK_EMPTY, FC_MASK_ZERO, FC_MASK_ONE,
 FC_MASK_NORMAL_EMPTY, FC_MASK_NORMAL_CONS, FC_MASK_NORMAL_CONCAT,
 FC_MASK_HEAD_EMPTY, FC_MASK_HEAD_CONS, FC_MASK_TAIL_EMPTY, FC_MASK_TAIL_CONS,
 FC_MASK_APPEND_EMPTY, FC_MASK_APPEND_CONS, FC_MASK_PORTS_EMPTY, FC_MASK_PORTS_CONS
};
Theorem four_color_mask_native(DefinitionState *,unsigned kind,ThmBody expected);
#endif
