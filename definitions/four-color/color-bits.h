#ifndef MICROMATH_FOUR_COLOR_COLOR_BITS_H
#define MICROMATH_FOUR_COLOR_COLOR_BITS_H
#include "definitions/definition.h"
Symbol four_color_digit(DefinitionState *,unsigned);
Symbol require_color_low(DefinitionState *);
Symbol require_color_high(DefinitionState *);
/* Decode arbitrary Boolean inputs through rounded ite selection. */
Symbol require_color_from_bits(DefinitionState *);
/* Exactly the signed bit conjunction used by DiagramInput::from_bits. */
Symbol four_color_atom(DefinitionState *,Symbol value,unsigned color);
#endif
