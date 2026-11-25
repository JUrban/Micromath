#ifndef MICROMATH_FOUR_COLOR_ORDER_INTERNAL_H
#define MICROMATH_FOUR_COLOR_ORDER_INTERNAL_H
#include "definitions/definition.h"
/* Ordinary, retained rules; witness-specific applications remain scratch. */
Theorem four_color_natural_order_rule(DefinitionState *,Symbol less,Symbol argument,bool transitive);
Theorem four_color_bit_irreflexive(DefinitionState *,Symbol value);
/* Both component transitivity implications retain the same explicit guard. */
Theorem four_color_lex_transitive(Symbol first,Symbol second,Symbol a,Symbol b,Symbol c,
                                Theorem first_trans,Theorem second_trans);
#endif
