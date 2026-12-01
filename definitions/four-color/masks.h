#ifndef MICROMATH_FOUR_COLOR_MASKS_H
#define MICROMATH_FOUR_COLOR_MASKS_H
#include "definitions/definition.h"
Symbol require_color_mask_valid(DefinitionState *);
Symbol require_color_code_head(DefinitionState *);
Symbol require_color_code_append(DefinitionState *);
Symbol require_color_mask_ports(DefinitionState *);
/* p1 iterated toNat(Y) times; reverse index natCard(toNat(X) \ succ(toNat(Y))). */
Symbol require_color_chord_rows_tail(DefinitionState *);
Symbol require_color_reverse_index(DefinitionState *);
/* Direction 1..3; palette fixes zero and permutes 1..3 (packed two-bit values).
 * Returns a unary operation on normalized mask lists. */
Symbol require_color_mask_program(DefinitionState *,unsigned direction,unsigned palette);
Symbol define_color_palette_program(DefinitionState *,unsigned palette);
/* Generic fold: X=mask, Y=(base,(zero-bit rows,one-bit rows)). The step fills
 * non-self continuations from Y; both builders are pure definitions. */
Symbol require_color_mask_program_core(DefinitionState *);
Symbol require_color_mask_program_step(DefinitionState *);
/* Binary trace/count-list predicate. Runtime=(length ticks,active-port ticks).
 * Direction 1..3; accumulated XOR 0..3. */
Symbol require_color_parameterized_count(DefinitionState *,unsigned,unsigned);
/* Shared semantic counter components. Prefix X counts indices in toNat(X);
 * Y binds the index. The trace fold runs over toList(X). */
Symbol require_color_xor_prefix(DefinitionState *);
Symbol require_color_trace_xor(DefinitionState *);
Symbol require_color_active_count(DefinitionState *); /* number of entries unequal to Y */
Symbol require_color_counted_trace(DefinitionState *);
#endif
