#ifndef MICROMATH_FOUR_COLOR_COUNTED_TRACE_H
#define MICROMATH_FOUR_COLOR_COUNTED_TRACE_H
#include "definitions/definition.h"
/* Shared semantic count preparation, independent of directions/tick lengths. */
Theorem four_color_xor_prefix_zero(DefinitionState *);
/* natural(X) -> prefix(succ(X),Y) = xor(let(0,Y),prefix(X,shift(Y))). */
Theorem four_color_xor_prefix_head(DefinitionState *);
Theorem four_color_trace_xor_empty(DefinitionState *);
Theorem four_color_trace_xor_cons(DefinitionState *);
Theorem four_color_trace_xor_closed(DefinitionState *); /* toColor(traceXor(X))=traceXor(X) */
Theorem four_color_active_count_empty(DefinitionState *);
Theorem four_color_active_count_cons(DefinitionState *);
Theorem four_color_count_zero_length(DefinitionState *);
Theorem four_color_count_zero_native(DefinitionState *,unsigned direction,unsigned xor_value,unsigned active_ticks,ThmBody expected);
Theorem four_color_count_zero_ticks(DefinitionState *);
Theorem four_color_trace_xor_normalized(DefinitionState *);
Theorem four_color_trace_support_cons(DefinitionState *);
Theorem four_color_count_cons_components(DefinitionState *);
Theorem four_color_count_fixed_heads(DefinitionState *);
Theorem four_color_count_positive(DefinitionState *);
Theorem four_color_count_positive_native(DefinitionState *,unsigned direction,unsigned xor_value,unsigned form,ThmBody expected);
Theorem four_color_count_positive_ticks(DefinitionState *);
#endif
