#ifndef MICROMATH_FOUR_COLOR_MASK_PROGRAM_H
#define MICROMATH_FOUR_COLOR_MASK_PROGRAM_H
#include "definitions/definition.h"
/* Exact kernel equation maskProgram(0) = paletteProgram. Parameters have the
 * same direction/palette encoding as require_color_mask_program. */
Theorem four_color_mask_program_empty(DefinitionState *,unsigned,unsigned);
Theorem four_color_mask_program_empty_tables(DefinitionState *);
/* Conditional ordinal equations for the reverse index used by the builder. */
Theorem four_color_mask_index(DefinitionState *,const char *name);
Theorem four_color_mask_program_cons(DefinitionState *);
/* bit=0/1: compiled cons row; bit=2: empty mask. Checked native endpoints. */
Theorem four_color_mask_program_native(DefinitionState *,unsigned direction,unsigned palette,unsigned bit,ThmBody expected);
Theorem four_color_mask_program_bits(DefinitionState *);
Theorem four_color_mask_program_normalized(DefinitionState *);
Theorem four_color_mask_program_decomposition(DefinitionState *);
/* len(X)=0 -> core(tail(X),Y)=core(X,Y). */
Theorem four_color_mask_program_empty_tail(DefinitionState *);
/* Four rows of a compiled program, indexed in compiler order 1,2,3,0.
 * Shared preparation for emit/advance; not a per-concrete-mask evaluation. */
Theorem four_color_mask_program_row(DefinitionState *,unsigned direction,unsigned palette,unsigned row);
Theorem four_color_mask_program_rows(DefinitionState *);
Theorem four_color_mask_program_advance(DefinitionState *,unsigned direction,unsigned palette);
Theorem four_color_mask_program_advances(DefinitionState *);
Theorem four_color_mask_program_emit(DefinitionState *,unsigned direction,unsigned palette);
Theorem four_color_mask_program_emits(DefinitionState *);
Theorem four_color_mask_program_action(DefinitionState *,unsigned direction,unsigned palette);
Theorem four_color_mask_program_actions(DefinitionState *);
/* A fixed four-row template with Boolean self flags; only flag selections
 * are reduced, with the recursive child left folded. */
Theorem four_color_mask_step_rows(DefinitionState *,Symbol rows,Symbol child);
#endif
