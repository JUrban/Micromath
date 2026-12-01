#ifndef MICROMATH_FOUR_COLOR_PART_FIT_PROOF_H
#define MICROMATH_FOUR_COLOR_PART_FIT_PROOF_H
#include "definitions/definition.h"
bool four_color_semantic_cover_available(const char *);
bool four_color_part_meet_read_available(const char *);
bool four_color_part_mask_read_available(const char *);
Theorem four_color_part_fit_theorem(DefinitionState *,const char *,Symbol);
Theorem four_color_padded_at_normal(DefinitionState *,Symbol list,Symbol index);
Theorem four_color_raw_at_normal(DefinitionState *,Symbol list,Symbol index);
#endif
