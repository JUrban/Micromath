#ifndef MICROMATH_FOUR_COLOR_EXCLUSION_H
#define MICROMATH_FOUR_COLOR_EXCLUSION_H
#include "definitions/definition.h"
/* Existing GB_EXCLUDED statement: no minimal map admits an occurrence of
 * the map/ring encoded by structural data X. The identifier is unchanged. */
Symbol require_configuration_excluded(DefinitionState *);
/* Shared definition callback for the original guarded-bound registry. */
Symbol four_color_configuration_excluded_body(DefinitionState *);
#endif
