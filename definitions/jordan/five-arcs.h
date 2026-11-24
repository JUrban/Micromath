#ifndef MICROMATH_JORDAN_FIVE_ARCS_H
#define MICROMATH_JORDAN_FIVE_ARCS_H
#include "definitions/definition.h"
/* X=(Q,(D,J)), Y=joining arc, directed from D to J. */
Symbol require_crosscut_join(DefinitionState *);
/* X=(Q,extrema), Y=(two-crosscut data, joining arc).
 * The previous data are ((A,B),(J,D)); the new arc goes from D to J. */
Symbol require_five_arcs(DefinitionState *);
#endif
