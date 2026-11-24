#ifndef MICROMATH_JORDAN_ANNULUS_H
#define MICROMATH_JORDAN_ANNULUS_H
#include "definitions/definition.h"
Symbol require_plane_similarity(DefinitionState *);
Symbol require_annulus_radius(DefinitionState *);
Symbol require_annulus_connector(DefinitionState *);
Symbol require_annulus_connector_valid(DefinitionState *);
/* Pointwise scale/translation: X=(center, real-valued curve), Y=curve. */
Symbol require_scaled_curve(DefinitionState *);

#endif
