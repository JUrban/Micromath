#ifndef MICROMATH_FOUR_COLOR_SPOKE_H
#define MICROMATH_FOUR_COLOR_SPOKE_H

#include "definitions/definition.h"

/* The first argument packs (carrier, permutation). */
Symbol require_orbit_cycle_predecessor(DefinitionState *);
Symbol require_orbit_cycle_word(DefinitionState *);
Symbol require_map_face_cycle(DefinitionState *);
Symbol require_map_spoke(DefinitionState *);
Symbol require_map_spoke_ring(DefinitionState *);
/* X is the map and Y packs the two face representatives. */
Symbol require_map_common_neighbor_classes(DefinitionState *);

#endif
