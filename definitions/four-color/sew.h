#ifndef MICROMATH_FOUR_COLOR_SEW_H
#define MICROMATH_FOUR_COLOR_SEW_H

#include "definitions/definition.h"

/* Disk injection takes the disk map. The other operators take (map, boundary)
 * for the disk as X and for the remainder as Y. */
/* The side maps are valid, the boundaries have the required cycles, and the
 * normalized cycles have equal length. */
Symbol require_map_sew_boundary_data(DefinitionState *);
Symbol require_map_sew_disk_injection(DefinitionState *);
Symbol require_map_sew_remainder_injection(DefinitionState *);
Symbol require_map_sew_map(DefinitionState *);
Symbol require_map_sew_patch(DefinitionState *);

#endif
