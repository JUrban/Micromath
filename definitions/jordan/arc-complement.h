#ifndef MICROMATH_JORDAN_ARC_COMPLEMENT_H
#define MICROMATH_JORDAN_ARC_COMPLEMENT_H
#include "definitions/definition.h"
/* X=(set,(p,q)); Y=(polygon,(grid,(interior,exterior))). Both components
 * are retained, including boundedness. No abstract face/traversal conversion. */
Symbol require_grid_encloses_away(DefinitionState *);
/* X=(obstacle,(p,q)); Y=open connected avoiding set. */
Symbol require_open_avoiding_set(DefinitionState *);
/* X=(arc image,(p,q)); Y=((last index,family graph),grid).
 * The predicate includes filled coverage and the full nontrapping contract. */
Symbol require_arc_neighborhood_chain(DefinitionState *);
#endif
