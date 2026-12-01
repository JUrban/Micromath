#ifndef MICROMATH_FOUR_COLOR_WALKUP_PROOF_H
#define MICROMATH_FOUR_COLOR_WALKUP_PROOF_H
#include "internal.h"

/* Read the chosen object value of a conditional using the supplied guard. */
Theorem four_color_walkup_choose(Symbol test,Symbol yes,Symbol no,bool first,Theorem condition);
/* Transport a natural orbit-family count through equal carriers and permutations. */
Theorem four_color_orbit_count_transport(DefinitionState *,Theorem carrier,Theorem permutation);
/* Exact raw tuple after one or two cyclic permutations. */
Theorem four_color_cycle_definition(DefinitionState *,Symbol map,unsigned steps);
/* One bound pair (x,y), asserting node(x)=y in the normalized map. */
Symbol four_color_node_link_body(DefinitionState *,Symbol map);
/* One bound pair (source,target), asserting clink in the normalized map. */
Symbol four_color_clink_body(DefinitionState *,Symbol map);

#endif
