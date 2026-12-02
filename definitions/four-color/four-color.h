#ifndef MICROMATH_FOUR_COLOR_DEFINITIONS_H
#define MICROMATH_FOUR_COLOR_DEFINITIONS_H
#include "definitions/graphs.h"
/* X=(V,E), Y=(positions,curves); curves are indexed by unordered edges.
 * Both functions have exact domains. Only incident endpoints may meet. */
Symbol require_plane_graph_embedding(DefinitionState *);
Symbol require_planar_graph(DefinitionState *);
Symbol require_finite_planar_graph(DefinitionState *);
const DefinitionChallenge *four_color_challenges(size_t *);
const DefinitionChallenge *four_color_challenge(const char *);
/* Exact definitions-only inventory from the ordinary one-universe base. */
bool four_color_audit_one_universe_challenge(FILE *,const DefinitionChallenge *);
#endif
