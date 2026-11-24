#ifndef MICROMATH_JORDAN_NETWORK_H
#define MICROMATH_JORDAN_NETWORK_H
#include "definitions/definition.h"
/* Shared term layout, not proof evidence. Nine edges retain (row,column)
 * labels. Spokes are numbered by twice the edge plus its endpoint side. */
typedef struct {
  Symbol vertices, original, radius, fans, env;
  Symbol point[6], box[6], open[6], geometry[6], fan[6];
  Symbol curve[9], local[9], trim[9], trace[9], contact[18];
  Symbol arm[18], connector[18], prefix[18], port[18], spoke[18];
  Symbol prefix_trace[18], connector_trace[18], spoke_trace[18], middle[9],
      index[9];
} JordanNetworkTerms;
void jordan_network_terms(DefinitionState *, Symbol vertices, Symbol original,
                          Symbol radius, Symbol fans, JordanNetworkTerms *);
Symbol require_k33_fan_assignment(DefinitionState *);
Symbol require_k33_network_family(DefinitionState *);
Symbol require_k33_straight_network(DefinitionState *);
#endif
