#include "internal.h"

/* X=(region, base point), Y=ambient. */
static Symbol open_region_path_component(DefinitionState *s) {
  Operations o = operations(s);
  Symbol open = require_plane_open(s), connected = require_plane_connected(s),
         closure = require_plane_closure(s), inter = require_intersection(s),
         component = require_path_component(s);
  return E(IMP(AND(U(open, R(Y)),
                   AND(U(open, V0), AND(U(connected, V0),
                       AND(SUBSET(V0, R(Y)), AND(IN(V1, V0),
                           SUBSET(A(inter, U(closure, V0), R(Y)), V0)))))),
               EQ(A(component, V1, R(Y)), V0)));
}
JORDAN_LAW("open-region-path-component",
           "A nonempty connected open subset containing its relative closure is the component of each of its points",
           open_region_path_component);

/* X is the base point, Y is the open ambient set. */
static Symbol path_component_relative_closure(DefinitionState *s) {
  Operations o = operations(s);
  Symbol open = require_plane_open(s), closure = require_plane_closure(s),
         inter = require_intersection(s), component = require_path_component(s);
  const DefinitionExpr *region = A(component, R(X), R(Y));
  return E(IMP(AND(U(open, R(Y)), IN(R(X), R(Y))),
               SUBSET(A(inter, U(closure, region), R(Y)), region)));
}
JORDAN_LAW("path-component-relative-closure",
           "The closure of a path component of an open set adds no points within the ambient set",
           path_component_relative_closure);
