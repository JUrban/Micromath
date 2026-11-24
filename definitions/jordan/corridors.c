#include "internal.h"
#include "corridors.h"
#include "metric-family.h"

static Symbol metric_tube(DefinitionState *s) {
  Operations o = operations(s);
  return E(A(definition_symbol(s, "set.Iunion"), R(X),
             A(require_plane_ball(s), B, L(R(Y)))));
}
GET(require_metric_tube, "metricTubeC", 2, metric_tube)
static Symbol compact_disjoint_pair(DefinitionState *s) {
  Operations o = operations(s);
  Symbol compact = require_plane_compact(s);
  return E(AND(
      U(compact, V0),
      AND(U(compact, V1), A(definition_symbol(s, "set.Disjoint"), V0, V1))));
}
GET(require_compact_disjoint_pair, "compactDisjointPairC", 1,
    compact_disjoint_pair)
static Symbol metric_corridor_pair(DefinitionState *s) {
  Operations o = operations(s);
  Symbol tube = require_metric_tube(s), open = require_plane_open(s);
  const DefinitionExpr *a = A(tube, V0, R(Y)), *b = A(tube, V1, R(Y));
  return E(AND(AND(U(open, a), SUBSET(V0, a)),
               AND(AND(U(open, b), SUBSET(V1, b)),
                   A(definition_symbol(s, "set.Disjoint"), a, b))));
}
GET(require_metric_corridor_pair, "metricCorridorPairC", 2,
    metric_corridor_pair)
static Symbol metric_tube_open(DefinitionState *s) {
  return E(U(require_plane_open(s), R(require_metric_tube(s))));
}
JORDAN_LAW("metric-tube-open",
           "The union of radius-r balls around any set is open",
           metric_tube_open);
static Symbol metric_tube_contains(DefinitionState *s) {
  Operations o = operations(s);
  return E(IMP(AND(SUBSET(R(X), R(require_complex_set(s))),
                   A(require_real_less(s), ZERO, R(Y))),
               SUBSET(R(X), R(require_metric_tube(s)))));
}
JORDAN_LAW("metric-tube-contains",
           "A positive metric tube contains its complex source set",
           metric_tube_contains);
static Symbol metric_tube_near(DefinitionState *s) {
  Operations o = operations(s);
  return E(
      A(require_metric_near(s), R(require_metric_tube(s)), PAIR(R(X), R(Y))));
}
JORDAN_LAW(
    "metric-tube-near",
    "Every point of a metric tube lies within its radius of a source point",
    metric_tube_near);
static Symbol finite_compact_corridors(DefinitionState *s) {
  Operations o = operations(s);
  const DefinitionExpr *given =
      AND(U(require_finite(s), R(X)),
          AI(IN(B, L(R(X))), U(require_compact_disjoint_pair(s), B)));
  return E(IMP(
      given,
      EA(AND(U(require_real(s), B), A(require_real_less(s), ZERO, B)),
         AI(IN(B, L(L(R(X)))), A(require_metric_corridor_pair(s), B, L(B))))));
}
JORDAN_LAW("finite-compact-corridors",
           "A finite collection of disjoint compact-set pairs has simultaneous "
           "open containing tubes of one positive radius",
           finite_compact_corridors);
