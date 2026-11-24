#include "internal.h"
/* X=(connected middle,open ambient), Y=(first point,last point). */
static Symbol connected_subset_rectilinear_joined(DefinitionState *s) {
  Operations o = operations(s);
  Symbol open = require_plane_open(s), connected = require_plane_connected(s);
  return E(IMP(
      AND(U(open, V1),
          AND(U(connected, V0),
              AND(SUBSET(V0, V1), AND(IN(P0(R(Y)), V0), IN(P1(R(Y)), V0))))),
      A(require_rectilinear_joined(s), R(Y), V1)));
}
JORDAN_LAW("connected-subset-rectilinear-joined",
           "Two points of a connected subset of an open set admit a "
           "rectilinear walk in that open set",
           connected_subset_rectilinear_joined);
/* X=(outward left spoke,outward right spoke), Y=(middle,ambient). */
static Symbol protected_rectilinear_joining(DefinitionState *s) {
  Operations o = operations(s);
  Symbol valid = require_rectilinear_walk(s), start = require_walk_start(s),
         end = require_walk_end(s), trace = require_walk_trace(s),
         join = definition_symbol(s, "set.Union2");
  const DefinitionExpr *m = P0(R(Y)), *u = P1(R(Y));
  const DefinitionExpr *given = AND(
      AND(U(valid, V0), U(valid, V1)),
      AND(U(require_plane_open(s), u),
          AND(U(require_plane_connected(s), m),
              AND(SUBSET(m, u), AND(IN(U(end, V0), m), IN(U(end, V1), m))))));
  const DefinitionExpr *cover = A(join, U(trace, V0), A(join, u, U(trace, V1)));
  return E(IMP(given, EA(A(require_walk_in(s), B, L(cover)),
                         AND(EQ(U(start, B), L(U(start, V0))),
                             EQ(U(end, B), L(U(start, V1)))))));
}
JORDAN_LAW("protected-rectilinear-joining",
           "Join two outward spokes through a connected middle in an open "
           "corridor, preserving endpoints and trace containment",
           protected_rectilinear_joining);
