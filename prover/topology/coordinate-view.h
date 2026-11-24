#ifndef MICROMATH_COORDINATE_VIEW_H
#define MICROMATH_COORDINATE_VIEW_H
#include "prover/logic/fol.h"

/* Local, lazy proof views. They own no reserved slots: create and discard them
 * inside ONE scratch lifetime; do not reset scratch while a view is live.
 * Cached intermediate conjunctions share extraction work. Constructors do no fact extraction; getters check the supplied fact against its stated operands.
 * Used after the topology loader's usual algebra preparation (real-normalize-valid).
 * The current topology_state must stay unchanged throughout the view's lifetime. */
typedef enum { COORDINATE_LOWER, COORDINATE_UPPER } CoordinateEndpoint;
typedef struct {
  Symbol span, coordinates;
  Theorem fact, parts[16];
} NextCoordinateView;
NextCoordinateView topology_next_coordinate_view(Symbol span, Symbol coordinates, Theorem);
Theorem topology_next_real(NextCoordinateView *, CoordinateEndpoint);
Theorem topology_next_member(NextCoordinateView *, CoordinateEndpoint);
Theorem topology_next_strict(NextCoordinateView *);
Theorem topology_next_no_intermediate(NextCoordinateView *);

typedef struct {
  Symbol walk, coordinates, length, graph;
  Theorem fact, parts[16], natural, start, end, adjacent;
} CoordinateWalkView;
CoordinateWalkView topology_coordinate_walk_view(Symbol walk, Symbol coordinates, Theorem);
Theorem topology_coordinate_walk_natural(CoordinateWalkView *);
/* graphApply(graph,0)=walkStart(walk), graphApply(graph,length)=walkEnd(walk).
 * The second getter uses the natural-length fact once to remove toNat. */
Theorem topology_coordinate_walk_start_value(CoordinateWalkView *);
Theorem topology_coordinate_walk_end_value(CoordinateWalkView *);
Theorem topology_coordinate_walk_adjacencies(CoordinateWalkView *);
/* Given h => i in length, return h => nextCoordinate((F(i),F(natSucc(i))),H).
 * Explicitly weakens the view's universal fact to h; no implicit guard equality. */
Theorem topology_coordinate_walk_adjacent(CoordinateWalkView *, Symbol i, Theorem member);
#endif
