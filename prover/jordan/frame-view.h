#ifndef MICROMATH_JORDAN_FRAME_VIEW_H
#define MICROMATH_JORDAN_FRAME_VIEW_H
#include "prover/topology/internal.h"

/* A single checked choice of nested enclosures and finite padded grid.
 * Fields and theorem slots have the caller's scratch lifetime. Prepare named
 * prerequisites before opening consumer fold scopes. Both geometric contracts
 * use this SAME grid and outer frame, despite their different tuple layouts. */
typedef struct {
  Symbol walk,grid,inner,outer,trace,inside,outside;
  Theorem frame,polygon,enclosed,nested,strictly_enclosed;
} PolygonFrameView;
void topology_polygon_frame_prepare(void);
PolygonFrameView topology_polygon_frame_view(Symbol walk,Symbol oldGrid,Theorem polygon);
Theorem topology_polygon_frame_pair_premise(const PolygonFrameView *);
Theorem topology_polygon_frame_reachability_premise(const PolygonFrameView *);
#endif
