#include "definitions/jordan/edge-sets.h"
#include "definitions/jordan/edge-traversal.h"
#include "definitions/jordan/two-connected.h"
#include "internal.h"

/* Ordered corners ((a,b),(c,d)); the closing side is implicit. */
static Symbol four_corner_walk(DefinitionState *s) {
  Operations o = operations(s);
  Symbol zero = require_zero_walk(s), append = require_append_walk(s);
  return E(
      A(append, A(append, A(append, U(zero, P0(V0)), P1(V0)), P0(V1)), P1(V1)));
}
GET(require_four_corner_walk, "fourCornerWalkC", 1, four_corner_walk)
static Symbol four_edge_grid_polygon(DefinitionState *s) {
  Operations o = operations(s);
  Symbol edge = require_grid_edge(s), polygon = require_grid_polygon(s),
         walk = require_four_corner_walk(s);
  const DefinitionExpr *a = P0(V0), *b = P1(V0), *c = P0(V1), *d = P1(V1);
  const DefinitionExpr *sides =
      AND(A(edge, PAIR(a, b), R(Y)),
          AND(A(edge, PAIR(b, c), R(Y)),
              AND(A(edge, PAIR(c, d), R(Y)), A(edge, PAIR(d, a), R(Y)))));
  return E(IMP(AND(sides, AND(NOT(EQ(a, c)), NOT(EQ(b, d)))),
               A(polygon, U(walk, R(X)), R(Y))));
}
JORDAN_LAW("four-edge-grid-polygon",
           "Four grid edges with distinct opposite corners form an explicit "
           "simple polygon",
           four_edge_grid_polygon);

/* A cell is ((left,right),(bottom,top)). Counterclockwise order. */
static Symbol cell_boundary_walk(DefinitionState *s) {
  Operations o = operations(s);
  Symbol pair = require_complex_pair(s), walk = require_four_corner_walk(s);
  const DefinitionExpr *a = P0(V0), *b = P1(V0), *c = P0(V1), *d = P1(V1);
  return E(U(walk, PAIR(PAIR(A(pair, a, c), A(pair, b, c)),
                        PAIR(A(pair, b, d), A(pair, a, d)))));
}
GET(require_cell_boundary_walk, "cellBoundaryWalkC", 1, cell_boundary_walk)
static Symbol cell_edge_family(DefinitionState *s) {
  Operations o = operations(s);
  Symbol walk = require_cell_boundary_walk(s),
         edges = require_polygon_edge_set(s);
  return E(U(edges, U(walk, R(X))));
}
GET(require_cell_edge_family, "cellEdgeFamilyC", 1, cell_edge_family)
static Symbol grid_cell_boundary_polygon(DefinitionState *s) {
  Operations o = operations(s);
  Symbol cell = require_grid_cell(s), walk = require_cell_boundary_walk(s),
         polygon = require_grid_polygon(s);
  return E(IMP(R(cell), A(polygon, U(walk, R(X)), R(Y))));
}
JORDAN_LAW("grid-cell-boundary-polygon",
           "The four sides of a grid cell form a grid polygon",
           grid_cell_boundary_polygon);
static Symbol grid_cell_boundary_two_connected(DefinitionState *s) {
  Operations o = operations(s);
  Symbol cell = require_grid_cell(s), edges = require_cell_edge_family(s),
         connected = require_grid_two_connected(s);
  return E(IMP(R(cell), A(connected, U(edges, R(X)), R(Y))));
}
JORDAN_LAW("grid-cell-boundary-two-connected",
           "A cell boundary is a two-connected grid edge family",
           grid_cell_boundary_two_connected);
static Symbol four_edge_grid_trace(DefinitionState *s) {
  Operations o = operations(s);
  Symbol edge = require_grid_edge(s), walk = require_four_corner_walk(s),
         trace = require_polygon_trace(s), axis = require_axis_trace(s),
         join = definition_symbol(s, "set.Union2"),
         single = definition_symbol(s, "set.Singleton");
  const DefinitionExpr *a = P0(V0), *b = P1(V0), *c = P0(V1), *d = P1(V1);
  const DefinitionExpr *sides =
      AND(A(edge, PAIR(a, b), R(Y)),
          AND(A(edge, PAIR(b, c), R(Y)),
              AND(A(edge, PAIR(c, d), R(Y)), A(edge, PAIR(d, a), R(Y)))));
  const DefinitionExpr *region =
      A(join,
        A(join, A(join, A(join, U(single, a), A(axis, a, b)), A(axis, b, c)),
          A(axis, c, d)),
        A(axis, d, a));
  return E(IMP(sides, EQ(U(trace, U(walk, R(X))), region)));
}
JORDAN_LAW("four-edge-grid-trace",
           "The trace of a four-corner walk is the union of its four closed "
           "sides and start",
           four_edge_grid_trace);
static Symbol grid_edge_in_family_support(DefinitionState *s) {
  Operations o = operations(s);
  Symbol family = require_grid_edge_family(s), edge = require_grid_edge(s),
         axis = require_axis_trace(s),
         big = definition_symbol(s, "set.Bigunion");
  const DefinitionExpr *e = A(axis, P0(V0), P1(V0)), *f = V1;
  return E(
      IMP(AND(A(edge, V0, R(Y)), AND(A(family, f, R(Y)), SUBSET(e, U(big, f)))),
          IN(e, f)));
}
JORDAN_LAW(
    "grid-edge-in-family-support",
    "An elementary edge covered by an elementary family belongs to that family",
    grid_edge_in_family_support);
static Symbol four_edge_grid_sides(DefinitionState *s) {
  Operations o = operations(s);
  Symbol edge = require_grid_edge(s), walk = require_four_corner_walk(s),
         es = require_polygon_edge_set(s), axis = require_axis_trace(s);
  const DefinitionExpr *a = P0(V0), *b = P1(V0), *c = P0(V1), *d = P1(V1),
                       *f = U(es, U(walk, R(X)));
  const DefinitionExpr *sides =
      AND(A(edge, PAIR(a, b), R(Y)),
          AND(A(edge, PAIR(b, c), R(Y)),
              AND(A(edge, PAIR(c, d), R(Y)), A(edge, PAIR(d, a), R(Y)))));
  return E(IMP(AND(sides, AND(NOT(EQ(a, c)), NOT(EQ(b, d)))),
               AND(IN(A(axis, a, b), f),
                   AND(IN(A(axis, b, c), f),
                       AND(IN(A(axis, c, d), f), IN(A(axis, d, a), f))))));
}
JORDAN_LAW(
    "four-edge-grid-sides",
    "All four elementary sides belong to the four-corner polygon's edge family",
    four_edge_grid_sides);
static Symbol grid_cell_boundary_sides(DefinitionState *s) {
  Operations o = operations(s);
  Symbol cell = require_grid_cell(s), cp = require_complex_pair(s),
         axis = require_axis_trace(s), es = require_cell_edge_family(s);
  const DefinitionExpr *a = P0(V0), *b = P1(V0), *c = P0(V1), *d = P1(V1),
                       *p = A(cp, a, c), *q = A(cp, b, c), *r = A(cp, b, d),
                       *t = A(cp, a, d), *f = U(es, R(X));
  return E(
      IMP(R(cell), AND(IN(A(axis, p, q), f),
                       AND(IN(A(axis, q, r), f),
                           AND(IN(A(axis, t, r), f), IN(A(axis, p, t), f))))));
}
JORDAN_LAW("grid-cell-boundary-sides",
           "All four closed sides belong to the constructed cell's elementary "
           "edge family",
           grid_cell_boundary_sides);

/* X=(horizontal four coordinates,vertical four coordinates). These records
 * contain vertices, not indices; the uniform-grid adapter supplies them. */
static void block_coordinates(DefinitionState *s, Symbol c[2][4]) {
  Operations o = operations(s);
  c[0][0] = E(P0(P0(V0)));
  c[0][1] = E(P1(P0(V0)));
  c[0][2] = E(P0(P1(V0)));
  c[0][3] = E(P1(P1(V0)));
  c[1][0] = E(P0(P0(V1)));
  c[1][1] = E(P1(P0(V1)));
  c[1][2] = E(P0(P1(V1)));
  c[1][3] = E(P1(P1(V1)));
}
static Symbol grid_block_valid(DefinitionState *s) {
  Operations o = operations(s);
  Symbol c[2][4];
  block_coordinates(s, c);
  Symbol next = require_next_coordinate(s), facts[6], gx = E(P0(R(Y))),
         gy = E(P1(R(Y)));
  for (unsigned axis = 0; axis < 2; ++axis)
    for (unsigned i = 0; i < 3; ++i)
      facts[3 * axis + i] =
          E(A(next, PAIR(R(c[axis][i]), R(c[axis][i + 1])), R(axis ? gy : gx)));
  Symbol out = facts[5];
  for (int i = 4; i >= 0; --i)
    out = definition_term(s, o.and, facts[i], out);
  return out;
}
GET(require_grid_block_valid, "gridBlockValidC", 2, grid_block_valid)
static Symbol grid_block(DefinitionState *s) {
  Operations o = operations(s);
  Symbol c[2][4];
  block_coordinates(s, c);
  Symbol family = require_cell_edge_family(s),
         join = definition_symbol(s, "set.Union2"), out = 0;
  for (unsigned y = 0; y < 3; ++y)
    for (unsigned x = 0; x < 3; ++x) {
      Symbol cell = E(PAIR(PAIR(R(c[0][x]), R(c[0][x + 1])),
                           PAIR(R(c[1][y]), R(c[1][y + 1]))));
      Symbol f = definition_unary(s, family, cell);
      out = out ? definition_term(s, join, out, f) : f;
    }
  return out;
}
GET(require_grid_block, "gridBlockC", 1, grid_block)
static Symbol grid_block_filled(DefinitionState *s) {
  Operations o = operations(s);
  /* Only the extreme coordinates are used. Do not allocate the four unused
   * middle projections when this filling is loaded without its edge family. */
  return E(A(require_closed_rectangle(s), PAIR(P0(P0(V0)), P1(P1(V0))),
             PAIR(P0(P0(V1)), P1(P1(V1)))));
}
GET(require_grid_block_filled, "gridBlockFilledC", 1, grid_block_filled)
static Symbol grid_block_two_connected(DefinitionState *s) {
  Operations o = operations(s);
  Symbol valid = require_grid_block_valid(s), block = require_grid_block(s),
         conn = require_grid_two_connected(s);
  return E(IMP(R(valid), A(conn, U(block, R(X)), R(Y))));
}
JORDAN_LAW("grid-block-two-connected",
           "The full three-by-three cell block is two-vertex-connected",
           grid_block_two_connected);
static Symbol grid_cell_boundary_trace(DefinitionState *s) {
  Operations o = operations(s);
  Symbol cell = require_grid_cell(s), cp = require_complex_pair(s),
         axis = require_axis_trace(s), es = require_cell_edge_family(s),
         join = definition_symbol(s, "set.Union2"),
         single = definition_symbol(s, "set.Singleton"),
         big = definition_symbol(s, "set.Bigunion");
  const DefinitionExpr *a = P0(V0), *b = P1(V0), *c = P0(V1), *d = P1(V1),
                       *p = A(cp, a, c), *q = A(cp, b, c), *r = A(cp, b, d),
                       *t = A(cp, a, d);
  const DefinitionExpr *region =
      A(join,
        A(join, A(join, A(join, U(single, p), A(axis, p, q)), A(axis, q, r)),
          A(axis, r, t)),
        A(axis, t, p));
  return E(IMP(R(cell), EQ(U(big, U(es, R(X))), region)));
}
JORDAN_LAW(
    "grid-cell-boundary-trace",
    "The support of a cell boundary is precisely its four sides and start",
    grid_cell_boundary_trace);
static Symbol grid_block_support(DefinitionState *s) {
  Operations o = operations(s);
  Symbol valid = require_grid_block_valid(s), block = require_grid_block(s),
         filled = require_grid_block_filled(s),
         big = definition_symbol(s, "set.Bigunion");
  return E(IMP(R(valid), SUBSET(U(big, U(block, R(X))), U(filled, R(X)))));
}
JORDAN_LAW("grid-block-support",
           "Every edge of the full block lies in its filled closed rectangle",
           grid_block_support);
/* The one-dimensional geometric estimate is independent of grid indexing.
 * X=(outer lower coordinate,sample coordinate), Y=(mesh,test coordinate).
 * All four quantities are totalized to reals. */
static Symbol uniform_window(DefinitionState *s, bool cover) {
  Operations o = operations(s);
  Symbol to = require_to_real(s), add = require_real_add(s),
         sub = require_real_sub(s), abs = require_real_abs(s),
         le = require_real_le(s), lt = require_real_less(s);
  const DefinitionExpr *a = U(to, V0), *t = U(to, V1), *h = U(to, P0(R(Y))),
                       *r = U(to, P1(R(Y))), *a1 = A(add, a, h),
                       *a2 = A(add, a1, h), *a3 = A(add, a2, h),
                       *d = U(abs, A(sub, r, t));
  const DefinitionExpr *bracket = AND(A(le, a1, t), A(lt, t, a2));
  return E(
      IMP(AND(bracket, cover ? A(lt, d, h) : AND(A(le, a, r), A(le, r, a3))),
          cover ? AND(A(le, a, r), A(le, r, a3)) : A(le, d, A(add, h, h))));
}
static Symbol uniform_window_cover(DefinitionState *s) {
  return uniform_window(s, true);
}
static Symbol uniform_window_bound(DefinitionState *s) {
  return uniform_window(s, false);
}
JORDAN_LAW("uniform-window-cover",
           "The mesh-radius interval around a middle-cell sample is covered by "
           "the three-cell window",
           uniform_window_cover);
JORDAN_LAW("uniform-window-bound",
           "The full three-cell window is within two mesh widths of every "
           "middle-cell sample",
           uniform_window_bound);

static Symbol grid_cell_boundary_cover(DefinitionState *s) {
  Operations o=operations(s);Symbol closed=require_closed_rectangle(s),open=require_open_rectangle(s),family=require_cell_edge_family(s),big=definition_symbol(s,"set.Bigunion"),select=require_select(s);
  const DefinitionExpr *box=A(closed,V0,V1),*interior=A(open,V0,V1);
  return E(IMP(A(require_grid_cell(s),R(X),R(Y)),SUBSET(A(select,box,NOT(IN(B,L(interior)))),U(big,U(family,R(X))))));
}
JORDAN_LAW("grid-cell-boundary-cover","The boundary of a closed grid cell is contained in its four-edge support",grid_cell_boundary_cover);
static Symbol grid_cell_filled_barrier(DefinitionState *s) {
  Operations o=operations(s);Symbol box=require_closed_rectangle(s),family=require_cell_edge_family(s),big=definition_symbol(s,"set.Bigunion"),comp=require_plane_complement(s),bounded=require_plane_bounded(s),component=require_path_component(s);
  const DefinitionExpr *p=P1(R(Y)),*outside=U(comp,U(big,U(family,R(X))));
  return E(IMP(AND(A(require_grid_cell(s),R(X),P0(R(Y))),IN(p,A(box,V0,V1))),NOT(AND(IN(p,outside),NOT(U(bounded,A(component,p,outside)))))));
}
JORDAN_LAW("grid-cell-filled-barrier","Every point in a closed grid cell is excluded from its boundary's unbounded exterior",grid_cell_filled_barrier);
static Symbol grid_block_filled_barrier(DefinitionState *s) {
  Operations o=operations(s);Symbol filled=require_grid_block_filled(s),block=require_grid_block(s),big=definition_symbol(s,"set.Bigunion"),comp=require_plane_complement(s),bounded=require_plane_bounded(s),component=require_path_component(s);
  const DefinitionExpr *p=P1(R(Y)),*outside=U(comp,U(big,U(block,R(X))));
  return E(IMP(AND(A(require_grid_block_valid(s),R(X),P0(R(Y))),IN(p,U(filled,R(X)))),NOT(AND(IN(p,outside),NOT(U(bounded,A(component,p,outside)))))));
}
JORDAN_LAW("grid-block-filled-barrier","A full three-by-three cell block excludes its filled rectangle from its unbounded exterior",grid_block_filled_barrier);
