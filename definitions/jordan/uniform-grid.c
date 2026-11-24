#include "internal.h"

/* One axis uses natural indices 0,...,n and data (origin,positive mesh).
 * The affine origin avoids signed-index bookkeeping in finite cell blocks. */
static Symbol uniform_coordinate(DefinitionState *s) {
  Operations o = operations(s);
  Symbol add = require_real_add(s), mul = require_real_mul(s);
  return E(A(add, P0(R(Y)), A(mul, P1(R(Y)), R(X))));
}
GET(require_uniform_coordinate, "uniformCoordinateR", 2, uniform_coordinate)
static Symbol uniform_axis(DefinitionState *s) {
  Operations o = operations(s);
  Symbol coordinate = require_uniform_coordinate(s),
         succ = require_successor(s), image = definition_symbol(s, "set.Image");
  return E(A(image, R(succ), A(coordinate, B, L(R(Y)))));
}
GET(require_uniform_axis, "uniformAxisR", 2, uniform_axis)
static Symbol uniform_coordinate_successor(DefinitionState *s) {
  Operations o = operations(s);
  Symbol c = require_uniform_coordinate(s), nat = require_natural(s),
         succ = require_successor(s), add = require_real_add(s);
  return E(IMP(U(nat, R(X)), EQ(A(c, U(succ, R(X)), R(Y)),
                                A(add, A(c, R(X), R(Y)), P1(R(Y))))));
}
static Symbol uniform_coordinate_order(DefinitionState *s) {
  Operations o = operations(s);
  Symbol c = require_uniform_coordinate(s), nat = require_natural(s),
         lt = require_real_less(s);
  return E(IMP(AND(AND(U(nat, V0), U(nat, V1)), A(lt, ZERO, P1(R(Y)))),
               EQ(A(lt, A(c, V0, R(Y)), A(c, V1, R(Y))), IN(V0, V1))));
}
static Symbol uniform_axis_finite(DefinitionState *s) {
  Operations o = operations(s);
  Symbol axis = require_uniform_axis(s), nat = require_natural(s),
         finite = require_finite(s), reals = require_real_set(s);
  return E(IMP(U(nat, R(X)), AND(U(finite, A(axis, R(X), R(Y))),
                                 SUBSET(A(axis, R(X), R(Y)), R(reals)))));
}
static Symbol uniform_axis_member(DefinitionState *s) {
  Operations o = operations(s);
  Symbol axis = require_uniform_axis(s), c = require_uniform_coordinate(s),
         nat = require_natural(s), succ = require_successor(s);
  return E(IMP(AND(U(nat, V0), IN(V1, U(succ, V0))),
               IN(A(c, V1, R(Y)), A(axis, V0, R(Y)))));
}
static Symbol uniform_axis_next(DefinitionState *s) {
  Operations o = operations(s);
  Symbol axis = require_uniform_axis(s), c = require_uniform_coordinate(s),
         nat = require_natural(s), succ = require_successor(s),
         lt = require_real_less(s), next = require_next_coordinate(s);
  return E(IMP(AND(U(nat, V0), AND(IN(V1, V0), A(lt, ZERO, P1(R(Y))))),
               A(next, PAIR(A(c, V1, R(Y)), A(c, U(succ, V1), R(Y))),
                 A(axis, V0, R(Y)))));
}
static Symbol uniform_axis_bracket(DefinitionState *s) {
  Operations o = operations(s);
  Symbol c = require_uniform_coordinate(s), nat = require_natural(s),
         succ = require_successor(s), lt = require_real_less(s),
         le = require_real_le(s);
  const DefinitionExpr *bounds =
      AND(A(le, A(c, ZERO, R(Y)), V1), A(lt, V1, A(c, V0, R(Y))));
  return E(IMP(AND(U(nat, V0), AND(A(lt, ZERO, P1(R(Y))), bounds)),
               EA(IN(B, L(V0)), AND(A(le, A(c, B, L(R(Y))), L(V1)),
                                    A(lt, L(V1), A(c, U(succ, B), L(R(Y))))))));
}
JORDAN_LAW("uniform-coordinate-successor",
           "A natural successor advances the coordinate by one mesh",
           uniform_coordinate_successor);
JORDAN_LAW("uniform-coordinate-order",
           "Positive uniform coordinates preserve and reflect natural order",
           uniform_coordinate_order);
JORDAN_LAW("uniform-axis-finite",
           "A natural-indexed uniform axis is a finite set of reals",
           uniform_axis_finite);
JORDAN_LAW("uniform-axis-member",
           "Every bounded index supplies an axis coordinate",
           uniform_axis_member);
JORDAN_LAW("uniform-axis-next",
           "Consecutive natural indices give neighboring axis coordinates",
           uniform_axis_next);
JORDAN_LAW("uniform-axis-bracket",
           "Half-open uniform cells cover the interval, including mesh lines",
           uniform_axis_bracket);

/* A bound is selected only after the Archimedean theorem has supplied one. */
static Symbol uniform_axis_size(DefinitionState *s) {
  Operations o = operations(s);
  Symbol nat = require_natural(s), c = require_uniform_coordinate(s),
         lt = require_real_less(s);
  return E(CHOOSE(AND(U(nat, B), A(lt, L(V1), A(c, B, PAIR(L(V0), L(R(Y))))))));
}
GET(require_uniform_axis_size, "uniformAxisSizeR", 2, uniform_axis_size)
static Symbol uniform_axis_size_bound(DefinitionState *s) {
  Operations o = operations(s);
  Symbol size = require_uniform_axis_size(s), nat = require_natural(s),
         c = require_uniform_coordinate(s), lt = require_real_less(s);
  return E(IMP(A(lt, ZERO, R(Y)),
               AND(U(nat, R(size)), A(lt, V1, A(c, R(size), PAIR(V0, R(Y)))))));
}
static Symbol uniform_bracket_close(DefinitionState *s) {
  Operations o = operations(s);
  Symbol c = require_uniform_coordinate(s), nat = require_natural(s),
         succ = require_successor(s), lt = require_real_less(s),
         le = require_real_le(s), abs = require_real_abs(s),
         sub = require_real_sub(s);
  const DefinitionExpr *data = P0(R(Y)), *points = P1(R(Y)), *t = P0(points),
                       *u = P1(points);
  const DefinitionExpr *first =
      AND(A(le, A(c, V0, data), t), A(lt, t, A(c, U(succ, V0), data)));
  const DefinitionExpr *second =
      AND(A(le, A(c, V1, data), u), A(lt, u, A(c, U(succ, V1), data)));
  const DefinitionExpr *guard =
      AND(AND(U(nat, V0), U(nat, V1)),
          AND(A(lt, ZERO, P1(data)),
              AND(AND(first, second), A(lt, U(abs, A(sub, t, u)), P1(data)))));
  return E(IMP(
      guard, AND(IN(V0, U(succ, U(succ, V1))), IN(V1, U(succ, U(succ, V0))))));
}
JORDAN_LAW(
    "uniform-axis-size-bound",
    "The selected natural length exceeds any real bound at positive mesh",
    uniform_axis_size_bound);
JORDAN_LAW("uniform-bracket-close",
           "Points less than one mesh apart have bracket indices differing by "
           "at most one",
           uniform_bracket_close);

/* The record is (last index,(origin,mesh)). Four mesh lengths of padding
 * leave room for the three-cell neighborhoods used by the arc construction. */
static Symbol uniform_axis_frame(DefinitionState *s) {
  Operations o = operations(s);
  Symbol size = require_uniform_axis_size(s), add = require_real_add(s),
         sub = require_real_sub(s);
  const DefinitionExpr *twice = A(add, R(Y), R(Y)),
                       *margin = A(add, twice, twice);
  const DefinitionExpr *origin = A(sub, V0, margin),
                       *bound = A(add, V1, margin);
  return E(PAIR(A(size, PAIR(origin, bound), R(Y)), PAIR(origin, R(Y))));
}
GET(require_uniform_axis_frame, "uniformAxisFrameR", 2, uniform_axis_frame)
static Symbol uniform_grid_padding(DefinitionState *s) {
  Operations o = operations(s);
  Symbol frame = require_uniform_axis_frame(s),
         c = require_uniform_coordinate(s), axis = require_uniform_axis(s),
         nat = require_natural(s), finite = require_finite(s),
         reals = require_real_set(s), lt = require_real_less(s),
         add = require_real_add(s), to = require_to_real(s);
  const DefinitionExpr *n = P0(R(frame)), *data = P1(R(frame)),
                       *set = A(axis, n, data);
  const DefinitionExpr *twice = A(add, R(Y), R(Y)),
                       *margin = A(add, twice, twice);
  return E(IMP(
      A(lt, ZERO, R(Y)),
      AND(U(nat, n), AND(AND(U(finite, set), SUBSET(set, R(reals))),
                         AND(EQ(A(add, A(c, ZERO, data), margin), U(to, V0)),
                             A(lt, A(add, V1, margin), A(c, n, data)))))));
}
static Symbol uniform_grid_cover(DefinitionState *s) {
  Operations o = operations(s);
  Symbol frame = require_uniform_axis_frame(s),
         c = require_uniform_coordinate(s), axis = require_uniform_axis(s),
         lt = require_real_less(s), le = require_real_le(s),
         succ = require_successor(s), next = require_next_coordinate(s);
  const DefinitionExpr *f = A(frame, V0, R(Y)), *n = P0(f), *data = P1(f),
                       *a = A(c, B, L(data)), *b = A(c, U(succ, B), L(data));
  const DefinitionExpr *bounds = AND(A(le, P0(V0), V1), A(le, V1, P1(V0)));
  return E(IMP(AND(A(lt, ZERO, R(Y)), bounds),
               EA(IN(B, L(n)), AND(A(next, PAIR(a, b), A(axis, L(n), L(data))),
                                   AND(A(le, a, L(V1)), A(lt, L(V1), b))))));
}
JORDAN_LAW("uniform-grid-padding",
           "The constructed finite real axis extends four mesh lengths beyond "
           "each bound",
           uniform_grid_padding);
JORDAN_LAW("uniform-grid-cover",
           "Every point of the bounded interval has a neighboring half-open "
           "cell in the constructed axis",
           uniform_grid_cover);
static Symbol uniform_coordinate_four_steps(DefinitionState *s) {
  Operations o = operations(s);
  Symbol c = require_uniform_coordinate(s), nat = require_natural(s),
         succ = require_successor(s), add = require_real_add(s);
  const DefinitionExpr *h = P1(R(Y)), *twice = A(add, h, h),
                       *margin = A(add, twice, twice),
                       *k = U(succ, U(succ, U(succ, U(succ, R(X)))));
  return E(
      IMP(U(nat, R(X)), EQ(A(c, k, R(Y)), A(add, A(c, R(X), R(Y)), margin))));
}
static Symbol uniform_grid_interior_indices(DefinitionState *s) {
  Operations o = operations(s);
  Symbol frame = require_uniform_axis_frame(s),
         c = require_uniform_coordinate(s), lt = require_real_less(s),
         le = require_real_le(s), succ = require_successor(s);
  const DefinitionExpr *bounds = V0, *t = P0(V1), *k = P1(V1),
                       *f = A(frame, bounds, R(Y)), *n = P0(f), *data = P1(f);
  const DefinitionExpr *window =
                           AND(A(le, P0(bounds), t), A(le, t, P1(bounds))),
                       *bracket = AND(A(le, A(c, k, data), t),
                                      A(lt, t, A(c, U(succ, k), data)));
  const DefinitionExpr *three = U(succ, U(succ, U(succ, ZERO))),
                       *fourAhead = U(succ, U(succ, U(succ, U(succ, k))));
  return E(IMP(AND(A(lt, ZERO, R(Y)), AND(window, AND(IN(k, n), bracket))),
               AND(IN(three, k), IN(fourAhead, n))));
}
JORDAN_LAW("uniform-coordinate-four-steps",
           "Four successor steps add four mesh lengths",
           uniform_coordinate_four_steps);
JORDAN_LAW("uniform-grid-interior-indices",
           "Brackets in the requested interval have four index positions of "
           "spare room on each side",
           uniform_grid_interior_indices);
