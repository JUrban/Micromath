#include "collars.h"
#include "embeddings.h"
#include "internal.h"
#include "metric-family.h"
#include "trimming.h"
/* The family retains the original labels; no arbitrary enumeration of a set
 * of traces is needed by the subsequent polygonal construction. */
static Symbol k33_trimmed_family(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), square = require_closed_square(s),
         open = require_open_square(s), middle = require_arc_trimmed_middle(s);
  Symbol three = definition_unary(s, require_successor(s),
                                  definition_symbol(s, "set.Two")),
         product = definition_symbol(s, "set.CartProd");
  const DefinitionExpr *p = A(at, L(V0), P0(B)), *q = A(at, L(V1), P1(B)),
                       *r = L(P1(R(Y)));
  const DefinitionExpr *env = PAIR(PAIR(A(square, p, r), A(open, p, r)),
                                   PAIR(A(square, q, r), A(open, q, r)));
  return E(A(require_function_graph(s), A(product, R(three), R(three)),
             A(middle, A(at, L(P0(R(Y))), PAIR(P0(B), P1(B))), env)));
}
GET(require_k33_trimmed_family, "k33TrimmedFamilyC", 2, k33_trimmed_family)
static Symbol combine(DefinitionState *s, Symbol *values, unsigned n) {
  if (n == 1)
    return values[0];
  Symbol a = combine(s, values, n / 2),
         b = combine(s, values + n / 2, n - n / 2);
  return definition_term(s, definition_symbol(s, "bool.And"), a, b);
}
static Symbol k33_trimmed_middles(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), square = require_closed_square(s),
         open = require_open_square(s), middle = require_arc_trimmed_middle(s),
         props = require_arc_trimmed_properties(s),
         image = require_curve_image(s), family = require_k33_trimmed_family(s),
         disjoint = definition_symbol(s, "set.Disjoint");
  Symbol ids[] = {o.zero, o.one, definition_symbol(s, "set.Two")}, points[6],
         squares[6], opens[6], edges[9], ends[2][9], facts[9], distinct[18];
  for (unsigned i = 0; i < 6; ++i) {
    points[i] = E(A(at, i < 3 ? V0 : V1, R(ids[i % 3])));
    squares[i] = E(A(square, R(points[i]), P1(R(Y))));
    opens[i] = E(A(open, R(points[i]), P1(R(Y))));
  }
  for (unsigned e = 0; e < 9; ++e) {
    unsigned a = e / 3, b = 3 + e % 3;
    Symbol f = E(A(at, P0(R(Y)), PAIR(R(ids[a]), R(ids[b - 3])))),
           env = E(PAIR(PAIR(R(squares[a]), R(opens[a])),
                        PAIR(R(squares[b]), R(opens[b]))));
    edges[e] = E(A(middle, R(f), R(env)));
    ends[0][e] = E(A(at, R(edges[e]), ZERO));
    ends[1][e] = E(A(at, R(edges[e]), ONE));
    Symbol others[4];
    unsigned n = 0;
    for (unsigned v = 0; v < 6; ++v)
      if (v != a && v != b)
        others[n++] = E(A(disjoint, U(image, R(edges[e])), R(squares[v])));
    Symbol other = combine(s, others, 4),
           value = E(EQ(A(at, R(family), PAIR(R(ids[a]), R(ids[b - 3]))),
                        R(edges[e])));
    facts[e] = E(AND(A(props, R(f), R(env)), AND(R(value), R(other))));
  }
  unsigned n = 0;
  for (unsigned v = 0; v < 6; ++v)
    for (unsigned i = 0; i < 3; ++i)
      for (unsigned j = 0; j < i; ++j) {
        unsigned e = v < 3 ? 3 * v + i : 3 * i + v - 3,
                 d = v < 3 ? 3 * v + j : 3 * j + v - 3;
        distinct[n++] = E(NOT(EQ(R(ends[v >= 3][d]), R(ends[v >= 3][e]))));
      }
  Symbol three = definition_unary(s, require_successor(s), ids[2]),
         product = definition_symbol(s, "set.CartProd"),
         all = combine(s, facts, 9), apart = combine(s, distinct, 18);
  return E(AND(A(require_k33_vertex_collars(s), R(X), R(Y)),
               AND(AND(U(require_function(s), R(family)),
                       EQ(U(require_function_domain(s), R(family)),
                          A(product, R(three), R(three)))),
                   AND(R(all), R(apart)))));
}
GET(require_k33_trimmed_middles, "k33TrimmedMiddlesC", 2, k33_trimmed_middles)
static Symbol k33_trimmed_middles_exist(DefinitionState *s) {
  Operations o = operations(s);
  return E(
      IMP(A(require_k33_embedding(s), R(X), R(Y)),
          EX(A(require_k33_trimmed_middles(s), L(R(X)), PAIR(L(R(Y)), B)))));
}
JORDAN_LAW(
    "k33-trimmed-middles",
    "A continuous K3,3 embedding has nine labelled trimmed arcs, with distinct "
    "boundary contacts and avoidance of all other vertex collars",
    k33_trimmed_middles_exist);
