#include "internal.h"
#include "network.h"
#include "corridors.h"
#include "embeddings.h"
#include "collars.h"
#include "trimming.h"
#include "fan.h"
#include "annulus.h"
#include "metric-family.h"
static Symbol combine(DefinitionState *s, Symbol *xs, unsigned n) {
  if (n == 1)
    return xs[0];
  Symbol a = combine(s, xs, n / 2), b = combine(s, xs + n / 2, n - n / 2);
  return definition_term(s, definition_symbol(s, "bool.And"), a, b);
}
static Symbol tuple_part(DefinitionState *s, Symbol x, unsigned i, unsigned n) {
  Symbol p0 = definition_symbol(s, "bool.P0"),
         p1 = definition_symbol(s, "bool.P1");
  for (unsigned j = 0; j < i; ++j)
    x = definition_unary(s, p1, x);
  return i == n - 1 ? x : definition_unary(s, p0, x);
}
enum NetworkView { ASSIGNMENT, MIDDLES, FULL, CORRIDORS };
static void network_terms(DefinitionState *s, Symbol vertices, Symbol original,
                          Symbol radius, Symbol fans, JordanNetworkTerms *v,
                          enum NetworkView mode) {
  Operations o = operations(s);
  *v = (JordanNetworkTerms){.vertices = vertices,
                            .original = original,
                            .radius = radius,
                            .fans = fans};
  Symbol at = require_graph_apply(s), im = require_curve_image(s),
         join = definition_symbol(s, "set.Union2"),
         ids[] = {o.zero, o.one, definition_symbol(s, "set.Two")};
  Symbol sides[] = {definition_unary(s, o.p0, vertices),
                    definition_unary(s, o.p1, vertices)};
  if (mode == ASSIGNMENT || mode == FULL)
    v->env = E(PAIR(R(original), R(radius)));
  for (unsigned i = 0; i < 6; ++i) {
    v->point[i] = E(A(at, R(sides[i >= 3]), R(ids[i % 3])));
    v->box[i] = E(A(require_closed_square(s), R(v->point[i]), R(radius)));
    v->open[i] = E(A(require_open_square(s), R(v->point[i]), R(radius)));
    v->geometry[i] = E(PAIR(R(v->point[i]), R(radius)));
    v->fan[i] = tuple_part(s, fans, i, 6);
  }
  for (unsigned e = 0; e < 9; ++e) {
    unsigned ends[] = {e / 3, 3 + e % 3};
    v->index[e] = E(PAIR(R(ids[e / 3]), R(ids[e % 3])));
    v->curve[e] = E(A(at, R(original), R(v->index[e])));
    v->local[e] = E(PAIR(PAIR(R(v->box[ends[0]]), R(v->open[ends[0]])),
                         PAIR(R(v->box[ends[1]]), R(v->open[ends[1]]))));
    v->trim[e] =
        E(A(require_arc_trimmed_middle(s), R(v->curve[e]), R(v->local[e])));
    if (mode != ASSIGNMENT)
      v->trace[e] = E(U(im, R(v->trim[e])));
    for (unsigned side = 0; side < 2; ++side) {
      unsigned k = 2 * e + side, vertex = ends[side],
               slot = side ? e / 3 : e % 3;
      if (mode == ASSIGNMENT || mode == FULL)
        v->contact[k] = E(A(at, R(v->trim[e]), side ? ONE : ZERO));
      v->arm[k] = tuple_part(s, v->fan[vertex], slot, 3);
      v->connector[k] = E(A(require_annulus_connector(s),
                            R(v->geometry[vertex]), R(v->arm[k])));
      if (mode == FULL || mode == CORRIDORS) {
        v->prefix[k] = E(A(require_square_spoke(s), R(v->geometry[vertex]),
                           P0(R(v->arm[k]))));
        v->port[k] = E(A(at, R(v->prefix[k]), ONE));
        v->spoke[k] =
            E(A(require_edge_walk(s), R(v->point[vertex]), R(v->port[k])));
        if (mode == FULL)
          v->prefix_trace[k] = E(U(im, R(v->prefix[k])));
        v->spoke_trace[k] = E(U(require_walk_trace(s), R(v->spoke[k])));
      }
      if (mode != ASSIGNMENT)
        v->connector_trace[k] = E(U(im, R(v->connector[k])));
    }
    if (mode != ASSIGNMENT)
      v->middle[e] =
          E(A(join, R(v->connector_trace[2 * e]),
              A(join, R(v->trace[e]), R(v->connector_trace[2 * e + 1]))));
  }
}
void jordan_network_terms(DefinitionState *s, Symbol vertices, Symbol original,
                          Symbol radius, Symbol fans, JordanNetworkTerms *v) {
  network_terms(s, vertices, original, radius, fans, v, FULL);
}
static void view(DefinitionState *s, JordanNetworkTerms *v,
                 enum NetworkView mode) {
  Operations o = operations(s);
  Symbol f = E(P0(R(Y))), r = E(P0(P1(R(Y)))), fans = E(P1(P1(R(Y))));
  network_terms(s, X, f, r, fans, v, mode);
}
static Symbol fan_assignment(DefinitionState *s) {
  Operations o = operations(s);
  JordanNetworkTerms v;
  view(s, &v, ASSIGNMENT);
  Symbol facts[7];
  facts[0] = E(A(require_k33_trimmed_middles(s), R(X), R(v.env)));
  for (unsigned i = 0; i < 6; ++i) {
    unsigned a = i < 3 ? 3 * i : i - 3, step = i < 3 ? 1 : 3, side = i >= 3;
    Symbol ends[3];
    for (unsigned j = 0; j < 3; ++j) {
      unsigned k = 2 * (a + j * step) + side;
      ends[j] = E(EQ(A(require_graph_apply(s), R(v.connector[k]), ONE),
                     R(v.contact[k])));
    }
    Symbol es = combine(s, ends, 3);
    facts[i + 1] =
        E(AND(A(require_square_fan(s), R(v.geometry[i]), R(v.fan[i])), R(es)));
  }
  return combine(s, facts, 7);
}
GET(require_k33_fan_assignment, "k33FanAssignmentC", 2, fan_assignment)
static Symbol fan_assignment_exists(DefinitionState *s) {
  Operations o = operations(s);
  return E(IMP(R(require_k33_embedding(s)), EX(A(require_k33_fan_assignment(s),
                                                 L(R(X)), PAIR(L(R(Y)), B)))));
}
JORDAN_LAW("k33-fan-assignment",
           "Install six labelled fans at the trimmed boundary contacts",
           fan_assignment_exists);
static Symbol network_family(DefinitionState *s) {
  Operations o = operations(s);
  JordanNetworkTerms v;
  view(s, &v, MIDDLES);
  Symbol body = E(L(R(v.middle[8])));
  for (int e = 7; e >= 0; --e)
    body = E(ITE(EQ(B, L(R(v.index[e]))), L(R(v.middle[e])), R(body)));
  Symbol three = definition_unary(s, require_successor(s),
                                  definition_symbol(s, "set.Two"));
  return E(A(require_function_graph(s),
             A(definition_symbol(s, "set.CartProd"), R(three), R(three)),
             R(body)));
}
GET(require_k33_network_family, "k33NetworkMiddlesC", 2, network_family)
static Symbol straight_network(DefinitionState *s) {
  Operations o = operations(s);
  JordanNetworkTerms v;
  view(s, &v, FULL);
  Symbol facts[450], n = 0, compact = require_plane_compact(s),
                     connected = require_plane_connected(s),
                     at = require_graph_apply(s),
                     family = require_k33_network_family(s),
                     disjoint = definition_symbol(s, "set.Disjoint"),
                     inter = require_intersection(s),
                     single = definition_symbol(s, "set.Singleton");
  facts[n++] = E(A(require_k33_fan_assignment(s), R(X), R(Y)));
  Symbol three = definition_unary(s, require_successor(s),
                                  definition_symbol(s, "set.Two"));
  facts[n++] =
      E(AND(U(require_function(s), R(family)),
            EQ(U(require_function_domain(s), R(family)),
               A(definition_symbol(s, "set.CartProd"), R(three), R(three)))));
  for (unsigned e = 0; e < 9; ++e)
    facts[n++] =
        E(AND(EQ(A(at, R(family), R(v.index[e])), R(v.middle[e])),
              AND(AND(U(compact, R(v.middle[e])), U(connected, R(v.middle[e]))),
                  AND(IN(R(v.port[2 * e]), R(v.middle[e])),
                      IN(R(v.port[2 * e + 1]), R(v.middle[e]))))));
  for (unsigned k = 0; k < 18; ++k) {
    unsigned vertex = k % 2 ? 3 + (k / 2) % 3 : (k / 2) / 3;
    facts[n++] = E(AND(
        U(require_rectilinear_walk(s), R(v.spoke[k])),
        AND(EQ(U(require_walk_count(s), R(v.spoke[k])), ONE),
            AND(EQ(U(require_walk_start(s), R(v.spoke[k])), R(v.point[vertex])),
                AND(EQ(U(require_walk_end(s), R(v.spoke[k])), R(v.port[k])),
                    AND(EQ(R(v.spoke_trace[k]), R(v.prefix_trace[k])),
                        NOT(EQ(R(v.port[k]), R(v.point[vertex])))))))));
  }
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned d = e + 1; d < 9; ++d)
      facts[n++] = E(A(disjoint, R(v.middle[e]), R(v.middle[d])));
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned vertex = 0; vertex < 6; ++vertex)
      facts[n++] = E(NOT(IN(R(v.point[vertex]), R(v.middle[e]))));
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned k = 0; k < 18; ++k)
      facts[n++] = k / 2 == e
                       ? E(EQ(A(inter, R(v.middle[e]), R(v.spoke_trace[k])),
                              U(single, R(v.port[k]))))
                       : E(A(disjoint, R(v.middle[e]), R(v.spoke_trace[k])));
  for (unsigned k = 0; k < 18; ++k)
    for (unsigned l = k + 1; l < 18; ++l) {
      unsigned a = k % 2 ? 3 + (k / 2) % 3 : (k / 2) / 3,
               b = l % 2 ? 3 + (l / 2) % 3 : (l / 2) / 3;
      facts[n++] =
          a == b ? E(EQ(A(inter, R(v.spoke_trace[k]), R(v.spoke_trace[l])),
                        U(single, R(v.point[a]))))
                 : E(A(disjoint, R(v.spoke_trace[k]), R(v.spoke_trace[l])));
    }
  return combine(s, facts, n);
}
GET(require_k33_straight_network, "k33StraightNetworkC", 2, straight_network)
static Symbol straight_network_exists(DefinitionState *s) {
  Operations o = operations(s);
  return E(
      IMP(R(require_k33_embedding(s)),
          EX(A(require_k33_straight_network(s), L(R(X)), PAIR(L(R(Y)), B)))));
}
JORDAN_LAW("k33-straight-ended-network",
           "A labelled continuous K3,3 embedding supplies compact disjoint "
           "middles with protected straight one-edge spokes",
           straight_network_exists);

/* Corridors use Y=((originalF,networkWitness),tubeRadius). */
static Symbol corridor_family(DefinitionState *s) {
  Operations o = operations(s);
  Symbol mid = E(A(require_k33_network_family(s), R(X), P0(R(Y)))),
         rho = E(P1(R(Y)));
  Symbol body = E(A(require_metric_tube(s),
                    A(require_graph_apply(s), L(R(mid)), B), L(R(rho))));
  Symbol three = definition_unary(s, require_successor(s),
                                  definition_symbol(s, "set.Two"));
  return E(A(require_function_graph(s),
             A(definition_symbol(s, "set.CartProd"), R(three), R(three)),
             R(body)));
}
GET(require_k33_corridor_family, "k33CorridorFamilyC", 2, corridor_family)
static Symbol corridors(DefinitionState *s) {
  Operations o = operations(s);
  Symbol env = E(P0(R(Y))), f = E(P0(R(env))), w = E(P1(R(env))),
         r = E(P0(R(w))), fans = E(P1(R(w))), rho = E(P1(R(Y)));
  JordanNetworkTerms v;
  network_terms(s, X, f, r, fans, &v, CORRIDORS);
  Symbol tube = require_metric_tube(s), open = require_plane_open(s),
         family = require_k33_corridor_family(s), at = require_graph_apply(s),
         u[9], facts[250];
  unsigned n = 0;
  facts[n++] = E(A(require_k33_straight_network(s), R(X), R(env)));
  facts[n++] =
      E(AND(U(require_real(s), R(rho)), A(require_real_less(s), ZERO, R(rho))));
  Symbol three = definition_unary(s, require_successor(s),
                                  definition_symbol(s, "set.Two"));
  facts[n++] =
      E(AND(U(require_function(s), R(family)),
            EQ(U(require_function_domain(s), R(family)),
               A(definition_symbol(s, "set.CartProd"), R(three), R(three)))));
  for (unsigned e = 0; e < 9; ++e) {
    u[e] = E(A(tube, R(v.middle[e]), R(rho)));
    facts[n++] = E(AND(
        EQ(A(at, R(family), R(v.index[e])), R(u[e])),
        AND(U(open, R(u[e])), AND(SUBSET(R(v.middle[e]), R(u[e])),
                                  AND(IN(R(v.port[2 * e]), R(u[e])),
                                      IN(R(v.port[2 * e + 1]), R(u[e])))))));
  }
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned d = e + 1; d < 9; ++d)
      facts[n++] = E(A(definition_symbol(s, "set.Disjoint"), R(u[e]), R(u[d])));
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned a = 0; a < 6; ++a)
      facts[n++] = E(NOT(IN(R(v.point[a]), R(u[e]))));
  for (unsigned e = 0; e < 9; ++e)
    for (unsigned k = 0; k < 18; ++k)
      if (k / 2 != e)
        facts[n++] = E(A(definition_symbol(s, "set.Disjoint"), R(u[e]),
                         R(v.spoke_trace[k])));
  return combine(s, facts, n);
}
GET(require_k33_corridors, "k33CorridorsC", 2, corridors)
static Symbol k33_disjoint_corridors(DefinitionState *s) {
  Operations o = operations(s);
  return E(IMP(R(require_k33_embedding(s)),
               EX(A(require_k33_corridors(s), L(R(X)),
                    PAIR(PAIR(L(R(Y)), P0(B)), P1(B))))));
}
JORDAN_LAW("k33-disjoint-corridors",
           "A continuous K3,3 embedding has simultaneous disjoint open middle "
           "corridors avoiding every vertex and the other edges' spokes",
           k33_disjoint_corridors);
