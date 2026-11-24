#include "definitions/jordan/network.h"
#include "definitions/jordan/fan.h"
#include "definitions/jordan/annulus.h"
#include "definitions/jordan/square-boundary.h"
static void nw_begin(CollarScopes *s, FolFold extra[14]) {
  cc_begin(s);
  FolOperator ops[] = {{require_k33_trimmed_middles(topology_state), 0, 2},
                       {require_arc_trimmed_properties(topology_state), 0, 2},
                       {require_arc_trimmed_middle(topology_state), 0, 2},
                       {require_open_square(topology_state), 0, 2},
                       {require_square_boundary(topology_state), 0, 2},
                       {require_square_fan(topology_state), 0, 2},
                       {require_square_fan_arm(topology_state), 0, 2},
                       {require_square_fan_separated(topology_state), 0, 2},
                       {require_k33_fan_assignment(topology_state), 0, 2},
                       {require_annulus_connector(topology_state), 0, 2},
                       {require_square_spoke(topology_state), 0, 2},
                       {require_k33_straight_network(topology_state), 0, 2},
                       {require_k33_network_family(topology_state), 0, 2},
                       {require_square_fan_trace(topology_state), 0, 2}};
  fol_operators_begin(extra, 14, ops);
}
static void nw_end(CollarScopes *s, FolFold extra[14]) {
  fol_operators_end(extra, 14);
  cc_end(s);
}
static unsigned nw_vertex(unsigned k) {
  return k % 2 ? 3 + (k / 2) % 3 : (k / 2) / 3;
}
static unsigned nw_slot(unsigned k) {
  return k % 2 ? (k / 2) / 3 : (k / 2) % 3;
}
static Theorem nw_boundary(Symbol z, Symbol closed, Symbol open, Symbol p,
                           Symbol r, Theorem in, Theorem out) {
  Theorem member =
      fol_rewrite_reverse(bool_implications_conjoin(in, out),
                          set_difference_membership(z, closed, open));
  return fol_rewrite_reverse(
      member,
      proof_congruence(
          sets.In, proof_refl(z),
          topology_opened(require_square_boundary(topology_state), p, r)));
}
static Theorem k33_fan_assignment(void) {
  const char *deps[] = {"k33-trimmed-middles", "square-three-arm-fan"};
  for (unsigned i = 0; i < 2; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  CollarScopes sc;
  FolFold extra[14];
  nw_begin(&sc, extra);
  ThmBody law = cc_law("k33-fan-assignment");
  Symbol g = law.x;
  Embedding v;
  em_prepare(&v, g, false);
  Theorem ex =
      topology_implication("k33-trimmed-middles", X, Y, logic_assume(g));
  Symbol r = fol_witness(get_thm(ex)->y, true), env = term(boolean.Pair, Y, r);
  Theorem trimmed = fol_exists_eliminate(ex),
          detail = fol_rewrite(
              trimmed,
              topology_opened(require_k33_trimmed_middles(topology_state), X,
                              env)),
          collars = logic_and_left(detail),
          last = logic_and_right(logic_and_right(detail)),
          all = logic_and_left(last), different = logic_and_right(last),
          cs = fol_rewrite(
              collars, topology_opened(
                           require_k33_vertex_collars(topology_state), X, env)),
          rp = cc_conjunct(cs, 0, 22), facts[7], boundary[18];
  Symbol contacts[18], fans[6];
  facts[0] = trimmed;
  for (unsigned e = 0; e < 9; ++e) {
    unsigned a = e / 3, b = 3 + e % 3;
    Symbol closed[] = {term(require_closed_square(topology_state), v.point[a],
                            r),
                       term(require_closed_square(topology_state), v.point[b],
                            r)},
           open[] = {term(require_open_square(topology_state), v.point[a], r),
                     term(require_open_square(topology_state), v.point[b], r)},
           local = term(boolean.Pair, term(boolean.Pair, closed[0], open[0]),
                        term(boolean.Pair, closed[1], open[1])),
           middle = term(require_arc_trimmed_middle(topology_state),
                         v.paths[e].w, local);
    Theorem prop = fol_rewrite(
                logic_and_left(cc_conjunct(all, e, 9)),
                topology_opened(require_arc_trimmed_properties(topology_state),
                                v.paths[e].w, local)),
            rest = logic_and_right(prop), ends = logic_and_left(rest),
            values = logic_and_left(logic_and_right(logic_and_right(rest)));
    for (unsigned side = 0; side < 2; ++side) {
      unsigned k = 2 * e + side;
      contacts[k] = term(require_graph_apply(topology_state), middle,
                         side ? boolean.True : boolean.False);
      Theorem value = side ? logic_and_right(values) : logic_and_left(values),
              bd = side ? logic_and_right(ends) : logic_and_left(ends),
              in = et_member_value(logic_and_left(bd), logic_eq_symmetry(value),
                                   closed[side]),
              out = fol_eq_rewrite_bounded(
                  logic_and_right(bd),
                  em_not_congruence(topology_guarded_argument(
                      sets.In, logic_eq_symmetry(value), open[side], false)),
                  NULL);
      boundary[k] = nw_boundary(contacts[k], closed[side], open[side],
                                v.point[side ? b : a], r, in, out);
    }
  }
  for (unsigned vertex = 0; vertex < 6; ++vertex) {
    unsigned a = vertex < 3 ? 3 * vertex : vertex - 3,
             step = vertex < 3 ? 1 : 3, side = vertex >= 3,
             k[] = {2 * a + side, 2 * (a + step) + side,
                    2 * (a + 2 * step) + side};
    Symbol triple = term(boolean.Pair, contacts[k[0]],
                         term(boolean.Pair, contacts[k[1]], contacts[k[2]])),
           geometry = term(boolean.Pair, v.point[vertex], r);
    Theorem distinct[3];
    for (unsigned j = 0; j < 3; ++j)
      distinct[j] = cc_conjunct(different, 3 * vertex + j, 18);
    Theorem premise = bool_implications_conjoin(
        bool_implications_conjoin(v.typed[vertex], rp),
        bool_implications_conjoin(
            bool_implications_conjoin(
                boundary[k[0]],
                bool_implications_conjoin(boundary[k[1]], boundary[k[2]])),
            bool_implications_conjoin(
                distinct[0],
                bool_implications_conjoin(distinct[1], distinct[2]))));
    Theorem exists =
        topology_implication("square-three-arm-fan", geometry, triple, premise);
    fans[vertex] = fol_witness(get_thm(exists)->y, true);
    facts[vertex + 1] = fol_exists_eliminate(exists);
  }
  Symbol tuple = fans[5];
  for (int i = 4; i >= 0; --i)
    tuple = term(boolean.Pair, fans[i], tuple);
  Symbol payload = term(boolean.Pair, r, tuple),
         data = term(boolean.Pair, Y, payload);
  Theorem result = fol_rewrite_reverse(
      cc_combine(facts, 7),
      topology_opened(require_k33_fan_assignment(topology_state), X, data));
  result = fol_exists_intro(law.y, payload, result);
  nw_end(&sc, extra);
  return result;
}
