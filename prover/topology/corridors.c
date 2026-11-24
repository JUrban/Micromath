#include "internal.h"
#include "definitions/jordan/corridors.h"
#include "definitions/jordan/metric-family.h"

typedef struct {
  FolFold base[12], extra[9];
} TubeScopes;
static void tube_begin(TubeScopes *s) {
  topology_uniform_scopes(s->base);
  FolOperator ops[] = {{require_metric_tube(topology_state), 0, 2},
                       {require_plane_open(topology_state), 0, 1},
                       {require_plane_compact(topology_state), 0, 1},
                       {require_metric_near(topology_state), 0, 2},
                       {require_finite(topology_state), 0, 1},
                       {require_compact_disjoint_pair(topology_state), 0, 1},
                       {require_metric_corridor_pair(topology_state), 0, 2},
                       {sets.Image, 2, 2},
                       {require_plane_metric_separated(topology_state), 0, 2}};
  fol_operators_begin(s->extra, 9, ops);
}
static void tube_end(TubeScopes *s) {
  fol_operators_end(s->extra, 9);
  topology_uniform_end(s->base);
}
static ThmBody tube_law(const char *name) {
  Symbol c =
      definition_require(topology_state, &jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c, X, Y))->f,
                              boolean.Impl);
}
static Symbol tube_body(Symbol r) {
  return term(require_plane_ball(topology_state), context.Bvar0, ctx_lift(r));
}
static Theorem tube_member(Symbol z, Symbol a, Symbol r) {
  Theorem def = topology_opened(require_metric_tube(topology_state), a, r);
  def = topology_chain(
      def, fol_equal(get_thm(def)->f, term(sets.Iunion, a, tube_body(r))));
  return topology_chain(proof_congruence(sets.In, proof_refl(z), def),
                        set_iunion_membership(z, a, tube_body(r)));
}
static Theorem metric_tube_open(void) {
  const char *deps[] = {"ball-open", "open-bigunion"};
  for (unsigned i = 0; i < 2; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  TubeScopes sc;
  tube_begin(&sc);
  Symbol g = boolean.True, body = tube_body(Y), family = set_image(X, body),
         b = context.Bvar0, open = require_plane_open(topology_state);
  Symbol all = quant_all_implies(set_in(b, ctx_lift(family)), unary(open, b)),
         v = fol_witness(all, false),
         h = term(boolean.And, g, set_in(v, family));
  Theorem ex = fol_rewrite(logic_and_right(logic_assume(h)),
                           set_image_membership(v, X, body));
  Symbol x = fol_witness(get_thm(ex)->y, true);
  Theorem part = fol_exists_eliminate(ex),
          same = topology_matched(
              logic_and_right(part),
              eq_value(v, term(require_plane_ball(topology_state), x, Y)));
  Theorem op = logic_from_truth(h, topology_truth("ball-open", x, Y));
  op = fol_eq_rewrite_bounded(
      op, fol_predicate_congruence(logic_eq_symmetry(same), unary(open, b)),
      NULL);
  Theorem result = topology_implication("open-bigunion", family, family,
                                        fol_all_intro(all, logic_curry(op)));
  Theorem def = topology_opened(require_metric_tube(topology_state), X, Y),
          unionEq = set_bigunion_image(X, body);
  unionEq =
      topology_chain(unionEq, fol_equal(get_thm(unionEq)->f, get_thm(def)->f));
  unionEq = topology_chain(unionEq, proof_symm(def));
  result = fol_rewrite(result, proof_diagonal_congruence(open, unionEq));
  result = logic_close(result);
  tube_end(&sc);
  return result;
}
static Theorem metric_tube_contains(void) {
  require_topology_theorem(topology_state,jordan_challenge("distance-zero"));
  TubeScopes sc;
  tube_begin(&sc);
  ThmBody law = tube_law("metric-tube-contains");
  Symbol g = law.x, tube = term(require_metric_tube(topology_state), X, Y),
         z = set_subset_witness(X, tube),
         h = term(boolean.And, g, set_in(z, X));
  Theorem given = logic_assume(g), zm = logic_and_right(logic_assume(h)),
          typed = topology_subset_member(
              z, X, require_complex_set(topology_state),
              logic_weaken(h, logic_and_left(given)), zm);
  Theorem near = fol_rewrite_reverse(
      logic_weaken(h, logic_and_right(given)),
      proof_congruence(require_real_less(topology_state),
                       topology_distance_self(z), proof_refl(Y)));
  Theorem member = fol_rewrite_reverse(bool_implications_conjoin(typed, near),
                                       topology_ball_membership(z, z, Y)),
          def = tube_member(z, X, Y);
  member = fol_rewrite_reverse(
      fol_exists_intro(get_thm(def)->f, z,
                       bool_implications_conjoin(zm, member)),
      def);
  Theorem result = set_subset_intro(X, tube, logic_curry(member));
  tube_end(&sc);
  return result;
}
static Theorem metric_tube_near(void) {
  (void)topology_strict_to_weak(X,Y,logic_assume(term(require_real_less(topology_state),X,Y)));
  TubeScopes sc;
  tube_begin(&sc);
  Symbol tube = term(require_metric_tube(topology_state), X, Y),
         near = require_metric_near(topology_state);
  Theorem def = topology_opened(near, tube, term(boolean.Pair, X, Y));
  Symbol all = get_thm(def)->f, z = fol_witness(all, false),
         h = term(boolean.And, boolean.True, set_in(z, tube));
  Theorem ex =
      fol_rewrite(logic_and_right(logic_assume(h)), tube_member(z, X, Y));
  Symbol x = fol_witness(get_thm(ex)->y, true);
  Theorem part = fol_exists_eliminate(ex);
  Theorem ball = topology_matched(
              logic_and_right(part),
              set_in(z, term(require_plane_ball(topology_state), x, Y))),
          bound = logic_and_right(
              fol_rewrite(ball, topology_ball_membership(z, x, Y)));
  bound = topology_strict_to_weak(
      term(require_plane_distance(topology_state), z, x), Y, bound);
  Symbol target =
      topology_application(get_thm(fol_evaluate(z, fol_body(all, false)))->f,
                           boolean.Impl)
          .y;
  Theorem local = fol_exists_intro(
      target, x, bool_implications_conjoin(logic_and_left(part), bound));
  Theorem result = logic_close(
      fol_rewrite_reverse(fol_all_intro(all, logic_curry(local)), def));
  tube_end(&sc);
  return result;
}
static Theorem finite_compact_corridors(void) {
  const char *deps[] = {"finite-metric-separation", "compact-metric-separation",
                        "positive-radius-split",    "metric-near-disjoint",
                        "metric-tube-open",         "metric-tube-contains",
                        "metric-tube-near"};
  for (unsigned i = 0; i < 7; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  TubeScopes sc;
  tube_begin(&sc);
  ThmBody law = tube_law("finite-compact-corridors");
  Symbol g = law.x, b = context.Bvar0,
         sep = require_plane_metric_separated(topology_state),
         cp = require_compact_disjoint_pair(topology_state),
         tube = require_metric_tube(topology_state),
         add = require_real_add(topology_state);
  Theorem given = logic_assume(g), each = logic_and_right(given);
  Symbol separated = quant_all_implies(
             set_in(b, ctx_lift(X)),
             term(sep, unary(boolean.P0, b), unary(boolean.P1, b))),
         v = fol_witness(separated, false),
         h = term(boolean.And, g, set_in(v, X));
  Theorem p = fol_apply_bounded(fol_all_eliminate(logic_weaken(h, each), v),
                                logic_and_right(logic_assume(h)), NULL);
  p = fol_rewrite(p, topology_opened(cp, v, v));
  Symbol a = unary(boolean.P0, v), c = unary(boolean.P1, v);
  Theorem sp = topology_implication("compact-metric-separation", a, c, p);
  Theorem ex = topology_implication(
      "finite-metric-separation", X, X,
      bool_implications_conjoin(logic_and_left(given),
                                fol_all_intro(separated, logic_curry(sp))));
  Symbol delta = fol_witness(get_thm(ex)->y, true);
  Theorem chosen = fol_exists_eliminate(ex);
  ex = topology_implication("positive-radius-split", delta, delta,
                            logic_and_right(logic_and_left(chosen)));
  Symbol half = fol_witness(get_thm(ex)->y, true);
  Theorem hp = fol_exists_eliminate(ex);
  Theorem hd =
      topology_strict_weak(half, term(add, half, half), delta,
                           topology_add_positive_above(
                               half, half, logic_and_right(logic_and_left(hp))),
                           logic_and_right(hp));
  ex = topology_implication("positive-radius-split", half, half,
                            logic_and_right(logic_and_left(hp)));
  Symbol r = fol_witness(get_thm(ex)->y, true);
  Theorem rp = fol_exists_eliminate(ex),
          margin = topology_weak_strict(term(add, r, r), half, delta,
                                        logic_and_right(rp), hd);
  Symbol at = get_thm(fol_evaluate(r, fol_body(law.y, true)))->f,
         all = topology_application(at, boolean.And).y;
  v = fol_witness(all, false);
  h = term(boolean.And, g, set_in(v, X));
  a = unary(boolean.P0, v);
  c = unary(boolean.P1, v);
  p = fol_apply_bounded(fol_all_eliminate(logic_weaken(h, each), v),
                        logic_and_right(logic_assume(h)), NULL);
  p = fol_rewrite(p, topology_opened(cp, v, v));
  Symbol bound = quant_all_implies(
      term(boolean.And, set_in(unary(boolean.P0, b), ctx_lift(a)),
           set_in(unary(boolean.P1, b), ctx_lift(c))),
      term(require_real_le(topology_state), ctx_lift(delta),
           term(require_plane_distance(topology_state), unary(boolean.P0, b),
                unary(boolean.P1, b))));
  Symbol w = fol_witness(bound, false);
  ThmBody clause = topology_application(
      get_thm(fol_evaluate(w, fol_body(bound, false)))->f, boolean.Impl);
  Symbol k = term(boolean.And, h, clause.x);
  Theorem lower = fol_apply_bounded(
      fol_all_eliminate(logic_weaken(k, logic_and_right(chosen)),
                        term(boolean.Pair, v, w)),
      bool_implications_conjoin(
          logic_weaken(k, logic_and_right(logic_assume(h))),
          logic_and_right(logic_assume(k))),
      NULL);
  lower = fol_all_intro(bound, logic_curry(topology_matched(lower, clause.y)));
  Theorem disjoint = topology_implication(
      "metric-near-disjoint",
      term(boolean.Pair, term(tube, a, r), term(tube, c, r)),
      term(boolean.Pair, term(boolean.Pair, a, c),
           term(boolean.Pair, r, delta)),
      bool_implications_conjoin(
          logic_from_truth(h, topology_truth("metric-tube-near", a, r)),
          bool_implications_conjoin(
              logic_from_truth(h, topology_truth("metric-tube-near", c, r)),
              bool_implications_conjoin(logic_weaken(h, margin), lower))));
  Symbol sets2[] = {a, c};
  Theorem compact[] = {logic_and_left(p), logic_and_left(logic_and_right(p))},
          properties[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol s = sets2[i];
    Theorem typed = logic_and_left(fol_rewrite(
                compact[i],
                topology_opened(require_plane_compact(topology_state), s, s))),
            contains = topology_implication(
                "metric-tube-contains", s, r,
                bool_implications_conjoin(
                    typed,
                    logic_weaken(h, logic_and_right(logic_and_left(rp)))));
    properties[i] = bool_implications_conjoin(
        logic_from_truth(h, topology_truth("metric-tube-open", s, r)),
        contains);
  }
  Theorem local = fol_rewrite_reverse(
      bool_implications_conjoin(
          properties[0], bool_implications_conjoin(properties[1], disjoint)),
      topology_opened(require_metric_corridor_pair(topology_state), v, r));
  Theorem result = fol_exists_intro(
      law.y, r,
      bool_implications_conjoin(logic_and_left(rp),
                                fol_all_intro(all, logic_curry(local))));
  tube_end(&sc);
  return result;
}
TopologyDerivation topology_corridors_derivation(const char *name) {
  if (!strcmp(name, "metric-tube-open"))
    return metric_tube_open;
  if (!strcmp(name, "metric-tube-contains"))
    return metric_tube_contains;
  if (!strcmp(name, "metric-tube-near"))
    return metric_tube_near;
  if (!strcmp(name, "finite-compact-corridors"))
    return finite_compact_corridors;
  return NULL;
}
