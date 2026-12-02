#include "internal.h"
typedef struct {
  FolFold base[12], extra[14];
} JoiningScopes;
static void joining_begin(JoiningScopes *s) {
  topology_uniform_scopes(s->base);
  FolOperator ops[] = {{require_plane_connected(topology_state), 0, 1},
                       {require_plane_open(topology_state), 0, 1},
                       {require_rectilinear_component(topology_state), 0, 2},
                       {require_rectilinear_joined(topology_state), 0, 2},
                       {require_walk_in(topology_state), 0, 2},
                       {require_rectilinear_walk(topology_state), 0, 1},
                       {require_walk_start(topology_state), 0, 1},
                       {require_walk_end(topology_state), 0, 1},
                       {require_walk_trace(topology_state), 0, 1},
                       {require_walk_count(topology_state), 0, 1},
                       {require_reverse_walk(topology_state), 0, 1},
                       {require_concat_walk(topology_state), 0, 2},
                       {require_select(topology_state), 2, 2},
                       {require_natural(topology_state), 0, 1}};
  fol_operators_begin(s->extra, 14, ops);
}
static void joining_end(JoiningScopes *s) {
  fol_operators_end(s->extra, 14);
  topology_uniform_end(s->base);
}
static ThmBody joining_law(const char *name) {
  Symbol c =
      definition_require(topology_state, &jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c, X, Y))->f,
                              boolean.Impl);
}
static Theorem connected_subset_rectilinear_joined(void) {
  require_topology_theorem(
      topology_state,
      jordan_challenge("connected-subset-rectilinear-component"));
  JoiningScopes s;
  joining_begin(&s);
  ThmBody law = joining_law("connected-subset-rectilinear-joined");
  Symbol g = law.x, m = boolean.P0, u = boolean.P1, p = unary(boolean.P0, Y),
         q = unary(boolean.P1, Y),
         region = term(require_rectilinear_component(topology_state), p, u);
  Theorem given = logic_assume(g), rest = logic_and_right(given),
          conn = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem sub = logic_and_left(rest), ends = logic_and_right(rest);
  Theorem inside = topology_implication(
              "connected-subset-rectilinear-component",
              term(boolean.Pair, p, m), u,
              bool_implications_conjoin(
                  logic_and_left(given),
                  bool_implications_conjoin(
                      conn,
                      bool_implications_conjoin(sub, logic_and_left(ends))))),
          member = topology_subset_member(q, m, region, inside,
                                          logic_and_right(ends));
  Theorem def =
      topology_opened(require_rectilinear_component(topology_state), p, u);
  ThmBody sel =
      topology_application(get_thm(def)->f, require_select(topology_state));
  member = fol_rewrite(member, proof_congruence(sets.In, proof_refl(q), def));
  member = fol_rewrite(member, set_select_membership(q, sel.x, sel.y));
  member = fol_rewrite(logic_and_right(member), fol_evaluate(q, sel.y));
  Symbol joined = require_rectilinear_joined(topology_state);
  Theorem first = topology_opened(joined, term(boolean.Pair, p, q), u),
          last = topology_opened(joined, Y, u);
  Theorem change = topology_chain(
      first, topology_chain(fol_equal(get_thm(first)->f, get_thm(last)->f),
                            proof_symm(last)));
  Theorem result = topology_matched(fol_rewrite(member, change), law.y);
  joining_end(&s);
  return result;
}
static Theorem protected_rectilinear_joining(void) {
  const char *deps[] = {"connected-subset-rectilinear-joined",
                        "reverse-walk-valid",
                        "reverse-walk-endpoints",
                        "reverse-walk-trace",
                        "concat-walk-valid",
                        "concat-walk-start",
                        "concat-walk-end",
                        "concat-walk-trace"};
  for (unsigned i = 0; i < 8; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  JoiningScopes sc;
  joining_begin(&sc);
  ThmBody law = joining_law("protected-rectilinear-joining");
  Symbol g = law.x, a = boolean.P0, b = boolean.P1;
  (void)unary(boolean.P0, Y);
  Symbol u = unary(boolean.P1, Y), start = require_walk_start(topology_state),
         end = require_walk_end(topology_state),
         trace = require_walk_trace(topology_state),
         concat = require_concat_walk(topology_state),
         rev = unary(require_reverse_walk(topology_state), b);
  Theorem given = logic_assume(g), valid = logic_and_left(given),
          middle = logic_and_right(given),
          joined = topology_implication(
              "connected-subset-rectilinear-joined", Y,
              term(boolean.Pair, unary(end, a), unary(end, b)), middle);
  Theorem ex = fol_rewrite(
      joined,
      topology_opened(require_rectilinear_joined(topology_state),
                      term(boolean.Pair, unary(end, a), unary(end, b)), u));
  Symbol w = fol_witness(get_thm(ex)->y, true);
  Theorem chosen = fol_exists_eliminate(ex), inside = logic_and_left(chosen),
          ends = logic_and_right(chosen),
          detail = fol_rewrite(
              inside, topology_opened(require_walk_in(topology_state), w, u)),
          wv = logic_and_left(detail), sub = logic_and_right(detail);
  Theorem bv = logic_and_right(valid),
          bn = logic_and_left(fol_rewrite(bv, topology_walk_structure(b))),
          rv = topology_implication("reverse-walk-valid", b, b, bv),
          re = topology_implication("reverse-walk-endpoints", b, b, bn),
          rt = topology_implication("reverse-walk-trace", b, b, bv);
  Theorem same = topology_equal_chain(logic_and_right(ends),
                                      logic_eq_symmetry(logic_and_left(re)));
  Symbol tail = term(concat, w, rev), whole = term(concat, a, tail);
  Theorem tailPremise = bool_implications_conjoin(
              bool_implications_conjoin(wv, rv), same),
          tv = topology_implication("concat-walk-valid", w, rev, tailPremise),
          ts = topology_implication("concat-walk-start", w, rev, same),
          te = topology_equal_chain(
              logic_from_truth(g, topology_truth("concat-walk-end", w, rev)),
              logic_and_right(re));
  Theorem join = topology_equal_chain(logic_eq_symmetry(logic_and_left(ends)),
                                      logic_eq_symmetry(ts)),
          wholePremise = bool_implications_conjoin(
              bool_implications_conjoin(logic_and_left(valid), tv), join),
          ok = topology_implication("concat-walk-valid", a, tail, wholePremise),
          first = topology_implication("concat-walk-start", a, tail, join),
          last = topology_equal_chain(
              logic_from_truth(g, topology_truth("concat-walk-end", a, tail)),
              te);
  Theorem tailTrace =
              topology_implication("concat-walk-trace", w, rev, tailPremise),
          wholeTrace =
              topology_implication("concat-walk-trace", a, tail, wholePremise);
  tailTrace = topology_equal_chain(
      tailTrace,
      topology_guarded_argument(sets.Union2, rt, unary(trace, w), true));
  wholeTrace = topology_equal_chain(
      wholeTrace,
      topology_guarded_argument(sets.Union2, tailTrace, unary(trace, a), true));
  Symbol ta = unary(trace, a), tb = unary(trace, b), tw = unary(trace, w),
         cover = set_union2(ta, set_union2(u, tb));
  Theorem bound =
      bool_implication_transitive(sub, set_union_monotone(tw, u, tb));
  bound = bool_implication_transitive(
      bound, set_union_monotone(set_union2(tw, tb), set_union2(u, tb), ta));
  bound = fol_rewrite(
      bound,
      proof_congruence(sets.Subset,
                       set_lattice_commutative(true, set_union2(tw, tb), ta),
                       set_lattice_commutative(true, set_union2(u, tb), ta)));
  bound = fol_eq_rewrite_bounded(
      bound,
      topology_guarded_argument(sets.Subset, logic_eq_symmetry(wholeTrace),
                                cover, false),
      NULL);
  Theorem in = fol_rewrite_reverse(
      bool_implications_conjoin(ok, bound),
      topology_opened(require_walk_in(topology_state), whole, cover));
  Theorem result = fol_exists_intro(
      law.y, whole,
      bool_implications_conjoin(in, bool_implications_conjoin(first, last)));
  (void)start;
  joining_end(&sc);
  return result;
}
TopologyDerivation topology_rectilinear_joining_derivation(const char *name) {
  if (!strcmp(name, "connected-subset-rectilinear-joined"))
    return connected_subset_rectilinear_joined;
  if (!strcmp(name, "protected-rectilinear-joining"))
    return protected_rectilinear_joining;
  return NULL;
}
