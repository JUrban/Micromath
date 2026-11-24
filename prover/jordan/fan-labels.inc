/* Label permutation acts only on the checked arm records, never on geometry. */
static Theorem fan_separation_reverse(Symbol geometry, Symbol a, Symbol b,
                                      Theorem separated) {
  Symbol g = get_thm(separated)->x;
  Theorem original = fol_rewrite(
              separated,
              topology_opened(require_square_fan_separated(topology_state),
                              geometry, term(boolean.Pair, a, b))),
          def = topology_opened(require_square_fan_separated(topology_state),
                                geometry, term(boolean.Pair, b, a));
  Symbol all = get_thm(def)->f, z = fol_witness(all, false);
  ThmBody at = topology_application(
      get_thm(fol_evaluate(z, fol_body(all, false)))->f, boolean.Impl);
  Symbol h = term(boolean.And, g, at.x);
  Theorem members = logic_and_right(logic_assume(h)),
          result = fol_apply_bounded(
              fol_all_eliminate(logic_weaken(h, original), z),
              bool_implications_conjoin(logic_and_right(members),
                                        logic_and_left(members)),
              NULL);
  return fol_rewrite_reverse(fol_all_intro(all, logic_curry(result)), def);
}
typedef struct {
  Symbol guard, goal, contacts[3], angles[3];
  Theorem geometry, half[3], coordinates[3], unequal[3][3];
} FanInput;
static Theorem fan_sorted_finish(FanInput *v, unsigned a, unsigned b,
                                 unsigned c, Symbol g) {
  unsigned perm[] = {a, b, c}, inverse[3];
  Symbol es[3], angles = term(boolean.Pair, v->angles[a],
                              term(boolean.Pair, v->angles[b], v->angles[c]));
  Theorem strict[2];
  for (unsigned i = 0; i < 2; ++i) {
    unsigned x = perm[i], y = perm[i + 1];
    Theorem xr = logic_and_left(
                subarc_half_parts(v->angles[x], logic_weaken(g, v->half[x]))),
            yr = logic_and_left(
                subarc_half_parts(v->angles[y], logic_weaken(g, v->half[y])));
    strict[i] = subarc_strict_from_unequal(
        v->angles[x], v->angles[y], xr, yr,
        logic_extract(g, term(require_real_le(topology_state), v->angles[x],
                              v->angles[y])),
        logic_weaken(g, v->unequal[x][y]));
  }
  Theorem ordered = topology_implication(
      "ordered-square-fan", X, angles,
      bool_implications_conjoin(
          logic_weaken(g, v->geometry),
          bool_implications_conjoin(
              bool_implications_conjoin(
                  logic_weaken(g, v->half[a]),
                  bool_implications_conjoin(logic_weaken(g, v->half[b]),
                                            logic_weaken(g, v->half[c]))),
              bool_implications_conjoin(strict[0], strict[1]))));
  for (unsigned i = 0; i < 3; ++i) {
    es[i] = term(boolean.Pair, fan_port(i), v->angles[perm[i]]);
    inverse[perm[i]] = i;
  }
  Symbol packed = term(boolean.Pair, es[0], term(boolean.Pair, es[1], es[2]));
  Theorem contents = fol_rewrite(
              ordered,
              topology_opened(require_square_fan(topology_state), X, packed)),
          arms = logic_and_left(contents), pairs = logic_and_right(contents),
          arm[] = {logic_and_left(arms), logic_and_left(logic_and_right(arms)),
                   logic_and_right(logic_and_right(arms))},
          pair[3][3] = {{0}};
  pair[0][1] = logic_and_left(pairs);
  pair[0][2] = logic_and_left(logic_and_right(pairs));
  pair[1][2] = logic_and_right(logic_and_right(pairs));
  Theorem relabelled[3];
  unsigned pairsA[] = {0, 0, 1}, pairsB[] = {1, 2, 2};
  for (unsigned i = 0; i < 3; ++i) {
    unsigned x = inverse[pairsA[i]], y = inverse[pairsB[i]];
    relabelled[i] = x < y ? pair[x][y]
                          : fan_separation_reverse(X, es[y], es[x], pair[y][x]);
  }
  Symbol result = term(boolean.Pair, es[inverse[0]],
                       term(boolean.Pair, es[inverse[1]], es[inverse[2]]));
  Theorem fan = fol_rewrite_reverse(
              bool_implications_conjoin(
                  bool_implications_conjoin(
                      arm[inverse[0]], bool_implications_conjoin(
                                           arm[inverse[1]], arm[inverse[2]])),
                  bool_implications_conjoin(
                      relabelled[0],
                      bool_implications_conjoin(relabelled[1], relabelled[2]))),
              topology_opened(require_square_fan(topology_state), X, result)),
          ends[3];
  for (unsigned i = 0; i < 3; ++i) {
    unsigned j = inverse[i];
    Theorem valid = logic_and_left(fol_rewrite(
                arm[j], topology_opened(require_square_fan_arm(topology_state),
                                        X, es[j]))),
            endpoint = logic_and_right(topology_implication(
                "annulus-connector-endpoints", X, es[j], valid));
    ends[i] =
        topology_equal_chain(endpoint, logic_weaken(g, v->coordinates[i]));
  }
  return fol_exists_intro(
      v->goal, result,
      bool_implications_conjoin(
          fan, bool_implications_conjoin(
                   ends[0], bool_implications_conjoin(ends[1], ends[2]))));
}
static Theorem fan_order_last(FanInput *v, unsigned a, unsigned b, unsigned c,
                              Symbol g) {
  /* a<=b is already known. Insert c into this ordered pair. */
  Symbol le = require_real_le(topology_state),
         bc = term(le, v->angles[b], v->angles[c]),
         cb = term(le, v->angles[c], v->angles[b]),
         h = term(boolean.And, g, bc), k = term(boolean.And, g, cb);
  Theorem first = fan_sorted_finish(v, a, b, c, h), branches[2];
  Symbol ac = term(le, v->angles[a], v->angles[c]),
         ca = term(le, v->angles[c], v->angles[a]);
  branches[0] = fan_sorted_finish(v, a, c, b, term(boolean.And, k, ac));
  branches[1] = fan_sorted_finish(v, c, a, b, term(boolean.And, k, ca));
  Theorem last = logic_or_cases(
      logic_from_truth(k, real_truth(topology_state, "real-le-linear",
                                     v->angles[a], v->angles[c])),
      branches[0], branches[1]);
  return logic_or_cases(
      logic_from_truth(g, real_truth(topology_state, "real-le-linear",
                                     v->angles[b], v->angles[c])),
      first, last);
}
static Theorem square_three_arm_fan(void) {
  const char *deps[] = {"ordered-square-fan", "scaled-square-coordinates"};
  an_prepare(deps, 2);
  require_real_theorem(topology_state, real_challenge("real-le-linear"));
  FanScopes sc;
  fan_begin(&sc);
  ThmBody law = an_law("square-three-arm-fan");
  FanInput v = {.guard = law.x,
                .goal = law.y,
                .contacts = {unary(boolean.P0, Y),
                             unary(boolean.P0, unary(boolean.P1, Y)),
                             unary(boolean.P1, unary(boolean.P1, Y))}};
  Theorem given = logic_assume(v.guard), rest = logic_and_right(given),
          members = logic_and_left(rest), different = logic_and_right(rest),
          ne[3] = {logic_and_left(different),
                   logic_and_left(logic_and_right(different)),
                   logic_and_right(logic_and_right(different))};
  v.geometry = logic_and_left(given);
  for (unsigned i = 0; i < 3; ++i) {
    Theorem member = i ? (i == 1 ? logic_and_left(logic_and_right(members))
                                 : logic_and_right(logic_and_right(members)))
                       : logic_and_left(members),
            coords = topology_implication(
                "scaled-square-coordinates", X, v.contacts[i],
                bool_implications_conjoin(v.geometry, member));
    v.angles[i] =
        term(require_scaled_square_parameter(topology_state), X, v.contacts[i]);
    v.half[i] = logic_and_left(coords);
    v.coordinates[i] = logic_and_right(coords);
  }
  unsigned index = 0;
  for (unsigned i = 0; i < 3; ++i)
    for (unsigned j = i + 1; j < 3; ++j) {
      Symbol test = eq_value(v.angles[i], v.angles[j]),
             h = term(boolean.And, v.guard, test),
             loop = term(require_square_boundary_loop(topology_state),
                         boolean.False, boolean.True);
      Theorem equal = topology_guarded_argument(
          require_graph_apply(topology_state), logic_and_right(logic_assume(h)),
          loop, true);
      equal = topology_guarded_argument(
          require_plane_similarity(topology_state), equal, X, true);
      equal = topology_equal_chain(
          logic_eq_symmetry(logic_weaken(h, v.coordinates[i])),
          topology_equal_chain(equal, logic_weaken(h, v.coordinates[j])));
      v.unequal[i][j] = topology_negate_after_contradiction(logic_contradiction(
          equal, logic_weaken(h, ne[index++]), boolean.False));
      v.unequal[j][i] = fol_rewrite(
          v.unequal[i][j],
          proof_diagonal_congruence(
              boolean.Not, eq_symmetric_values(v.angles[i], v.angles[j])));
    }
  Symbol le = require_real_le(topology_state);
  Theorem a = fan_order_last(
              &v, 0, 1, 2,
              term(boolean.And, v.guard, term(le, v.angles[0], v.angles[1]))),
          b = fan_order_last(
              &v, 1, 0, 2,
              term(boolean.And, v.guard, term(le, v.angles[1], v.angles[0]))),
          result = logic_or_cases(
              logic_from_truth(v.guard,
                               real_truth(topology_state, "real-le-linear",
                                          v.angles[0], v.angles[1])),
              a, b);
  fan_end(&sc);
  return result;
}
