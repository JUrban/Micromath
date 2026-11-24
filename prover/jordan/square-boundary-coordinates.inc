#include "definitions/jordan/metric-family.h"
#include "definitions/jordan/trimming.h"
static Theorem square_boundary_loop_law(void) {
  const char *deps[] = {"rectangle-boundary-simple",
                        "rectangle-boundary-image"};
  sb_prepare(deps, 2);
  SubarcScopes scope;
  subarc_begin(&scope);
  FolFold folds[4];
  FolOperator ops[] = {{require_rectangle_boundary_loop(topology_state), 0, 2},
                       {require_square_boundary_loop(topology_state), 0, 2},
                       {require_closed_square(topology_state), 0, 2},
                       {require_open_square(topology_state), 0, 2}};
  fol_operators_begin(folds, 4, ops);
  ThmBody law = sb_law("square-boundary-loop");
  Symbol g = law.x;
  Theorem given = logic_assume(g),
          positive = logic_and_right(logic_and_right(given)),
          def = topology_opened(require_square_boundary_loop(topology_state), X,
                                Y);
  ThmBody rectangle = topology_application(
      get_thm(def)->f, require_rectangle_boundary_loop(topology_state));
  Symbol coords[] = {unary(require_complex_real_part(topology_state), X),
                     unary(require_complex_imag_part(topology_state), X)},
         sub = require_real_sub(topology_state),
         add = require_real_add(topology_state);
  Theorem types[2], orders[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol a = term(sub, coords[i], Y), b = term(add, coords[i], Y);
    types[i] = bool_implications_conjoin(
        logic_from_truth(
            g, real_truth(topology_state, "real-sub-valid", coords[i], Y)),
        logic_from_truth(
            g, real_truth(topology_state, "real-add-valid", coords[i], Y)));
    orders[i] = topology_strict_weak(
        a, coords[i], b,
        topology_subtract_positive_below(coords[i], Y, positive),
        topology_strict_to_weak(
            coords[i], b, topology_add_positive_above(coords[i], Y, positive)));
  }
  Theorem premises = bool_implications_conjoin(
      types[0], bool_implications_conjoin(
                    types[1], bool_implications_conjoin(orders[0], orders[1])));
  Theorem simple = topology_implication("rectangle-boundary-simple",
                                        rectangle.x, rectangle.y, premises);
  simple = fol_rewrite(simple, proof_diagonal_congruence(
                                   require_simple_closed_curve(topology_state),
                                   proof_symm(def)));
  Theorem image = topology_implication("rectangle-boundary-image", rectangle.x,
                                       rectangle.y, premises);
  Symbol oldBoundary =
      topology_application(get_thm(image)->y, equality_axioms.Eq).y;
  Theorem bd = topology_opened(require_square_boundary(topology_state), X, Y);
  Symbol raw = get_thm(bd)->f;
  FolFold unf[2];
  fol_unfold_begin(&unf[0], require_closed_square(topology_state));
  fol_unfold_begin(&unf[1], require_open_square(topology_state));
  Theorem alias = topology_chain(bd, fol_equal(raw, oldBoundary));
  fol_fold_end(&unf[1]);
  fol_fold_end(&unf[0]);
  image = fol_rewrite(
      image, proof_congruence(
                 equality_axioms.Eq,
                 proof_diagonal_congruence(require_curve_image(topology_state),
                                           proof_symm(def)),
                 proof_symm(alias)));
  Theorem result = bool_implications_conjoin(simple, image);
  fol_operators_end(folds, 4);
  subarc_end(&scope);
  return result;
}
static Theorem closed_curve_half_parameter(void) {
  const char *deps[] = {"half-unit-bounds"};
  /* Endpoint membership uses the shared unit recipes, without new axioms. */
  sb_prepare(deps, 1);
  SubarcScopes scope;
  subarc_begin(&scope);
  FolFold halfFold;
  fol_fold_begin(&halfFold, require_real_half_unit_interval(topology_state));
  ThmBody law = sb_law("closed-curve-half-parameter");
  Symbol g = law.x, image = require_curve_image(topology_state),
         on = require_curve_image_on(topology_state),
         unit = require_real_unit_interval(topology_state),
         at = require_graph_apply(topology_state);
  Theorem given = logic_assume(g),
          simple = fol_rewrite(
              logic_and_left(given),
              topology_opened(require_simple_closed_curve(topology_state), X,
                              X)),
          seam = logic_and_left(logic_and_right(simple));
  Theorem alias = topology_chain(topology_opened(image, X, X),
                                 proof_symm(topology_opened(on, X, unit)));
  Theorem ex =
      fol_rewrite(fol_rewrite(logic_and_right(given),
                              proof_congruence(sets.In, proof_refl(Y), alias)),
                  curve_image_member(Y, X, unit));
  Symbol t = fol_witness(get_thm(ex)->y, true);
  Theorem chosen = fol_exists_eliminate(ex), unitFact = logic_and_left(chosen),
          value = logic_eq_symmetry(logic_and_right(chosen));
  Symbol test = eq_value(t, boolean.True),
         guards[] = {test, unary(boolean.Not, test)};
  Theorem branches[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol h = term(boolean.And, g, guards[k]);
    Theorem half, point;
    Symbol index;
    if (!k) {
      index = boolean.False;
      Theorem eq = topology_guarded_argument(
          at, logic_eq_symmetry(logic_and_right(logic_assume(h))), X, true);
      point = topology_equal_chain(
          logic_weaken(h, seam),
          topology_equal_chain(eq, logic_weaken(h, value)));
      half = subarc_half_intro(
          index, subarc_real_constant(index, h),
          logic_from_truth(h, le_reflexive(index)),
          logic_from_truth(h, real_one_positive(topology_state)));
    } else {
      index = t;
      point = logic_weaken(h, value);
      half = subarc_unit_without_one(t, logic_weaken(h, unitFact),
                                     logic_and_right(logic_assume(h)));
    }
    branches[k] =
        fol_exists_intro(law.y, index, bool_implications_conjoin(half, point));
  }
  Theorem result =
      logic_or_cases(logic_from_truth(g, proof_symm(bool_or_complement(test))),
                     branches[0], branches[1]);
  fol_fold_end(&halfFold);
  subarc_end(&scope);
  return result;
}
static Theorem square_boundary_coordinates(void) {
  const char *deps[] = {"square-boundary-loop", "closed-curve-half-parameter"};
  sb_prepare(deps, 2);
  SubarcScopes scope;
  subarc_begin(&scope);
  FolFold folds[4];
  FolOperator ops[] = {
      {require_square_boundary_loop(topology_state), 0, 2},
      {require_square_boundary(topology_state), 0, 2},
      {require_square_boundary_parameter(topology_state), 0, 2},
      {require_real_half_unit_interval(topology_state), 0, 0}};
  fol_operators_begin(folds, 4, ops);
  ThmBody law = sb_law("square-boundary-coordinates");
  Symbol g = law.x, center = boolean.P0, radius = boolean.P1,
         f = term(require_square_boundary_loop(topology_state), center, radius),
         image = unary(require_curve_image(topology_state), f),
         at = require_graph_apply(topology_state),
         t = require_square_boundary_parameter(topology_state),
         half = require_real_half_unit_interval(topology_state);
  Theorem given = logic_assume(g),
          loop = topology_implication("square-boundary-loop", center, radius,
                                      logic_and_left(given)),
          simple = logic_and_left(loop);
  Theorem member = sb_member_set(logic_and_right(given), Y,
                                 logic_eq_symmetry(logic_and_right(loop)));
  Theorem ex = topology_implication("closed-curve-half-parameter", f, Y,
                                    bool_implications_conjoin(simple, member));
  Symbol witness = fol_witness(get_thm(ex)->y, true);
  Theorem choice = fol_exists_eliminate(ex);
  Theorem pd = topology_opened(t, X, Y);
  ThmBody c = topology_application(get_thm(pd)->f, quantifiers.Choice);
  Symbol choiceEx = quant_exists(c.x);
  Theorem chosen =
      fol_exists_eliminate(fol_exists_intro(choiceEx, witness, choice));
  chosen = fol_eq_rewrite_bounded(
      chosen,
      fol_predicate_congruence(topology_exact_under(g, proof_symm(pd)), c.x),
      NULL);
  Symbol all = topology_application(topology_application(law.y, boolean.And).y,
                                    boolean.And)
                   .y,
         u = fol_witness(all, false);
  ThmBody clause = topology_application(
              get_thm(fol_evaluate(u, fol_body(all, false)))->f, boolean.Impl),
          arr = topology_application(clause.y, boolean.Impl);
  Symbol h = term(boolean.And, term(boolean.And, g, clause.x), arr.x);
  Theorem equality = topology_equal_chain(
      logic_and_right(logic_assume(h)),
      logic_eq_symmetry(logic_weaken(h, logic_and_right(chosen))));
  Theorem allInj = logic_and_right(logic_and_right(fol_rewrite(
      simple,
      topology_opened(require_simple_closed_curve(topology_state), f, f))));
  Theorem eq = fol_apply_bounded(
      fol_apply_bounded(
          fol_all_eliminate(logic_weaken(h, allInj), term(boolean.Pair, u, t)),
          bool_implications_conjoin(
              logic_and_right(logic_and_left(logic_assume(h))),
              logic_weaken(h, logic_and_left(chosen))),
          NULL),
      equality, NULL);
  Theorem unique = fol_all_intro(all, logic_curry(logic_curry(eq))),
          result = bool_implications_conjoin(
              logic_and_left(chosen),
              bool_implications_conjoin(logic_and_right(chosen), unique));
  (void)image;
  (void)at;
  (void)half;
  fol_operators_end(folds, 4);
  subarc_end(&scope);
  return result;
}
