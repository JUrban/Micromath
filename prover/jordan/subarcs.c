#include "definitions/jordan/subarcs.h"
#include "subarc-internal.h"

static Theorem sa_double_not(Symbol a) {
  return proof_equation_symm(proof_instantiate(boolean.involution, a, Y));
}
static Symbol sa_pair(Symbol a, Symbol b) { return term(boolean.Pair, a, b); }
static Symbol sa_value(Symbol f, Symbol t) {
  return term(require_graph_apply(topology_state), f, t);
}
static Symbol sa_interval(Symbol a, Symbol b) {
  return term(require_real_interval(topology_state), a, b);
}
static Symbol sa_affine(Symbol f, Symbol a, Symbol b) {
  return term(require_compose_curve(topology_state), f,
              term(require_segment_parameter(topology_state), a, b));
}
static ThmBody sa_law(const char *name) {
  Symbol c =
      definition_require(topology_state, &jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c, X, Y))->f,
                              boolean.Impl);
}
Theorem subarc_unit_member(Symbol t) {
  Theorem alias = topology_chain(
      topology_opened(require_real_unit_interval(topology_state), X, Y),
      proof_symm(topology_opened(require_real_interval(topology_state),
                                 boolean.False, boolean.True)));
  return topology_chain(
      proof_congruence(sets.In, proof_refl(t), alias),
      topology_interval_member(t, boolean.False, boolean.True));
}
static Theorem subarc_fixed(Symbol t, Theorem real) {
  return fol_apply_bounded(
      logic_from_truth(get_thm(real)->x,
                       real_truth(topology_state, "real-normalize", t, t)),
      real, NULL);
}
Theorem subarc_real(Symbol t, Theorem unit) {
  return logic_and_left(fol_rewrite(unit, subarc_unit_member(t)));
}
Theorem subarc_inject(Symbol f, Symbol domain, Symbol a, Symbol b, Theorem inj,
                      Theorem am, Theorem bm, Theorem eq) {
  Theorem all = fol_rewrite(
      inj,
      topology_opened(require_graph_injective_on(topology_state), f, domain));
  return fol_apply_bounded(
      fol_apply_bounded(fol_all_eliminate(all, sa_pair(a, b)),
                        bool_implications_conjoin(am, bm), NULL),
      eq, NULL);
}
static Theorem subarc_restrict_inj(Symbol f, Symbol smaller, Symbol larger,
                                   Theorem inj, Theorem sub) {
  Symbol g = get_thm(inj)->x;
  Theorem def =
      topology_opened(require_graph_injective_on(topology_state), f, smaller);
  Symbol all = get_thm(def)->f, w = fol_witness(all, false),
         a = unary(boolean.P0, w), b = unary(boolean.P1, w);
  ThmBody at = topology_application(
              get_thm(fol_evaluate(w, fol_body(all, false)))->f, boolean.Impl),
          arrow = topology_application(at.y, boolean.Impl);
  Symbol h = term(boolean.And, term(boolean.And, g, at.x), arrow.x);
  Theorem members = logic_and_right(logic_and_left(logic_assume(h))),
          ss = logic_weaken(h, sub);
  Theorem am = topology_subset_member(a, smaller, larger, ss,
                                      logic_and_left(members)),
          bm = topology_subset_member(b, smaller, larger, ss,
                                      logic_and_right(members));
  Theorem same = subarc_inject(f, larger, a, b, logic_weaken(h, inj), am, bm,
                               logic_and_right(logic_assume(h)));
  return fol_rewrite_reverse(
      fol_all_intro(all,
                    logic_curry(logic_curry(topology_matched(same, arrow.y)))),
      def);
}

void subarc_begin(SubarcScopes *s) {
  fol_prove_constant(require_real_unit_interval(topology_state));
  fol_prove_constant(require_real_half_unit_interval(topology_state));
  topology_uniform_scopes(s->base);
  FolOperator ops[] = {{require_subarc(topology_state), 0, 2},
                       {require_parameter_span(topology_state), 0, 2},
                       {require_graph_apply(topology_state), 0, 2},
                       {require_curve_image(topology_state), 0, 1},
                       {require_curve_image_on(topology_state), 0, 2},
                       {require_compose_curve(topology_state), 0, 2},
                       {require_segment_parameter(topology_state), 0, 2},
                       {require_reversed_curve(topology_state), 0, 1},
                       {require_graph_injective_on(topology_state), 0, 2},
                       {require_plane_arc(topology_state), 0, 1},
                       {require_real_interval(topology_state), 0, 2},
                       {require_select(topology_state), 2, 2},
                       {require_simple_closed_curve(topology_state), 0, 1}};
  fol_operators_begin(s->named, 13, ops);
}
void subarc_end(SubarcScopes *s) {
  fol_operators_end(s->named, 13);
  topology_uniform_end(s->base);
}
static void sa_prepare(const char **names, size_t n) {
  for (size_t i = 0; i < n; ++i)
    require_topology_theorem(topology_state, jordan_challenge(names[i]));
}
static Theorem sa_selected(Symbol f, Symbol env, Theorem choice, bool forward,
                           bool domain) {
  Symbol a = unary(boolean.P0, env), b = unary(boolean.P1, env);
  Symbol yes = domain ? sa_interval(a, b) : sa_affine(f, a, b),
         no = domain ? sa_interval(b, a)
                     : unary(require_reversed_curve(topology_state),
                             sa_affine(f, b, a)),
         test = term(require_real_less(topology_state), a, b);
  Theorem def =
      domain ? topology_opened(require_parameter_span(topology_state), a, b)
             : topology_opened(require_subarc(topology_state), f, env);
  return topology_equal_chain(
      topology_exact_under(get_thm(choice)->x, def),
      bool_implication_transitive(
          choice, topology_paste_selection(test, yes, no, forward)));
}
static Theorem sa_affine_endpoints(Symbol f, Symbol a, Symbol b, Theorem ar,
                                   Theorem br) {
  Symbol g = get_thm(ar)->x,
         parameter = term(require_segment_parameter(topology_state), a, b);
  Theorem ends = logic_from_truth(
              g, topology_truth("segment-parameter-endpoints", a, b)),
          real[] = {ar, br}, out[2];
  Symbol ts[] = {boolean.False, boolean.True}, vs[] = {a, b};
  for (unsigned i = 0; i < 2; ++i) {
    Theorem tr = logic_from_truth(
        g, real_truth(topology_state, "real-normalize-valid", ts[i], ts[i]));
    Theorem norm =
        i ? real_one_normalized(topology_state) : topology_zero_normalized();
    tr = fol_rewrite(
        tr, proof_diagonal_congruence(require_real(topology_state), norm));
    Theorem value = topology_implication("compose-value", sa_pair(f, parameter),
                                         ts[i], tr),
            endpoint = topology_equal_chain(i ? logic_and_right(ends)
                                              : logic_and_left(ends),
                                            subarc_fixed(vs[i], real[i]));
    out[i] = topology_equal_chain(
        value, topology_guarded_argument(require_graph_apply(topology_state),
                                         endpoint, f, true));
  }
  return bool_implications_conjoin(out[0], out[1]);
}
static Theorem interval_arc(void) {
  const char *deps[] = {"continuous-compose",
                        "segment-parameter-continuous",
                        "segment-parameter-injective",
                        "segment-parameter-range",
                        "compose-value",
                        "interval-weak-bounds"};
  sa_prepare(deps, 6);
  SubarcScopes s;
  subarc_begin(&s);
  ThmBody law = sa_law("interval-arc");
  Symbol g = law.x, a = unary(boolean.P0, Y), b = unary(boolean.P1, Y),
         parameter = term(require_segment_parameter(topology_state), a, b),
         curve = sa_affine(X, a, b), domain = sa_interval(a, b),
         unit = require_real_unit_interval(topology_state),
         reals = require_real_set(topology_state);
  Theorem given = logic_assume(g), cont = logic_and_left(given),
          rest = logic_and_right(given), inj = logic_and_left(rest),
          strict = logic_and_right(rest),
          order = topology_strict_to_weak(a, b, strict);
  cont = topology_implication(
      "continuous-compose", X, parameter,
      bool_implications_conjoin(
          cont, logic_from_truth(
                    g, topology_truth("segment-parameter-continuous", a, b))));
  Theorem parameterInj =
              topology_implication("segment-parameter-injective", a, b, strict),
          def = topology_opened(require_graph_injective_on(topology_state),
                                curve, unit);
  Symbol all = get_thm(def)->f, w = fol_witness(all, false),
         t[] = {unary(boolean.P0, w), unary(boolean.P1, w)};
  ThmBody at = topology_application(
              get_thm(fol_evaluate(w, fol_body(all, false)))->f, boolean.Impl),
          arrow = topology_application(at.y, boolean.Impl);
  Symbol h = term(boolean.And, term(boolean.And, g, at.x), arrow.x);
  Theorem members = logic_and_right(logic_and_left(logic_assume(h))),
          tm[] = {logic_and_left(members), logic_and_right(members)}, ranges[2],
          values[2], types[2];
  Symbol v[] = {sa_value(parameter, t[0]), sa_value(parameter, t[1])};
  for (unsigned i = 0; i < 2; ++i) {
    Theorem tr = subarc_real(t[i], tm[i]);
    types[i] = fol_rewrite_reverse(
        tr, real_equation(topology_state, "real-set-membership", t[i], t[i]));
    values[i] =
        topology_implication("compose-value", sa_pair(X, parameter), t[i], tr);
    Theorem range =
        topology_implication("segment-parameter-range", Y, t[i], tm[i]);
    Symbol lo = term(require_real_min(topology_state), a, b),
           hi = term(require_real_max(topology_state), a, b);
    Theorem vr = logic_and_left(
                fol_rewrite(range, topology_interval_member(v[i], lo, hi))),
            ord = logic_weaken(h, order);
    Theorem bounds = bool_implications_conjoin(
        bool_implications_conjoin(logic_from_truth(h, le_reflexive(a)), ord),
        bool_implications_conjoin(ord, logic_from_truth(h, le_reflexive(b))));
    bounds = topology_implication("interval-weak-bounds", Y, sa_pair(v[i], Y),
                                  bool_implications_conjoin(range, bounds));
    ranges[i] = fol_rewrite_reverse(bool_implications_conjoin(vr, bounds),
                                    topology_interval_member(v[i], a, b));
  }
  Theorem same = topology_equal_chain(
      topology_equal_chain(logic_eq_symmetry(values[0]),
                           logic_and_right(logic_assume(h))),
      values[1]);
  same = subarc_inject(X, domain, v[0], v[1], logic_weaken(h, inj), ranges[0],
                       ranges[1], same);
  same = subarc_inject(parameter, reals, t[0], t[1],
                       logic_weaken(h, parameterInj), types[0], types[1], same);
  Theorem injection = fol_rewrite_reverse(
      fol_all_intro(all,
                    logic_curry(logic_curry(topology_matched(same, arrow.y)))),
      def);
  Theorem result = fol_rewrite_reverse(
      bool_implications_conjoin(cont, injection),
      topology_opened(require_plane_arc(topology_state), curve, curve));
  subarc_end(&s);
  return result;
}
static Theorem subarc_endpoints(void) {
  const char *deps[] = {"segment-parameter-endpoints", "compose-value",
                        "reversed-endpoints"};
  sa_prepare(deps, 3);
  SubarcScopes s;
  subarc_begin(&s);
  ThmBody law = sa_law("subarc-endpoints");
  Symbol g = law.x, a = unary(boolean.P0, Y), b = unary(boolean.P1, Y),
         test = term(require_real_less(topology_state), a, b),
         choices[] = {test, unary(boolean.Not, test)};
  Theorem branches[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol h = term(boolean.And, g, choices[k]), u = k ? b : a, v = k ? a : b;
    Theorem parts = logic_weaken(h, logic_assume(g)),
            ar = k ? logic_and_right(parts) : logic_and_left(parts),
            br = k ? logic_and_left(parts) : logic_and_right(parts),
            ends = sa_affine_endpoints(X, u, v, ar, br);
    if (k) {
      Theorem rev = logic_from_truth(
          h, topology_truth("reversed-endpoints", sa_affine(X, u, v), Y));
      ends = bool_implications_conjoin(
          topology_equal_chain(logic_and_left(rev), logic_and_right(ends)),
          topology_equal_chain(logic_and_right(rev), logic_and_left(ends)));
    }
    Theorem select =
                sa_selected(X, Y, logic_and_right(logic_assume(h)), !k, false),
            left = topology_equal_chain(
                topology_guarded_argument(require_graph_apply(topology_state),
                                          select, boolean.False, false),
                logic_and_left(ends)),
            right = topology_equal_chain(
                topology_guarded_argument(require_graph_apply(topology_state),
                                          select, boolean.True, false),
                logic_and_right(ends));
    branches[k] =
        topology_matched(bool_implications_conjoin(left, right), law.y);
  }
  Theorem result =
      logic_or_cases(logic_from_truth(g, proof_symm(bool_or_complement(test))),
                     branches[0], branches[1]);
  subarc_end(&s);
  return result;
}
static Theorem subarc_image(void) {
  const char *deps[] = {"interval-composed-image", "reversed-image"};
  sa_prepare(deps, 2);
  SubarcScopes s;
  subarc_begin(&s);
  Symbol a = unary(boolean.P0, Y), b = unary(boolean.P1, Y),
         lt = require_real_less(topology_state), test = term(lt, a, b),
         choices[] = {test, unary(boolean.Not, test)},
         image = require_curve_image(topology_state);
  Theorem branches[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol g = term(boolean.And, boolean.True, choices[k]);
    Theorem choice = logic_and_right(logic_assume(g)),
            order = k ? fol_rewrite(
                            fol_rewrite(choice, proof_diagonal_congruence(
                                                    boolean.Not,
                                                    topology_opened(lt, a, b))),
                            sa_double_not(
                                term(require_real_le(topology_state), b, a)))
                      : topology_strict_to_weak(a, b, choice);
    Theorem eq = topology_implication("interval-composed-image", X,
                                      k ? sa_pair(b, a) : Y, order);
    if (k)
      eq = topology_equal_chain(
          logic_from_truth(
              g, topology_truth("reversed-image", sa_affine(X, b, a), Y)),
          eq);
    Theorem selected = sa_selected(X, Y, choice, !k, false);
    eq = topology_equal_chain(
        fol_object_congruence(selected, unary(image, context.Bvar0)), eq);
    Theorem span = sa_selected(X, Y, choice, !k, true);
    eq = topology_equal_chain(
        eq, topology_guarded_argument(require_curve_image_on(topology_state),
                                      logic_eq_symmetry(span), X, true));
    branches[k] = eq;
  }
  Theorem result = logic_close(logic_or_cases(
      logic_from_truth(boolean.True, proof_symm(bool_or_complement(test))),
      branches[0], branches[1]));
  subarc_end(&s);
  return result;
}
static Theorem arc_subarc(void) {
  const char *deps[] = {"interval-arc", "interval-contained", "arc-reversed"};
  sa_prepare(deps, 3);
  SubarcScopes s;
  subarc_begin(&s);
  ThmBody law = sa_law("arc-subarc");
  Symbol g = law.x, a = unary(boolean.P0, Y), b = unary(boolean.P1, Y),
         lt = require_real_less(topology_state),
         choices[] = {term(lt, a, b), term(lt, b, a)},
         unit = require_real_unit_interval(topology_state);
  Theorem given = logic_assume(g),
          parts = fol_rewrite(
              logic_and_left(given),
              topology_opened(require_plane_arc(topology_state), X, X)),
          members = logic_and_left(logic_and_right(given)),
          cases = logic_and_right(logic_and_right(given)), branches[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol h = term(boolean.And, g, choices[k]), u = k ? b : a, v = k ? a : b,
           interval = sa_interval(u, v);
    Theorem um = fol_rewrite(logic_weaken(h, k ? logic_and_right(members)
                                               : logic_and_left(members)),
                             subarc_unit_member(u)),
            vm = fol_rewrite(logic_weaken(h, k ? logic_and_left(members)
                                               : logic_and_right(members)),
                             subarc_unit_member(v));
    Theorem sub = topology_implication(
        "interval-contained", sa_pair(boolean.False, boolean.True),
        sa_pair(u, v),
        bool_implications_conjoin(logic_and_left(logic_and_right(um)),
                                  logic_and_right(logic_and_right(vm))));
    Theorem alias =
        topology_chain(topology_opened(require_real_interval(topology_state),
                                       boolean.False, boolean.True),
                       proof_symm(topology_opened(unit, X, Y)));
    sub = fol_rewrite(
        sub, proof_congruence(sets.Subset, proof_refl(interval), alias));
    Theorem inj = subarc_restrict_inj(X, interval, unit,
                                      logic_weaken(h, logic_and_right(parts)),
                                      sub),
            strict = logic_and_right(logic_assume(h)),
            arc = topology_implication(
                "interval-arc", X, sa_pair(u, v),
                bool_implications_conjoin(
                    logic_weaken(h, logic_and_left(parts)),
                    bool_implications_conjoin(inj, strict)));
    if (k)
      arc = topology_implication("arc-reversed", sa_affine(X, u, v), Y, arc);
    Theorem choice = strict;
    if (k) {
      choice = fol_rewrite(topology_strict_to_weak(b, a, strict),
                           proof_symm(sa_double_not(
                               term(require_real_le(topology_state), b, a))));
      choice = fol_rewrite_reverse(
          choice,
          proof_diagonal_congruence(boolean.Not, topology_opened(lt, a, b)));
    }
    Theorem selected = sa_selected(X, Y, choice, !k, false);
    branches[k] = fol_eq_rewrite_bounded(
        arc,
        fol_predicate_congruence(
            logic_eq_symmetry(selected),
            unary(require_plane_arc(topology_state), context.Bvar0)),
        NULL);
  }
  Theorem result = logic_or_cases(cases, branches[0], branches[1]);
  subarc_end(&s);
  return result;
}

static Theorem parameter_span_endpoints(void) {
  const char *deps[] = {"interval-endpoints"};
  sa_prepare(deps, 1);
  SubarcScopes s;
  subarc_begin(&s);
  Symbol g = term(boolean.And, unary(require_real(topology_state), X),
                  unary(require_real(topology_state), Y)),
         lt = require_real_less(topology_state), test = term(lt, X, Y),
         choices[] = {test, unary(boolean.Not, test)};
  Theorem branches[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol h = term(boolean.And, g, choices[k]), a = k ? Y : X, b = k ? X : Y;
    Theorem choice = logic_and_right(logic_assume(h)),
            order = k ? fol_rewrite(
                            fol_rewrite(choice, proof_diagonal_congruence(
                                                    boolean.Not,
                                                    topology_opened(lt, X, Y))),
                            sa_double_not(
                                term(require_real_le(topology_state), Y, X)))
                      : topology_strict_to_weak(X, Y, choice),
            ends = topology_implication("interval-endpoints", a, b, order),
            real = logic_weaken(h, logic_assume(g)), out[2];
    Symbol vals[] = {X, Y};
    Theorem select =
        sa_selected(boolean.False, sa_pair(X, Y), choice, !k, true);
    for (unsigned i = 0; i < 2; ++i) {
      Theorem member = (i == k) ? logic_and_left(ends) : logic_and_right(ends);
      Theorem eq =
          logic_eq_congruence(sets.In,
                              subarc_fixed(vals[i], i ? logic_and_right(real)
                                                      : logic_and_left(real)),
                              logic_eq_symmetry(select));
      out[i] = fol_eq_rewrite_bounded(member, eq, NULL);
    }
    branches[k] = bool_implications_conjoin(out[0], out[1]);
  }
  Theorem result =
      logic_or_cases(logic_from_truth(g, proof_symm(bool_or_complement(test))),
                     branches[0], branches[1]);
  subarc_end(&s);
  return result;
}
static Theorem subarc_image_member(Symbol p, Symbol f, Symbol domain, Symbol t,
                                   Theorem member, Theorem value) {
  Theorem eq = curve_image_member(p, f, domain);
  return fol_rewrite_reverse(
      fol_exists_intro(get_thm(eq)->f, t,
                       bool_implications_conjoin(member, value)),
      eq);
}
Theorem subarc_pair_member(Symbol p, Symbol a, Symbol b, Theorem equal,
                           bool second) {
  return fol_rewrite_reverse(
      logic_or_intro(equal, eq_value(p, second ? a : b), second),
      set_upair_membership(p, a, b));
}
static Theorem curve_image_delete_pair(void) {
  /* This is a graph/image lemma, not a real-arithmetic proof. Do not prepare
   * interval or arc context laws merely to transport its set expressions. */
  FolFold folds[4];
  FolOperator ops[] = {{require_graph_apply(topology_state), 0, 2},
                       {require_curve_image_on(topology_state), 0, 2},
                       {require_graph_injective_on(topology_state), 0, 2},
                       {require_select(topology_state), 2, 2}};
  fol_operators_begin(folds, 4, ops);
  ThmBody law = sa_law("curve-image-delete-pair");
  Symbol g = law.x, f = boolean.P0, domain = boolean.P1,
         a = unary(boolean.P0, Y), b = unary(boolean.P1, Y),
         ends = set_upair(a, b),
         values = set_upair(sa_value(f, a), sa_value(f, b)),
         small = set_difference(domain, ends),
         image = term(require_curve_image_on(topology_state), f, domain),
         left = term(require_curve_image_on(topology_state), f, small),
         right = set_difference(image, values);
  Theorem given = logic_assume(g), inj = logic_and_left(given),
          endmem[] = {logic_and_left(logic_and_right(given)),
                      logic_and_right(logic_and_right(given))},
          directions[2];
  Symbol endpoints[] = {a, b};
  for (unsigned direction = 0; direction < 2; ++direction) {
    Symbol from = direction ? right : left, to = direction ? left : right,
           p = set_subset_witness(from, to),
           h = term(boolean.And, g, set_in(p, from));
    Theorem input = logic_and_right(logic_assume(h)), missing = 0;
    if (direction) {
      input = fol_rewrite(input, set_difference_membership(p, image, values));
      missing = logic_and_right(input);
      input = logic_and_left(input);
    }
    Theorem ex = fol_rewrite(
        input, curve_image_member(p, f, direction ? domain : small));
    Symbol t = fol_witness(get_thm(ex)->y, true);
    Theorem chosen = fol_exists_eliminate(ex), tm = logic_and_left(chosen),
            pv = logic_and_right(chosen);
    if (!direction) {
      tm = fol_rewrite(tm, set_difference_membership(t, domain, ends));
      missing = logic_and_right(tm);
      tm = logic_and_left(tm);
    }
    Symbol forbidden = direction ? set_in(t, ends) : set_in(p, values),
           bad = term(boolean.And, h, forbidden);
    Theorem cases = fol_rewrite(
        logic_and_right(logic_assume(bad)),
        direction ? set_upair_membership(t, a, b)
                  : set_upair_membership(p, sa_value(f, a), sa_value(f, b)));
    ThmBody disj = topology_application(get_thm(cases)->y, boolean.Or);
    Symbol alternatives[] = {disj.x, disj.y};
    Theorem branches[2];
    for (unsigned k = 0; k < 2; ++k) {
      Symbol local = term(boolean.And, bad, alternatives[k]);
      Theorem eq = logic_and_right(logic_assume(local)), hit;
      if (direction) {
        eq = topology_equal_chain(
            logic_weaken(local, pv),
            topology_guarded_argument(require_graph_apply(topology_state), eq,
                                      f, true));
        hit = subarc_pair_member(p, sa_value(f, a), sa_value(f, b), eq, k != 0);
      } else {
        eq = topology_equal_chain(logic_eq_symmetry(logic_weaken(local, pv)),
                                  eq);
        eq = subarc_inject(f, domain, t, endpoints[k], logic_weaken(local, inj),
                           logic_weaken(local, tm),
                           logic_weaken(local, endmem[k]), eq);
        hit = subarc_pair_member(t, a, b, eq, k != 0);
      }
      branches[k] =
          logic_contradiction(hit, logic_weaken(local, missing), boolean.False);
    }
    Theorem absent = topology_negate_after_contradiction(
                logic_or_cases(cases, branches[0], branches[1])),
            result;
    if (direction) {
      tm = fol_rewrite_reverse(bool_implications_conjoin(tm, absent),
                               set_difference_membership(t, domain, ends));
      result = subarc_image_member(p, f, small, t, tm, pv);
    } else {
      result = subarc_image_member(p, f, domain, t, tm, pv);
      result = fol_rewrite_reverse(bool_implications_conjoin(result, absent),
                                   set_difference_membership(p, image, values));
    }
    directions[direction] = set_subset_intro(from, to, logic_curry(result));
  }
  Theorem result =
      fol_rewrite(bool_implications_conjoin(directions[0], directions[1]),
                  set_extensionality(left, right));
  fol_operators_end(folds, 4);
  return result;
}
static Theorem subarc_interior_image(void) {
  const char *deps[] = {"subarc-image", "subarc-endpoints",
                        "parameter-span-endpoints", "curve-image-delete-pair"};
  sa_prepare(deps, 4);
  SubarcScopes s;
  subarc_begin(&s);
  ThmBody law = sa_law("subarc-interior-image");
  Symbol g = law.x, a = unary(boolean.P0, Y), b = unary(boolean.P1, Y),
         domain = term(require_parameter_span(topology_state), a, b);
  Theorem given = logic_assume(g), real = logic_and_left(given),
          mem = topology_implication("parameter-span-endpoints", a, b, real),
          eq = topology_implication(
              "curve-image-delete-pair", sa_pair(X, domain), Y,
              bool_implications_conjoin(logic_and_right(given), mem)),
          ends = topology_implication("subarc-endpoints", X, Y, real);
  Theorem values = fol_object_congruence(
              logic_eq_congruence(boolean.Pair, logic_and_left(ends),
                                  logic_and_right(ends)),
              set_upair(unary(boolean.P0, context.Bvar0),
                        unary(boolean.P1, context.Bvar0))),
          image = logic_from_truth(g, topology_truth("subarc-image", X, Y));
  Symbol B = context.Bvar0;
  Theorem change = fol_object_congruence(
      logic_eq_congruence(boolean.Pair, image, values),
      set_difference(unary(boolean.P0, B), unary(boolean.P1, B)));
  Theorem result = topology_equal_chain(change, logic_eq_symmetry(eq));
  subarc_end(&s);
  return result;
}

Theorem subarc_real_constant(Symbol x, Symbol g) {
  Theorem t = logic_from_truth(
      g, real_truth(topology_state, "real-normalize-valid", x, x));
  return fol_rewrite(
      t, proof_diagonal_congruence(require_real(topology_state),
                                   x == boolean.True
                                       ? real_one_normalized(topology_state)
                                       : topology_zero_normalized()));
}
Theorem subarc_antisymmetric(Symbol a, Symbol b, Theorem ar, Theorem br,
                             Theorem ab, Theorem ba) {
  Theorem eq =
      fol_rewrite(bool_implications_conjoin(ab, ba),
                  real_equation(topology_state, "real-le-antisymmetric", a, b));
  return topology_equal_chain(
      topology_equal_chain(logic_eq_symmetry(subarc_fixed(a, ar)), eq),
      subarc_fixed(b, br));
}
Theorem subarc_strict_from_unequal(Symbol a, Symbol b, Theorem ar, Theorem br,
                                   Theorem ab, Theorem ne) {
  Symbol g = get_thm(ab)->x, op = require_real_le(topology_state),
         bad = term(boolean.And, g, term(op, b, a));
  Theorem eq = subarc_antisymmetric(
      a, b, logic_weaken(bad, ar), logic_weaken(bad, br), logic_weaken(bad, ab),
      logic_and_right(logic_assume(bad)));
  Theorem no = topology_negate_after_contradiction(
      logic_contradiction(eq, logic_weaken(bad, ne), boolean.False));
  return fol_rewrite_reverse(
      no, topology_opened(require_real_less(topology_state), a, b));
}
static Theorem subarc_half_member(Symbol t) {
  Symbol half = require_real_half_unit_interval(topology_state);
  Theorem def = topology_opened(half, X, Y);
  ThmBody sel =
      topology_application(get_thm(def)->f, require_select(topology_state));
  Theorem law = topology_chain(proof_congruence(sets.In, proof_refl(t), def),
                               set_select_membership(t, sel.x, sel.y));
  return topology_chain(law, proof_congruence(boolean.And,
                                              proof_refl(set_in(t, sel.x)),
                                              fol_evaluate(t, sel.y)));
}
Theorem subarc_half_parts(Symbol t, Theorem member) {
  Theorem parts = fol_rewrite(member, subarc_half_member(t));
  return bool_implications_conjoin(
      fol_rewrite(logic_and_left(parts),
                  real_equation(topology_state, "real-set-membership", t, t)),
      logic_and_right(parts));
}
Theorem subarc_half_intro(Symbol t, Theorem real, Theorem low, Theorem high) {
  Theorem member = fol_rewrite_reverse(
      real, real_equation(topology_state, "real-set-membership", t, t));
  return fol_rewrite_reverse(
      bool_implications_conjoin(member, bool_implications_conjoin(low, high)),
      subarc_half_member(t));
}
Theorem subarc_unit_without_one(Symbol t, Theorem unit, Theorem ne) {
  Symbol g = get_thm(unit)->x;
  Theorem parts = fol_rewrite(unit, subarc_unit_member(t)),
          real = logic_and_left(parts), bounds = logic_and_right(parts),
          strict = subarc_strict_from_unequal(
              t, boolean.True, real, subarc_real_constant(boolean.True, g),
              logic_and_right(bounds), ne);
  return subarc_half_intro(t, real, logic_and_left(bounds), strict);
}
static Theorem closed_curve_parameter_equality(void) {
  const char *deps[] = {"interval-endpoints"};
  sa_prepare(deps, 1);
  require_real_theorem(topology_state, real_challenge("real-le-antisymmetric"));
  real_one_positive(topology_state);
  SubarcScopes s;
  subarc_begin(&s);
  ThmBody law = sa_law("closed-curve-parameter-equality");
  Symbol g = law.x, a = unary(boolean.P0, Y), b = unary(boolean.P1, Y),
         ea = eq_value(a, boolean.True), eb = eq_value(b, boolean.True),
         half = require_real_half_unit_interval(topology_state);
  Theorem given = logic_assume(g),
          closed = fol_rewrite(
              logic_and_left(given),
              topology_opened(require_simple_closed_curve(topology_state), X,
                              X)),
          rest = logic_and_right(given), members = logic_and_left(rest),
          equal = logic_and_right(rest),
          closing = logic_and_left(logic_and_right(closed)),
          inject = fol_rewrite_reverse(
              logic_and_right(logic_and_right(closed)),
              topology_opened(require_graph_injective_on(topology_state), X,
                              half));
  Theorem outer[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol h = term(boolean.And, g, i ? unary(boolean.Not, ea) : ea);
    Theorem inner[2];
    for (unsigned j = 0; j < 2; ++j) {
      Symbol local = term(boolean.And, h, j ? unary(boolean.Not, eb) : eb),
             x = i ? a : boolean.False, y = j ? b : boolean.False;
      Theorem ca = logic_weaken(local, logic_and_right(logic_assume(h))),
              cb = logic_and_right(logic_assume(local)), xm, ym, va, vb;
      Theorem zero = subarc_half_intro(
          boolean.False, subarc_real_constant(boolean.False, local),
          logic_from_truth(local, le_reflexive(boolean.False)),
          logic_from_truth(local, real_one_positive(topology_state)));
      xm = i ? subarc_unit_without_one(
                   a, logic_weaken(local, logic_and_left(members)), ca)
             : zero;
      ym = j ? subarc_unit_without_one(
                   b, logic_weaken(local, logic_and_right(members)), cb)
             : zero;
      va = i ? logic_from_truth(local,
                                proof_equation(eq_reflexive(sa_value(X, a))))
             : topology_equal_chain(
                   topology_guarded_argument(
                       require_graph_apply(topology_state), ca, X, true),
                   logic_eq_symmetry(logic_weaken(local, closing)));
      vb = j ? logic_from_truth(local,
                                proof_equation(eq_reflexive(sa_value(X, b))))
             : topology_equal_chain(
                   topology_guarded_argument(
                       require_graph_apply(topology_state), cb, X, true),
                   logic_eq_symmetry(logic_weaken(local, closing)));
      Theorem same =
          topology_equal_chain(topology_equal_chain(logic_eq_symmetry(va),
                                                    logic_weaken(local, equal)),
                               vb);
      same = subarc_inject(X, half, x, y, logic_weaken(local, inject), xm, ym,
                           same);
      Theorem answer;
      ThmBody disj = topology_application(law.y, boolean.Or),
              ends = topology_application(disj.y, boolean.Or);
      if (i && j)
        answer = logic_or_intro(same, disj.y, false);
      else if (!i && !j)
        answer = logic_or_intro(topology_equal_chain(ca, logic_eq_symmetry(cb)),
                                disj.y, false);
      else {
        Theorem both =
            i ? bool_implications_conjoin(same, cb)
              : bool_implications_conjoin(ca, logic_eq_symmetry(same));
        Theorem which = logic_or_intro(both, i ? ends.y : ends.x, !i);
        answer = logic_or_intro(which, disj.x, true);
      }
      inner[j] = topology_matched(answer, law.y);
    }
    outer[i] =
        logic_or_cases(logic_from_truth(h, proof_symm(bool_or_complement(eb))),
                       inner[0], inner[1]);
  }
  Theorem result =
      logic_or_cases(logic_from_truth(g, proof_symm(bool_or_complement(ea))),
                     outer[0], outer[1]);
  subarc_end(&s);
  return result;
}

Theorem subarc_interval_unit_subset(Symbol a, Symbol b, Theorem am,
                                    Theorem bm) {
  Symbol interval = sa_interval(a, b),
         unit = require_real_unit_interval(topology_state);
  Theorem ap = fol_rewrite(am, subarc_unit_member(a)),
          bp = fol_rewrite(bm, subarc_unit_member(b));
  Theorem sub = topology_implication(
      "interval-contained", sa_pair(boolean.False, boolean.True), sa_pair(a, b),
      bool_implications_conjoin(logic_and_left(logic_and_right(ap)),
                                logic_and_right(logic_and_right(bp))));
  Theorem alias =
      topology_chain(topology_opened(require_real_interval(topology_state),
                                     boolean.False, boolean.True),
                     proof_symm(topology_opened(unit, X, Y)));
  return fol_rewrite(
      sub, proof_congruence(sets.Subset, proof_refl(interval), alias));
}
static Theorem closed_interval_arc(void) {
  const char *deps[] = {"closed-curve-parameter-equality", "interval-arc",
                        "interval-contained"};
  sa_prepare(deps, 3);
  SubarcScopes s;
  subarc_begin(&s);
  ThmBody law = sa_law("closed-interval-arc");
  Symbol g = law.x, a = unary(boolean.P0, Y), b = unary(boolean.P1, Y),
         domain = sa_interval(a, b),
         unit = require_real_unit_interval(topology_state),
         lt = require_real_less(topology_state),
         le = require_real_le(topology_state);
  Theorem given = logic_assume(g), closed = logic_and_left(given),
          rest = logic_and_right(given), ends = logic_and_left(rest),
          proper = logic_and_right(rest), strict = logic_and_left(proper),
          avoid = logic_and_right(proper),
          sub = subarc_interval_unit_subset(a, b, logic_and_left(ends),
                                            logic_and_right(ends));
  Theorem def =
      topology_opened(require_graph_injective_on(topology_state), X, domain);
  Symbol all = get_thm(def)->f, w = fol_witness(all, false),
         u = unary(boolean.P0, w), v = unary(boolean.P1, w);
  ThmBody at = topology_application(
              get_thm(fol_evaluate(w, fol_body(all, false)))->f, boolean.Impl),
          arrow = topology_application(at.y, boolean.Impl);
  Symbol h = term(boolean.And, term(boolean.And, g, at.x), arrow.x);
  Theorem members = logic_and_right(logic_and_left(logic_assume(h))),
          m[] = {logic_and_left(members), logic_and_right(members)},
          ss = logic_weaken(h, sub);
  Theorem um = topology_subset_member(u, domain, unit, ss, m[0]),
          vm = topology_subset_member(v, domain, unit, ss, m[1]);
  Theorem cases = topology_implication(
      "closed-curve-parameter-equality", X, sa_pair(u, v),
      bool_implications_conjoin(
          logic_weaken(h, closed),
          bool_implications_conjoin(bool_implications_conjoin(um, vm),
                                    logic_and_right(logic_assume(h)))));
  ThmBody alternatives = topology_application(get_thm(cases)->y, boolean.Or),
          cross = topology_application(alternatives.y, boolean.Or);
  Symbol hcross = term(boolean.And, h, alternatives.y),
         c[] = {cross.x, cross.y};
  Theorem branches[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol bad = term(boolean.And, hcross, c[k]);
    Theorem pairEq = logic_and_right(logic_assume(bad));
    Symbol disj[] = {term(lt, boolean.False, a), term(lt, b, boolean.True)};
    Theorem branch[2];
    for (unsigned j = 0; j < 2; ++j) {
      Symbol local = term(boolean.And, bad, disj[j]);
      unsigned ix = j ? (k ? 0 : 1) : (k ? 1 : 0);
      Symbol t = ix ? v : u;
      Theorem bounds = logic_and_right(
                  fol_rewrite(logic_weaken(local, m[ix]),
                              topology_interval_member(t, a, b))),
              eq = logic_weaken(local, ix ? logic_and_right(pairEq)
                                          : logic_and_left(pairEq)),
              weak = j ? logic_and_right(bounds) : logic_and_left(bounds);
      weak = fol_eq_rewrite_bounded(
          weak, topology_guarded_argument(le, eq, j ? b : a, !j), NULL);
      Theorem no = fol_rewrite(
          logic_and_right(logic_assume(local)),
          topology_opened(lt, j ? b : boolean.False, j ? boolean.True : a));
      branch[j] = logic_contradiction(weak, no, arrow.y);
    }
    branches[k] =
        logic_or_cases(logic_weaken(bad, avoid), branch[0], branch[1]);
  }
  Theorem crossed = logic_or_cases(logic_and_right(logic_assume(hcross)),
                                   branches[0], branches[1]);
  Theorem same = logic_or_cases(
      cases,
      logic_and_right(logic_assume(term(boolean.And, h, alternatives.x))),
      crossed);
  Theorem inj = fol_rewrite_reverse(
      fol_all_intro(all,
                    logic_curry(logic_curry(topology_matched(same, arrow.y)))),
      def);
  Theorem continuous = logic_and_left(fol_rewrite(
              closed, topology_opened(
                          require_simple_closed_curve(topology_state), X, X))),
          arc = topology_implication(
              "interval-arc", X, Y,
              bool_implications_conjoin(
                  continuous, bool_implications_conjoin(inj, strict))),
          selected = sa_selected(X, Y, strict, true, false);
  Theorem result = fol_eq_rewrite_bounded(
      arc,
      fol_predicate_congruence(
          logic_eq_symmetry(selected),
          unary(require_plane_arc(topology_state), context.Bvar0)),
      NULL);
  subarc_end(&s);
  return result;
}

Theorem subarc_unit_intro(Symbol t, Theorem real, Theorem low, Theorem high) {
  return fol_rewrite_reverse(
      bool_implications_conjoin(real, bool_implications_conjoin(low, high)),
      subarc_unit_member(t));
}
Theorem subarc_unit_endpoint(Symbol t, Symbol g) {
  Theorem order = topology_strict_to_weak(
              boolean.False, boolean.True,
              logic_from_truth(g, real_one_positive(topology_state))),
          same = logic_from_truth(g, le_reflexive(t));
  return subarc_unit_intro(t, subarc_real_constant(t, g),
                           t == boolean.False ? same : order,
                           t == boolean.False ? order : same);
}
Theorem subarc_selected_image(Symbol f, Symbol a, Symbol b,
                                    Theorem condition, bool increasing) {
  Symbol g = get_thm(condition)->x,
         interval = require_real_interval(topology_state),
         span = require_parameter_span(topology_state),
         forward = term(interval, a, b), back = term(interval, b, a),
         test = term(require_real_less(topology_state), a, b);
  Theorem choice = topology_equal_chain(
      topology_exact_under(g, topology_opened(span, a, b)),
      bool_implication_transitive(
          condition,
          topology_paste_selection(test, forward, back, increasing)));
  return topology_equal_chain(
      logic_from_truth(g, topology_truth("subarc-image", f, sa_pair(a, b))),
      topology_guarded_argument(require_curve_image_on(topology_state), choice,
                                f, true));
}
Theorem subarc_ordered_image(Symbol f, Symbol a, Symbol b,
                                    Theorem order) {
  Symbol g = get_thm(order)->x, pair = sa_pair(a, b);
  Theorem eq = logic_from_truth(g, topology_truth("subarc-image", f, pair)),
          span = sa_selected(f, pair, order, true, true);
  return topology_equal_chain(
      eq, topology_guarded_argument(require_curve_image_on(topology_state),
                                    span, f, true));
}
/* Terminal and initial restrictions share only the seam. The comparison is
 * performed in parameter space, using one closed-curve collision theorem. */
static Theorem sa_wrap_intersection(Symbol f, Symbol a, Symbol b,
                                    Theorem closed, Theorem am, Theorem bm,
                                    Theorem ab, Theorem positive,
                                    Theorem tailImage, Theorem headImage) {
  Symbol g = get_thm(closed)->x,
         unit = require_real_unit_interval(topology_state),
         image = require_curve_image(topology_state),
         tail =
             term(require_subarc(topology_state), f, sa_pair(b, boolean.True)),
         head =
             term(require_subarc(topology_state), f, sa_pair(boolean.False, a)),
         left = unary(image, tail), right = unary(image, head),
         both = set_intersect2(left, right),
         target = set_singleton(sa_value(f, boolean.True)),
         z = set_subset_witness(both, target),
         h = term(boolean.And, g, set_in(z, both)),
         domains[] = {sa_interval(b, boolean.True),
                      sa_interval(boolean.False, a)};
  Theorem subsets[] = {
      subarc_interval_unit_subset(b, boolean.True, bm,
                                  subarc_unit_endpoint(boolean.True, g)),
      subarc_interval_unit_subset(boolean.False, a,
                                  subarc_unit_endpoint(boolean.False, g), am)};
  Theorem mem = fol_rewrite(logic_and_right(logic_assume(h)),
                            set_intersection_membership(z, left, right)),
          ms[] = {logic_and_left(mem), logic_and_right(mem)},
          equations[] = {tailImage, headImage}, parts[2];
  Symbol t[2];
  for (unsigned i = 0; i < 2; ++i) {
    Theorem member = fol_eq_rewrite_bounded(
                ms[i],
                topology_guarded_argument(
                    sets.In, logic_weaken(h, equations[i]), z, true),
                NULL),
            ex = fol_rewrite(member, curve_image_member(z, f, domains[i]));
    t[i] = fol_witness(get_thm(ex)->y, true);
    parts[i] = fol_exists_eliminate(ex);
  }
  Theorem u = logic_and_left(parts[0]), v = logic_and_left(parts[1]),
          uunit = topology_subset_member(t[0], domains[0], unit,
                                         logic_weaken(h, subsets[0]), u),
          vunit = topology_subset_member(t[1], domains[1], unit,
                                         logic_weaken(h, subsets[1]), v),
          same =
              topology_equal_chain(logic_eq_symmetry(logic_and_right(parts[0])),
                                   logic_and_right(parts[1]));
  Theorem cases = topology_implication(
      "closed-curve-parameter-equality", f, sa_pair(t[0], t[1]),
      bool_implications_conjoin(
          logic_weaken(h, closed),
          bool_implications_conjoin(bool_implications_conjoin(uunit, vunit),
                                    same)));
  ThmBody disj = topology_application(get_thm(cases)->y, boolean.Or),
          cross = topology_application(disj.y, boolean.Or);
  Theorem ubounds = logic_and_right(
              fol_rewrite(u, topology_interval_member(t[0], b, boolean.True))),
          vbounds = logic_and_right(
              fol_rewrite(v, topology_interval_member(t[1], boolean.False, a))),
          order = topology_strict_weak(
              t[1], b, t[0],
              topology_weak_strict(t[1], a, b, logic_and_right(vbounds),
                                   logic_weaken(h, ab)),
              logic_and_left(ubounds)),
          ne = topology_strict_unequal(t[1], t[0], order);
  Symbol equalGuard = term(boolean.And, h, disj.x);
  Theorem equalCase = logic_contradiction(
      logic_eq_symmetry(logic_and_right(logic_assume(equalGuard))),
      logic_weaken(equalGuard, ne), set_in(z, target));
  Symbol crossGuard = term(boolean.And, h, disj.y),
         bad = term(boolean.And, crossGuard, cross.x),
         good = term(boolean.And, crossGuard, cross.y);
  Theorem pu = topology_strict_weak(boolean.False, b, t[0],
                                    logic_weaken(h, positive),
                                    logic_and_left(ubounds)),
          nu = topology_strict_unequal(boolean.False, t[0], pu),
          badCase =
              logic_contradiction(logic_eq_symmetry(logic_and_left(
                                      logic_and_right(logic_assume(bad)))),
                                  logic_weaken(bad, nu), set_in(z, target));
  Theorem atOne = logic_and_left(logic_and_right(logic_assume(good))),
          value = topology_equal_chain(
              logic_weaken(good, logic_and_right(parts[0])),
              topology_guarded_argument(require_graph_apply(topology_state),
                                        atOne, f, true)),
          goodCase = fol_rewrite_reverse(
              value, set_singleton_membership(z, sa_value(f, boolean.True)));
  Theorem crossed = logic_or_cases(logic_and_right(logic_assume(crossGuard)),
                                   badCase, goodCase),
          result = set_subset_intro(
              both, target,
              logic_curry(logic_or_cases(cases, equalCase, crossed)));
  return result;
}
Theorem subarc_curve_image_union(Symbol f, Symbol a, Symbol b) {
  Symbol on = require_curve_image_on(topology_state),
         body = sa_value(ctx_lift(f), context.Bvar0);
  Theorem def = topology_opened(on, f, set_union2(a, b)),
          unionLaw = set_image_union(a, b, body);
  return topology_chain(
      topology_chain(def, unionLaw),
      proof_congruence(sets.Union2, proof_symm(topology_opened(on, f, a)),
                       proof_symm(topology_opened(on, f, b))));
}
static Theorem wrapped_subarc_properties(void) {
  const char *deps[] = {
      "closed-interval-arc", "closed-curve-parameter-equality",
      "subarc-endpoints",    "subarc-image",
      "arc-concat",          "concat-endpoints",
      "concat-image",        "interval-contained"};
  sa_prepare(deps, 8);
  real_one_positive(topology_state);
  SubarcScopes s;
  subarc_begin(&s);
  FolFold folds[3];
  FolOperator ops[] = {{require_wrapped_subarc(topology_state), 0, 2},
                       {require_wrapped_parameter_span(topology_state), 0, 2},
                       {require_concat_curve(topology_state), 0, 2}};
  fol_operators_begin(folds, 3, ops);
  ThmBody law = sa_law("closed-wrapped-subarc");
  Symbol g = law.x, a = unary(boolean.P0, Y), b = unary(boolean.P1, Y),
         image = require_curve_image(topology_state),
         on = require_curve_image_on(topology_state),
         arcOp = require_plane_arc(topology_state),
         tail =
             term(require_subarc(topology_state), X, sa_pair(b, boolean.True)),
         head =
             term(require_subarc(topology_state), X, sa_pair(boolean.False, a)),
         concat = term(require_concat_curve(topology_state), tail, head),
         test = eq_value(a, boolean.False);
  Theorem given = logic_assume(g), closed = logic_and_left(given),
          rest = logic_and_right(given), members = logic_and_left(rest),
          ab = logic_and_right(rest),
          ap = subarc_half_parts(a, logic_and_left(members)),
          bp = subarc_half_parts(b, logic_and_right(members)),
          ar = logic_and_left(ap), br = logic_and_left(bp),
          boundsA = logic_and_right(ap), boundsB = logic_and_right(bp),
          a0 = logic_and_left(boundsA), a1 = logic_and_right(boundsA),
          b1 = logic_and_right(boundsB),
          b0 = topology_weak_strict(boolean.False, a, b, a0, ab),
          am = subarc_unit_intro(a, ar, a0,
                                 topology_strict_to_weak(a, boolean.True, a1)),
          bm = subarc_unit_intro(b, br, logic_and_left(boundsB),
                                 topology_strict_to_weak(b, boolean.True, b1)),
          one = subarc_unit_endpoint(boolean.True, g),
          zero = subarc_unit_endpoint(boolean.False, g),
          tailArc = topology_implication(
              "closed-interval-arc", X, sa_pair(b, boolean.True),
              bool_implications_conjoin(
                  closed,
                  bool_implications_conjoin(
                      bool_implications_conjoin(bm, one),
                      bool_implications_conjoin(
                          b1,
                          logic_or_intro(b0,
                                         term(require_real_less(topology_state),
                                              boolean.True, boolean.True),
                                         false))))),
          tailEnds = topology_implication(
              "subarc-endpoints", X, sa_pair(b, boolean.True),
              bool_implications_conjoin(br,
                                        subarc_real_constant(boolean.True, g))),
          tailImage = subarc_ordered_image(X, b, boolean.True, b1);
  Theorem closeParts = fol_rewrite(
              closed, topology_opened(
                          require_simple_closed_curve(topology_state), X, X)),
          closing = logic_and_left(logic_and_right(closeParts)), branches[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol h = term(boolean.And, g, k ? unary(boolean.Not, test) : test);
    Theorem choice = logic_and_right(logic_assume(h)),
            arc = logic_weaken(h, tailArc), ends, eqImage;
    if (!k) {
      Theorem end =
          topology_equal_chain(logic_weaken(h, logic_and_right(tailEnds)),
                               logic_eq_symmetry(logic_weaken(h, closing)));
      end = topology_equal_chain(
          end, topology_guarded_argument(require_graph_apply(topology_state),
                                         logic_eq_symmetry(choice), X, true));
      ends = bool_implications_conjoin(
          logic_weaken(h, logic_and_left(tailEnds)), end);
      eqImage = logic_weaken(h, tailImage);
    } else {
      Theorem ne = fol_rewrite(
          choice, proof_diagonal_congruence(
                      boolean.Not, eq_symmetric_values(a, boolean.False)));
      Theorem
          positive = subarc_strict_from_unequal(
              boolean.False, a, subarc_real_constant(boolean.False, h),
              logic_weaken(h, ar), logic_weaken(h, a0), ne),
          headArc = topology_implication(
              "closed-interval-arc", X, sa_pair(boolean.False, a),
              bool_implications_conjoin(
                  logic_weaken(h, closed),
                  bool_implications_conjoin(
                      bool_implications_conjoin(logic_weaken(h, zero),
                                                logic_weaken(h, am)),
                      bool_implications_conjoin(
                          positive,
                          logic_or_intro(logic_weaken(h, a1),
                                         term(require_real_less(topology_state),
                                              boolean.False, boolean.False),
                                         true))))),
          headEnds = topology_implication(
              "subarc-endpoints", X, sa_pair(boolean.False, a),
              bool_implications_conjoin(subarc_real_constant(boolean.False, h),
                                        logic_weaken(h, ar))),
          headImage = subarc_ordered_image(X, boolean.False, a, positive),
          join = topology_equal_chain(
              topology_equal_chain(logic_weaken(h, logic_and_right(tailEnds)),
                                   logic_eq_symmetry(logic_weaken(h, closing))),
              logic_eq_symmetry(logic_and_left(headEnds)));
      Theorem meet = sa_wrap_intersection(
                  X, a, b, logic_weaken(h, closed), logic_weaken(h, am),
                  logic_weaken(h, bm), logic_weaken(h, ab), logic_weaken(h, b0),
                  logic_weaken(h, tailImage), headImage),
              target = fol_object_congruence(
                  logic_eq_symmetry(logic_weaken(h, logic_and_right(tailEnds))),
                  set_singleton(context.Bvar0));
      meet = fol_eq_rewrite_bounded(
          meet,
          topology_guarded_argument(
              sets.Subset, target,
              set_intersect2(unary(image, tail), unary(image, head)), true),
          NULL);
      arc = topology_implication(
          "arc-concat", tail, head,
          bool_implications_conjoin(bool_implications_conjoin(arc, headArc),
                                    bool_implications_conjoin(join, meet)));
      Theorem ce =
          logic_from_truth(h, topology_truth("concat-endpoints", tail, head));
      ends = bool_implications_conjoin(
          topology_equal_chain(logic_and_left(ce),
                               logic_weaken(h, logic_and_left(tailEnds))),
          topology_equal_chain(logic_and_right(ce), logic_and_right(headEnds)));
      eqImage = topology_implication("concat-image", tail, head, join);
      Theorem unionEq = fol_object_congruence(
          logic_eq_congruence(boolean.Pair, logic_weaken(h, tailImage),
                              headImage),
          set_union2(unary(boolean.P0, context.Bvar0),
                     unary(boolean.P1, context.Bvar0)));
      eqImage = topology_equal_chain(eqImage, unionEq);
      eqImage = topology_equal_chain(
          eqImage,
          topology_exact_under(h, proof_symm(subarc_curve_image_union(
                                      X, sa_interval(b, boolean.True),
                                      sa_interval(boolean.False, a)))));
    }
    Theorem select = topology_equal_chain(
                topology_exact_under(
                    h, topology_opened(require_wrapped_subarc(topology_state),
                                       X, Y)),
                bool_implication_transitive(
                    choice, topology_paste_selection(test, tail, concat, !k))),
            span = topology_equal_chain(
                topology_exact_under(
                    h,
                    topology_opened(
                        require_wrapped_parameter_span(topology_state), a, b)),
                bool_implication_transitive(
                    choice, topology_paste_selection(
                                test, sa_interval(b, boolean.True),
                                set_union2(sa_interval(b, boolean.True),
                                           sa_interval(boolean.False, a)),
                                !k)));
    arc = fol_eq_rewrite_bounded(
        arc,
        fol_predicate_congruence(logic_eq_symmetry(select),
                                 unary(arcOp, context.Bvar0)),
        NULL);
    ends = bool_implications_conjoin(
        topology_equal_chain(
            topology_guarded_argument(require_graph_apply(topology_state),
                                      select, boolean.False, false),
            logic_and_left(ends)),
        topology_equal_chain(
            topology_guarded_argument(require_graph_apply(topology_state),
                                      select, boolean.True, false),
            logic_and_right(ends)));
    eqImage = topology_equal_chain(
        fol_object_congruence(select, unary(image, context.Bvar0)), eqImage);
    eqImage = topology_equal_chain(
        eqImage,
        topology_guarded_argument(on, logic_eq_symmetry(span), X, true));
    branches[k] =
        topology_matched(bool_implications_conjoin(
                             arc, bool_implications_conjoin(ends, eqImage)),
                         law.y);
  }
  Theorem result =
      logic_or_cases(logic_from_truth(g, proof_symm(bool_or_complement(test))),
                     branches[0], branches[1]);
  fol_operators_end(folds, 3);
  subarc_end(&s);
  return result;
}
TopologyDerivation topology_subarcs_derivation(const char *name) {
  if (!strcmp(name, "closed-wrapped-subarc"))
    return wrapped_subarc_properties;
  if (!strcmp(name, "closed-interval-arc"))
    return closed_interval_arc;
  if (!strcmp(name, "closed-curve-parameter-equality"))
    return closed_curve_parameter_equality;
  if (!strcmp(name, "parameter-span-endpoints"))
    return parameter_span_endpoints;
  if (!strcmp(name, "curve-image-delete-pair"))
    return curve_image_delete_pair;
  if (!strcmp(name, "subarc-interior-image"))
    return subarc_interior_image;
  if (!strcmp(name, "interval-arc"))
    return interval_arc;
  if (!strcmp(name, "subarc-endpoints"))
    return subarc_endpoints;
  if (!strcmp(name, "subarc-image"))
    return subarc_image;
  if (!strcmp(name, "arc-subarc"))
    return arc_subarc;
  return NULL;
}
