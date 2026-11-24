#include "definitions/jordan/metric-family.h"
#include "definitions/jordan/trimming.h"
/* All applications below retain the caller's guard. The contact theorem is
 * instantiated once per end; neither leastness nor continuity is reproved. */
typedef struct {
  Symbol f, set, open, t;
  Theorem unit, real, hit, boundary, lower;
} TrimContact;
static Theorem tr_not_congruence(Theorem eq) {
  return fol_predicate_congruence(eq, unary(boolean.Not, context.Bvar0));
}
static Theorem tr_reflexive(Symbol x, Symbol g) {
  return logic_from_truth(g, proof_equation(eq_reflexive(x)));
}
static Theorem tr_image_at(Symbol f, Symbol domain, Symbol t, Theorem member) {
  Symbol p = fc_value(f, t);
  Theorem form = curve_image_member(p, f, domain);
  return fol_rewrite_reverse(
      fol_exists_intro(get_thm(form)->f, t,
                       bool_implications_conjoin(
                           member, tr_reflexive(p, get_thm(member)->x))),
      form);
}
static Theorem tr_interval(Symbol t, Symbol a, Symbol b, Theorem real,
                           Theorem low, Theorem high) {
  return fol_rewrite_reverse(
      bool_implications_conjoin(real, bool_implications_conjoin(low, high)),
      topology_interval_member(t, a, b));
}
static Theorem tr_reverse_value(Symbol f, Symbol t, Theorem real) {
  Symbol g = get_thm(real)->x, rev = require_unit_reverse(topology_state),
         rt = unary(rev, t);
  Theorem rr = logic_from_truth(g, topology_truth("reverse-valid", t, t));
  Theorem value = topology_implication("reversed-value", f, rt, rr);
  Theorem twice =
      logic_from_truth(g, topology_truth("reverse-involution", t, t));
  Theorem fixed = fol_apply_bounded(
      logic_from_truth(g, real_truth(topology_state, "real-normalize", t, t)),
      real, NULL);
  value = topology_equal_chain(
      value,
      topology_guarded_argument(require_graph_apply(topology_state),
                                topology_equal_chain(twice, fixed), f, true));
  return value;
}
static Theorem tr_reverse_order(Symbol a, Symbol b, Theorem order) {
  Symbol neg = require_real_neg(topology_state),
         rev = require_unit_reverse(topology_state),
         le = require_real_le(topology_state);
  Theorem result =
      real_order_add(topology_state, unary(neg, b), unary(neg, a), boolean.True,
                     real_order_negated(topology_state, a, b, order));
  Theorem left = topology_chain(
      real_equation(topology_state, "real-add-comm", unary(neg, b),
                    boolean.True),
      proof_symm(topology_chain(
          topology_opened(rev, b, b),
          topology_opened(require_real_sub(topology_state), boolean.True, b))));
  Theorem right = topology_chain(
      real_equation(topology_state, "real-add-comm", unary(neg, a),
                    boolean.True),
      proof_symm(topology_chain(
          topology_opened(rev, a, a),
          topology_opened(require_real_sub(topology_state), boolean.True, a))));
  return fol_rewrite(result, proof_congruence(le, left, right));
}
static TrimContact tr_contact(Symbol f, Symbol set, Symbol open, Theorem arc,
                              Theorem closed, Theorem opened, Theorem sub,
                              Theorem outside, Theorem endInside) {
  Symbol g = get_thm(arc)->x,
         image = unary(require_curve_image(topology_state), f),
         p = fc_value(f, boolean.True),
         bad = term(boolean.And, g, set_disjoint(image, set));
  Theorem endpoint = logic_and_right(
      logic_from_truth(bad, topology_truth("curve-endpoints", f, f)));
  Theorem absent = set_disjoint_member(
      image, set, p, logic_and_right(logic_assume(bad)), endpoint);
  Theorem hit = topology_subset_member(p, open, set, logic_weaken(bad, sub),
                                       logic_weaken(bad, endInside));
  Theorem meets = topology_negate_after_contradiction(
      logic_contradiction(hit, absent, boolean.False));
  Theorem tail = bool_implications_conjoin(
      closed, bool_implications_conjoin(outside, meets));
  Theorem cont = logic_and_left(fol_rewrite(
      arc, topology_opened(require_plane_arc(topology_state), f, f)));
  Theorem first = topology_implication("closed-real-first-contact", f, set,
                                       bool_implications_conjoin(cont, tail));
  TrimContact c = {.f = f, .set = set, .open = open, .t = fc_parameter(f, set)};
  Theorem facts = logic_and_right(first);
  c.unit = logic_and_left(facts);
  c.real = subarc_real(c.t, c.unit);
  c.hit = logic_and_right(logic_and_right(facts));
  Theorem least = fol_rewrite(
      logic_and_left(first), topology_opened(require_real_least(topology_state),
                                             c.t, fc_parameters(f, set)));
  c.lower = logic_and_right(logic_and_right(least));
  Theorem boundary = topology_implication(
      "first-contact-open-boundary", f, term(boolean.Pair, set, open),
      bool_implications_conjoin(bool_implications_conjoin(arc, tail),
                                bool_implications_conjoin(opened, sub)));
  Symbol env = term(boolean.Pair, boolean.False, c.t);
  Theorem finish = logic_and_right(topology_implication(
      "subarc-endpoints", f, env,
      bool_implications_conjoin(subarc_real_constant(boolean.False, g),
                                c.real)));
  finish = topology_equal_chain(
      topology_exact_under(
          g, proof_congruence(
                 require_graph_apply(topology_state),
                 topology_opened(require_first_contact_arc(topology_state), f,
                                 set),
                 proof_refl(boolean.True))),
      finish);
  c.boundary =
      fol_eq_rewrite_bounded(boundary,
                             tr_not_congruence(topology_guarded_argument(
                                 sets.In, finish, open, false)),
                             NULL);
  return c;
}
/* Return the order forced by a contact at u. */
static Theorem tr_least(TrimContact *c, Symbol u, Theorem unit, Theorem hit) {
  Theorem member = fol_rewrite_reverse(bool_implications_conjoin(unit, hit),
                                       fc_member(u, c->f, c->set));
  return fol_apply_bounded(
      fol_all_eliminate(logic_weaken(get_thm(hit)->x, c->lower), u), member,
      NULL);
}
static Theorem tr_not_equal_endpoint(Symbol t, Symbol endpoint, Symbol f,
                                     Symbol open, Theorem absent,
                                     Theorem endpointInside) {
  Symbol g = get_thm(absent)->x,
         bad = term(boolean.And, g, eq_value(endpoint, t));
  Theorem equal =
      topology_guarded_argument(require_graph_apply(topology_state),
                                logic_and_right(logic_assume(bad)), f, true);
  Theorem inside =
      fc_member_value(logic_weaken(bad, endpointInside), equal, open);
  return topology_negate_after_contradiction(
      logic_contradiction(inside, logic_weaken(bad, absent), boolean.False));
}
static Theorem tr_before_half(Symbol f, Symbol t, Symbol half, Symbol collar,
                              Theorem unit, Theorem hit, Theorem avoid,
                              bool start) {
  Symbol g = get_thm(unit)->x, le = require_real_le(topology_state),
         a = start ? half : boolean.False, b = start ? boolean.True : half;
  Symbol test = term(le, start ? half : t, start ? t : half),
         bad = term(boolean.And, g, test),
         domain = term(require_real_interval(topology_state), a, b);
  Theorem parts = fol_rewrite(logic_weaken(bad, unit), subarc_unit_member(t)),
          bounds = logic_and_right(parts);
  Theorem member = tr_interval(
      t, a, b, logic_and_left(parts),
      start ? logic_and_right(logic_assume(bad)) : logic_and_left(bounds),
      start ? logic_and_right(bounds) : logic_and_right(logic_assume(bad)));
  Theorem image = tr_image_at(f, domain, t, member),
          no = set_disjoint_member(
              term(require_curve_image_on(topology_state), f, domain), collar,
              fc_value(f, t), logic_weaken(bad, avoid), image);
  Theorem negative = topology_negate_after_contradiction(
      logic_contradiction(logic_weaken(bad, hit), no, boolean.False));
  return fol_rewrite_reverse(
      negative, topology_opened(require_real_less(topology_state),
                                start ? t : half, start ? half : t));
}
static Theorem arc_trimmed_middle_law(void) {
  const char *deps[] = {"first-contact-open-boundary",
                        "closed-real-first-contact",
                        "subarc-endpoints",
                        "unit-midpoint",
                        "arc-reversed",
                        "reversed-endpoints",
                        "reversed-value",
                        "reverse-range",
                        "reverse-valid",
                        "reverse-involution",
                        "arc-subarc",
                        "subarc-image",
                        "subarc-contained",
                        "arc-compact",
                        "continuous-curve-image"};
  fc_prepare(deps, sizeof(deps) / sizeof(*deps));
  FCScopes scope;
  fc_begin(&scope);
  FolFold extra[2];
  FolOperator ops[] = {{require_first_contact_arc(topology_state), 0, 2},
                       {require_unit_reverse(topology_state), 0, 1}};
  fol_operators_begin(extra, 2, ops);
  ThmBody law = fc_law("arc-trimmed-middle");
  Symbol g = law.x, f = X, unit = require_real_unit_interval(topology_state),
         on = require_curve_image_on(topology_state),
         interval = require_real_interval(topology_state),
         rev = require_unit_reverse(topology_state);
  Theorem data = fol_rewrite(
      logic_assume(g),
      topology_opened(require_arc_collar_data(topology_state), X, Y));
  Theorem arc = logic_and_left(data), rest = logic_and_right(data),
          ac = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem bc = logic_and_left(rest), avoid = logic_and_right(rest);
  Symbol a = unary(boolean.P0, unary(boolean.P0, Y)),
         u = unary(boolean.P1, unary(boolean.P0, Y)),
         b = unary(boolean.P0, unary(boolean.P1, Y)),
         v = unary(boolean.P1, unary(boolean.P1, Y));
  Theorem cls[2] = {logic_and_left(ac), logic_and_left(bc)};
  ac = logic_and_right(ac);
  bc = logic_and_right(bc);
  Theorem opens[2] = {logic_and_left(ac), logic_and_left(bc)};
  ac = logic_and_right(ac);
  bc = logic_and_right(bc);
  Theorem subs[2] = {logic_and_left(ac), logic_and_left(bc)},
          inside[2] = {logic_and_right(ac), logic_and_right(bc)};
  Theorem mid = logic_from_truth(g, topology_truth("unit-midpoint", X, Y)),
          hr = logic_and_left(mid), mr = logic_and_right(mid),
          hp = logic_and_left(mr), h1 = logic_and_left(logic_and_right(mr));
  Symbol half =
      topology_application(get_thm(hr)->y, require_real(topology_state)).x;
  Theorem weak[2] = {topology_strict_to_weak(boolean.False, half, hp),
                     topology_strict_to_weak(half, boolean.True, h1)},
          outs[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol t = i ? boolean.False : boolean.True, lo = i ? boolean.False : half,
           hi = i ? half : boolean.True, domain = term(interval, lo, hi);
    Theorem refl = logic_from_truth(g, le_reflexive(t));
    Theorem im =
        tr_image_at(f, domain, t,
                    tr_interval(t, lo, hi, subarc_real_constant(t, g),
                                i ? refl : weak[1], i ? weak[0] : refl));
    outs[i] = set_disjoint_member(
        term(on, f, domain), i ? b : a, fc_value(f, t),
        i ? logic_and_right(avoid) : logic_and_left(avoid), im);
  }
  Symbol rf = unary(require_reversed_curve(topology_state), f);
  Theorem rarc = topology_implication("arc-reversed", f, f, arc),
          rends =
              logic_from_truth(g, topology_truth("reversed-endpoints", f, f));
  Theorem rout = fol_eq_rewrite_bounded(
      outs[0],
      tr_not_congruence(topology_guarded_argument(
          sets.In, logic_eq_symmetry(logic_and_left(rends)), a, false)),
      NULL);
  Theorem rin =
      fc_member_value(inside[0], logic_eq_symmetry(logic_and_right(rends)), u);
  TrimContact start = tr_contact(rf, a, u, rarc, cls[0], opens[0], subs[0],
                                 rout, rin),
              end = tr_contact(f, b, v, arc, cls[1], opens[1], subs[1], outs[1],
                               inside[1]);
  Symbol s = unary(rev, start.t), t = end.t, env = term(boolean.Pair, s, t),
         curve = term(require_subarc(topology_state), f, env),
         image = unary(require_curve_image(topology_state), curve),
         domain = term(interval, s, t);
  Theorem sm = topology_implication("reverse-range", start.t, start.t,
                                    start.unit),
          sr = subarc_real(s, sm), tm = end.unit, tr = end.real;
  Theorem sv = topology_implication("reversed-value", f, start.t, start.real);
  Theorem shit = fc_member_value(start.hit, sv, a),
          sboundary = fol_eq_rewrite_bounded(
              start.boundary,
              tr_not_congruence(
                  topology_guarded_argument(sets.In, sv, u, false)),
              NULL);
  Theorem sne = tr_not_equal_endpoint(s, boolean.False, f, u, sboundary,
                                      inside[0]),
          tne = tr_not_equal_endpoint(t, boolean.True, f, v, end.boundary,
                                      inside[1]);
  /* Reverse the latter inequality orientation before antisymmetric strictness.
   */
  tne =
      fol_rewrite(tne, proof_diagonal_congruence(
                           boolean.Not, eq_symmetric_values(boolean.True, t)));
  Theorem sb = logic_and_right(fol_rewrite(sm, subarc_unit_member(s))),
          tb = logic_and_right(fol_rewrite(tm, subarc_unit_member(t)));
  Theorem positive = subarc_strict_from_unequal(
      boolean.False, s, subarc_real_constant(boolean.False, g), sr,
      logic_and_left(sb), sne);
  Theorem belowOne = subarc_strict_from_unequal(
      t, boolean.True, tr, subarc_real_constant(boolean.True, g),
      logic_and_right(tb), tne);
  Theorem sh = tr_before_half(f, s, half, a, sm, shit, logic_and_left(avoid),
                              true),
          ht = tr_before_half(f, t, half, b, tm, end.hit,
                              logic_and_right(avoid), false);
  Theorem st = topology_strict_weak(s, half, t, sh,
                                    topology_strict_to_weak(half, t, ht));
  Theorem small = topology_implication(
      "arc-subarc", f, env,
      bool_implications_conjoin(
          arc,
          bool_implications_conjoin(
              bool_implications_conjoin(sm, tm),
              logic_or_intro(st, term(require_real_less(topology_state), t, s),
                             false))));
  Theorem ends = topology_implication("subarc-endpoints", f, env,
                                      bool_implications_conjoin(sr, tr));
  Theorem compact = topology_implication("arc-compact", curve, curve, small),
          cont = logic_and_left(fol_rewrite(
              small, topology_opened(require_plane_arc(topology_state), curve,
                                     curve)));
  Theorem connected =
      topology_implication("continuous-curve-image", curve, curve, cont);
  Theorem span = topology_equal_chain(
      topology_exact_under(
          g, topology_opened(require_parameter_span(topology_state), s, t)),
      bool_implication_transitive(
          st, topology_paste_selection(
                  term(require_real_less(topology_state), s, t), domain,
                  term(interval, t, s), true)));
  Theorem imageEq = topology_equal_chain(
      logic_from_truth(g, topology_truth("subarc-image", f, env)),
      topology_guarded_argument(on, span, f, true));
  Theorem contained = topology_implication("subarc-contained", f, env,
                                           bool_implications_conjoin(sm, tm));
  Theorem domainSub = subarc_interval_unit_subset(s, t, sm, tm), contacts[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol collar = i ? b : a, param = i ? t : s, value = fc_value(f, param),
           both = set_intersect2(image, collar), single = set_singleton(value),
           p = set_subset_witness(both, single),
           k = term(boolean.And, g, set_in(p, both));
    Theorem meeting =
        fol_rewrite(logic_and_right(logic_assume(k)),
                    set_intersection_membership(p, image, collar));
    Theorem inImage =
        fc_member_set(logic_and_left(meeting), p, logic_weaken(k, imageEq));
    Theorem ex = fol_rewrite(inImage, curve_image_member(p, f, domain));
    Symbol w = fol_witness(get_thm(ex)->y, true);
    Theorem chosen = fol_exists_eliminate(ex), wm = logic_and_left(chosen),
            val = logic_and_right(chosen);
    Theorem wu = topology_subset_member(w, domain, unit,
                                        logic_weaken(k, domainSub), wm),
            wr = subarc_real(w, wu),
            whit = fc_member_value(logic_and_right(meeting), val, collar);
    Theorem bounds = logic_and_right(
                fol_rewrite(wm, topology_interval_member(w, s, t))),
            order;
    if (i)
      order = tr_least(&end, w, wu, whit);
    else {
      Symbol rw = unary(rev, w);
      Theorem rwu = topology_implication("reverse-range", w, w, wu),
              rv = tr_reverse_value(f, w, wr);
      Theorem rhit = fc_member_value(whit, logic_eq_symmetry(rv), a);
      order = tr_reverse_order(start.t, rw, tr_least(&start, rw, rwu, rhit));
      Theorem twice = topology_equal_chain(
          logic_from_truth(k, topology_truth("reverse-involution", w, w)),
          fol_apply_bounded(
              logic_from_truth(
                  k, real_truth(topology_state, "real-normalize", w, w)),
              wr, NULL));
      order = fol_eq_rewrite_bounded(
          order,
          topology_guarded_argument(require_real_le(topology_state), twice, s,
                                    false),
          NULL);
    }
    Theorem equal =
        subarc_antisymmetric(w, param, wr, logic_weaken(k, i ? tr : sr),
                             i ? logic_and_right(bounds) : order,
                             i ? order : logic_and_left(bounds));
    equal = topology_equal_chain(
        val, topology_guarded_argument(require_graph_apply(topology_state),
                                       equal, f, true));
    Theorem forward =
        set_subset_intro(both, single,
                         logic_curry(fol_rewrite_reverse(
                             equal, set_singleton_membership(p, value))));
    Theorem endpoint =
        i ? logic_and_right(logic_from_truth(
                g, topology_truth("curve-endpoints", curve, curve)))
          : logic_and_left(logic_from_truth(
                g, topology_truth("curve-endpoints", curve, curve)));
    endpoint = fc_member_value(
        endpoint, i ? logic_and_right(ends) : logic_and_left(ends), image);
    Theorem bothEnd = fol_rewrite_reverse(
        bool_implications_conjoin(endpoint, i ? end.hit : shit),
        set_intersection_membership(value, image, collar));
    p = set_subset_witness(single, both);
    k = term(boolean.And, g, set_in(p, single));
    Theorem pe = fol_rewrite(logic_and_right(logic_assume(k)),
                             set_singleton_membership(p, value));
    Theorem backward = set_subset_intro(
        single, both,
        logic_curry(fc_member_value(logic_weaken(k, bothEnd),
                                    logic_eq_symmetry(pe), both)));
    contacts[i] = fol_rewrite(bool_implications_conjoin(forward, backward),
                              set_extensionality(both, single));
  }
  Theorem bounds = bool_implications_conjoin(
      bool_implications_conjoin(sr, tr),
      bool_implications_conjoin(
          positive, bool_implications_conjoin(
                        sh, bool_implications_conjoin(ht, belowOne))));
  Theorem endpoints = bool_implications_conjoin(
      bool_implications_conjoin(shit, sboundary),
      bool_implications_conjoin(end.hit, end.boundary));
  Theorem geometry = bool_implications_conjoin(
      small, bool_implications_conjoin(compact, connected));
  Theorem result = bool_implications_conjoin(
      bounds,
      bool_implications_conjoin(
          endpoints,
          bool_implications_conjoin(
              geometry,
              bool_implications_conjoin(
                  ends,
                  bool_implications_conjoin(
                      bool_implications_conjoin(imageEq, contained),
                      bool_implications_conjoin(contacts[0], contacts[1]))))));
  Theorem def =
      topology_opened(require_arc_trimmed_properties(topology_state), X, Y);
  result = fol_rewrite_reverse(topology_matched(result, get_thm(def)->f), def);
  fol_operators_end(extra, 2);
  fc_end(&scope);
  return result;
}

static Theorem square_neighborhood(void) {
  const char *deps[] = {"open-rectangle-open", "closed-rectangle-closed",
                        "open-rectangle-membership",
                        "rectangle-open-in-closed"};
  fc_prepare(deps, 4);
  FCScopes scope;
  fc_begin(&scope);
  ThmBody law = fc_law("square-neighborhood");
  Symbol g = law.x;
  Theorem given = logic_assume(g), typed = logic_and_left(given),
          positive = logic_and_right(logic_and_right(given));
  Theorem od = topology_opened(require_open_square(topology_state), X, Y),
          cd = topology_opened(require_closed_square(topology_state), X, Y);
  ThmBody box = topology_application(get_thm(od)->f,
                                     require_open_rectangle(topology_state));
  Theorem opened = fol_rewrite(
      logic_from_truth(g, topology_truth("open-rectangle-open", box.x, box.y)),
      proof_diagonal_congruence(require_plane_open(topology_state),
                                proof_symm(od)));
  Theorem closed = fol_rewrite(
      logic_from_truth(g,
                       topology_truth("closed-rectangle-closed", box.x, box.y)),
      proof_diagonal_congruence(require_plane_closed(topology_state),
                                proof_symm(cd)));
  Symbol coords[] = {unary(require_complex_real_part(topology_state), X),
                     unary(require_complex_imag_part(topology_state), X)};
  Theorem bounds[2];
  for (unsigned i = 0; i < 2; ++i)
    bounds[i] = bool_implications_conjoin(
        topology_subtract_positive_below(coords[i], Y, positive),
        topology_add_positive_above(coords[i], Y, positive));
  Theorem mem = topology_exact_truth(topology_truth(
      "open-rectangle-membership", term(boolean.Pair, box.x, box.y), X));
  Theorem center = fol_rewrite_reverse(
      bool_implications_conjoin(
          typed, bool_implications_conjoin(bounds[0], bounds[1])),
      mem);
  center = fol_rewrite(
      center, proof_congruence(sets.In, proof_refl(X), proof_symm(od)));
  Theorem sub = fol_rewrite(
      logic_from_truth(
          g, topology_truth("rectangle-open-in-closed", box.x, box.y)),
      proof_congruence(sets.Subset, proof_symm(od), proof_symm(cd)));
  Theorem result = bool_implications_conjoin(
      opened, bool_implications_conjoin(
                  closed, bool_implications_conjoin(center, sub)));
  fc_end(&scope);
  return result;
}
