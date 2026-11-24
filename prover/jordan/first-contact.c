#include "definitions/jordan/first-contact.h"
#include "definitions/jordan/subarcs.h"
#include "subarc-internal.h"

static Symbol fc_value(Symbol f, Symbol t) {
  return term(require_graph_apply(topology_state), f, t);
}
static Symbol fc_parameters(Symbol f, Symbol target) {
  return term(require_curve_contact_parameters(topology_state), f, target);
}
static Symbol fc_parameter(Symbol f, Symbol target) {
  return term(require_first_contact_parameter(topology_state), f, target);
}
static ThmBody fc_law(const char *name) {
  Symbol c =
      definition_require(topology_state, &jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c, X, Y))->f,
                              boolean.Impl);
}
static void fc_prepare(const char **names, size_t n) {
  for (size_t i = 0; i < n; ++i)
    require_topology_theorem(topology_state, jordan_challenge(names[i]));
}
typedef struct {
  SubarcScopes subarc;
  FolFold extra[10];
} FCScopes;
static void fc_begin(FCScopes *s) {
  subarc_begin(&s->subarc);
  FolOperator ops[] = {{require_curve_contact_parameters(topology_state), 0, 2},
                       {require_curve_preimage(topology_state), 0, 2},
                       {require_plane_closed(topology_state), 0, 1},
                       {require_plane_open(topology_state), 0, 1},
                       {require_plane_open_in(topology_state), 0, 2},
                       {require_plane_compact(topology_state), 0, 1},
                       {require_intersection(topology_state), 0, 2},
                       {require_first_contact_parameter(topology_state), 0, 2},
                       {require_real_set_minimum(topology_state), 0, 1},
                       {require_real_least(topology_state), 0, 2}};
  fol_operators_begin(s->extra, 10, ops);
}
static void fc_end(FCScopes *s) {
  fol_operators_end(s->extra, 10);
  subarc_end(&s->subarc);
}
static Theorem fc_unit_interval(void) {
  return topology_chain(
      topology_opened(require_real_unit_interval(topology_state), X, Y),
      proof_symm(topology_opened(require_real_interval(topology_state),
                                 boolean.False, boolean.True)));
}
static Theorem fc_unit_reals(void) {
  return topology_chain(
      interval_subset_reals(boolean.False, boolean.True),
      proof_congruence(sets.Subset, proof_symm(fc_unit_interval()),
                       proof_refl(require_real_set(topology_state))));
}
static Theorem fc_member(Symbol p, Symbol f, Symbol target) {
  Theorem def = topology_opened(
      require_curve_contact_parameters(topology_state), f, target);
  ThmBody sel =
      topology_application(get_thm(def)->f, require_select(topology_state));
  Theorem t = topology_chain(proof_congruence(sets.In, proof_refl(p), def),
                             set_select_membership(p, sel.x, sel.y));
  return topology_chain(t, proof_congruence(boolean.And,
                                            proof_refl(set_in(p, sel.x)),
                                            fol_evaluate(p, sel.y)));
}
static Theorem fc_subset(Symbol f, Symbol target) {
  Theorem def = topology_opened(
      require_curve_contact_parameters(topology_state), f, target);
  ThmBody sel =
      topology_application(get_thm(def)->f, require_select(topology_state));
  return topology_chain(
      set_select_subset(sel.x, sel.y),
      proof_congruence(sets.Subset, proof_symm(def), proof_refl(sel.x)));
}
static Theorem fc_image_unit(Symbol f) {
  return topology_chain(
      topology_opened(require_curve_image(topology_state), f, f),
      proof_symm(topology_opened(require_curve_image_on(topology_state), f,
                                 require_real_unit_interval(topology_state))));
}
static Theorem fc_infer(Theorem premises, Symbol target, size_t n,
                        const Symbol *atoms) {
  Symbol g = get_thm(premises)->x, p = get_thm(premises)->y;
  return logic_apply(
      logic_from_truth(
          g, boolean_tautology(term(boolean.Impl, p, target), n, atoms)),
      premises);
}
static Theorem fc_complement_member(Symbol p, Symbol f, Symbol target) {
  Symbol unit = require_real_unit_interval(topology_state),
         comp = unary(require_plane_complement(topology_state), target),
         pre = term(require_curve_preimage(topology_state), f, comp);
  Theorem preEq = topology_curve_preimage_member(p, f, comp);
  preEq = topology_chain(
      preEq,
      proof_congruence(boolean.And,
                       proof_refl(set_in(p, require_real_set(topology_state))),
                       topology_complement_member(fc_value(f, p), target)));
  Theorem inside = topology_chain(
      set_intersection_membership(p, pre, unit),
      proof_congruence(boolean.And, preEq, proof_refl(set_in(p, unit))));
  return topology_chain(
      set_difference_membership(p, unit, set_intersect2(pre, unit)),
      proof_congruence(boolean.And, proof_refl(set_in(p, unit)),
                       proof_diagonal_congruence(boolean.Not, inside)));
}
static Theorem curve_contact_compact(void) {
  const char *deps[] = {"continuous-preimage-open", "relative-open-restrict",
                        "compact-relative-complement", "interval-compact"};
  fc_prepare(deps, 4);
  FCScopes scopes;
  fc_begin(&scopes);
  ThmBody law = fc_law("curve-contact-compact");
  Symbol g = law.x, f = X, target = Y,
         unit = require_real_unit_interval(topology_state),
         reals = require_real_set(topology_state),
         complexes = require_complex_set(topology_state),
         comp = unary(require_plane_complement(topology_state), target),
         pre = term(require_curve_preimage(topology_state), f, comp),
         openPart = set_intersect2(pre, unit),
         remaining = set_difference(unit, openPart),
         contacts = fc_parameters(f, target);
  Theorem given = logic_assume(g), cont = logic_and_left(given),
          closed = logic_and_right(given);
  cont = topology_matched(
      cont, unary(require_real_complex_continuous(topology_state), f));
  Theorem op = logic_and_right(
      fol_rewrite(closed, topology_opened(require_plane_closed(topology_state),
                                          target, target)));
  Theorem relative = topology_implication("continuous-preimage-open", f, comp,
                                          bool_implications_conjoin(cont, op));
  Theorem unitReals = logic_from_truth(g, fc_unit_reals());
  relative = topology_implication(
      "relative-open-restrict", term(boolean.Pair, pre, reals), unit,
      bool_implications_conjoin(relative, unitReals));
  Theorem compact = fol_rewrite(
      logic_from_truth(
          g, topology_truth("interval-compact", boolean.False, boolean.True)),
      proof_diagonal_congruence(require_plane_compact(topology_state),
                                proof_symm(fc_unit_interval())));
  compact = topology_implication("compact-relative-complement", unit, openPart,
                                 bool_implications_conjoin(compact, relative));
  Theorem inclusions[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol from = i ? remaining : contacts, to = i ? contacts : remaining,
           p = set_subset_witness(from, to),
           h = term(boolean.And, g, set_in(p, from));
    Theorem left = i ? fc_complement_member(p, f, target)
                     : fc_member(p, f, target),
            right = i ? fc_member(p, f, target)
                      : fc_complement_member(p, f, target);
    Theorem parts = fol_rewrite(logic_and_right(logic_assume(h)), left),
            um = logic_and_left(parts),
            rm = topology_subset_member(p, unit, reals,
                                        logic_weaken(h, unitReals), um),
            cm = topology_curve_map_output(f, p, logic_weaken(h, cont), rm);
    Symbol atoms[] = {set_in(p, unit), set_in(p, reals),
                      set_in(fc_value(f, p), complexes),
                      set_in(fc_value(f, p), target)};
    Theorem at = fc_infer(
        bool_implications_conjoin(parts, bool_implications_conjoin(rm, cm)),
        get_thm(right)->f, 4, atoms);
    inclusions[i] =
        set_subset_intro(from, to, logic_curry(fol_rewrite_reverse(at, right)));
  }
  Theorem eq =
      fol_rewrite(bool_implications_conjoin(inclusions[0], inclusions[1]),
                  set_extensionality(contacts, remaining));
  Theorem result = fol_eq_rewrite_bounded(
      compact,
      fol_predicate_congruence(
          logic_eq_symmetry(eq),
          unary(require_plane_compact(topology_state), context.Bvar0)),
      NULL);
  fc_end(&scopes);
  return result;
}
static Theorem curve_contact_nonempty(void) {
  /* This is only image membership and choice, not a topology theorem.
   * Avoid preparing continuity, compactness, minima or subarc arity laws. */
  fol_prove_constant(require_real_unit_interval(topology_state));
  FolOperator ops[] = {{require_curve_contact_parameters(topology_state), 0, 2},
                       {require_curve_image(topology_state), 0, 1},
                       {require_curve_image_on(topology_state), 0, 2},
                       {require_graph_apply(topology_state), 0, 2},
                       {require_select(topology_state), 2, 2}};
  FolFold folds[5];
  fol_operators_begin(folds, 5, ops);
  ThmBody law = fc_law("curve-contact-nonempty");
  Symbol g = law.x, image = unary(require_curve_image(topology_state), X),
         unit = require_real_unit_interval(topology_state);
  Theorem dis = set_definition(sets.Disjoint, image, Y);
  Symbol ex = topology_application(get_thm(dis)->f, boolean.Not).x;
  Theorem exists =
      fol_rewrite(logic_assume(g), proof_diagonal_congruence(boolean.Not, dis));
  exists = fol_rewrite(exists, proof_equation_symm(proof_instantiate(
                                   boolean.involution, ex, Y)));
  Symbol p = fol_witness(get_thm(exists)->y, true);
  Theorem meeting = fol_exists_eliminate(exists);
  Theorem member =
      fol_rewrite(logic_and_left(meeting),
                  proof_congruence(sets.In, proof_refl(p), fc_image_unit(X)));
  member = fol_rewrite(member, curve_image_member(p, X, unit));
  Symbol t = fol_witness(get_thm(member)->y, true);
  Theorem data = fol_exists_eliminate(member);
  Theorem target = fol_eq_rewrite_bounded(
      logic_and_right(meeting),
      topology_guarded_argument(sets.In, logic_and_right(data), Y, false),
      NULL);
  Theorem contact = fol_rewrite_reverse(
      bool_implications_conjoin(logic_and_left(data), target),
      fc_member(t, X, Y));
  Theorem result = set_member_nonempty(fc_parameters(X, Y), t, contact);
  fol_operators_end(folds, 5);
  return result;
}
static Theorem closed_real_first_contact(void) {
  const char *deps[] = {"curve-contact-compact", "curve-contact-nonempty",
                        "compact-interval-minimum"};
  fc_prepare(deps, 3);
  require_real_theorem(topology_state, real_challenge("real-le-antisymmetric"));
  require_real_theorem(topology_state, real_challenge("real-normalize"));
  FCScopes scopes;
  fc_begin(&scopes);
  ThmBody law = fc_law("closed-real-first-contact");
  Symbol g = law.x, contacts = fc_parameters(X, Y), t = fc_parameter(X, Y),
         leastOp = require_real_least(topology_state);
  Theorem given = logic_assume(g), cont = logic_and_left(given),
          rest = logic_and_right(given), closed = logic_and_left(rest),
          conditions = logic_and_right(rest),
          outside = logic_and_left(conditions),
          meets = logic_and_right(conditions);
  Theorem compact =
              topology_implication("curve-contact-compact", X, Y,
                                   bool_implications_conjoin(cont, closed)),
          nonempty =
              topology_implication("curve-contact-nonempty", X, Y, meets);
  Theorem sub = fol_rewrite(
      logic_from_truth(g, fc_subset(X, Y)),
      proof_congruence(sets.Subset, proof_refl(contacts), fc_unit_interval()));
  Theorem least = topology_implication(
      "compact-interval-minimum", contacts,
      term(boolean.Pair, boolean.False, boolean.True),
      bool_implications_conjoin(compact,
                                bool_implications_conjoin(sub, nonempty)));
  least = fol_rewrite(
      least, proof_congruence(
                 leastOp,
                 proof_symm(topology_opened(
                     require_first_contact_parameter(topology_state), X, Y)),
                 proof_refl(contacts)));
  Theorem props = fol_rewrite(least, topology_opened(leastOp, t, contacts)),
          tr = logic_and_left(props),
          member = logic_and_left(logic_and_right(props));
  member = fol_rewrite(member, fc_member(t, X, Y));
  Theorem unit = logic_and_left(member), hit = logic_and_right(member);
  Symbol test = eq_value(boolean.False, t), h = term(boolean.And, g, test);
  Theorem values = topology_guarded_argument(
      require_graph_apply(topology_state),
      logic_eq_symmetry(logic_and_right(logic_assume(h))), X, true);
  Theorem atZero = fol_eq_rewrite_bounded(
      logic_weaken(h, hit),
      topology_guarded_argument(sets.In, values, Y, false), NULL);
  Theorem ne = topology_negate_after_contradiction(
      logic_contradiction(atZero, logic_weaken(h, outside), boolean.False));
  Theorem lower =
      logic_and_left(logic_and_right(fol_rewrite(unit, subarc_unit_member(t))));
  Theorem positive = subarc_strict_from_unequal(
      boolean.False, t, subarc_real_constant(boolean.False, g), tr, lower, ne);
  Theorem result = bool_implications_conjoin(
      least, bool_implications_conjoin(
                 unit, bool_implications_conjoin(positive, hit)));
  fc_end(&scopes);
  return result;
}
static Theorem fc_member_value(Theorem member, Theorem value, Symbol set) {
  return fol_eq_rewrite_bounded(
      member, topology_guarded_argument(sets.In, value, set, false), NULL);
}
static Theorem fc_member_set(Theorem member, Symbol p, Theorem equal) {
  return fol_eq_rewrite_bounded(
      member, topology_guarded_argument(sets.In, equal, p, true), NULL);
}
static Theorem first_contact_restriction(void) {
  const char *deps[] = {"closed-real-first-contact", "arc-subarc",
                        "subarc-endpoints",          "subarc-image",
                        "interval-contained",        "curve-endpoints",
                        "half-unit-bounds"};
  fc_prepare(deps, 7);
  FCScopes scopes;
  fc_begin(&scopes);
  FolFold incoming[2];
  FolOperator descriptors[] = {
      {require_first_contact_arc(topology_state), 0, 2},
      {require_real_half_unit_interval(topology_state), 0, 0}};
  fol_operators_begin(incoming, 2, descriptors);
  ThmBody law = fc_law("first-contact-restriction");
  Symbol g = law.x, f = X, target = Y, t = fc_parameter(f, target),
         unit = require_real_unit_interval(topology_state),
         contacts = fc_parameters(f, target),
         h = term(require_first_contact_arc(topology_state), f, target),
         imageOp = require_curve_image(topology_state), hi = unary(imageOp, h),
         end = fc_value(h, boolean.True),
         domain = term(require_real_interval(topology_state), boolean.False, t);
  Theorem given = logic_assume(g), arc = logic_and_left(given),
          rest = logic_and_right(given);
  Theorem cont = logic_and_left(fol_rewrite(
      arc, topology_opened(require_plane_arc(topology_state), f, f)));
  Theorem first = topology_implication("closed-real-first-contact", f, target,
                                       bool_implications_conjoin(cont, rest)),
          least = logic_and_left(first), facts = logic_and_right(first),
          tm = logic_and_left(facts),
          positive = logic_and_left(logic_and_right(facts)),
          hit = logic_and_right(logic_and_right(facts));
  Theorem leastDef = fol_rewrite(
              least,
              topology_opened(require_real_least(topology_state), t, contacts)),
          tr = logic_and_left(leastDef),
          lower = logic_and_right(logic_and_right(leastDef));
  Symbol env = term(boolean.Pair, boolean.False, t);
  Theorem definition = topology_opened(
              require_first_contact_arc(topology_state), f, target),
          zero = subarc_unit_endpoint(boolean.False, g);
  Theorem smallArc = topology_implication(
      "arc-subarc", f, env,
      bool_implications_conjoin(
          arc, bool_implications_conjoin(
                   bool_implications_conjoin(zero, tm),
                   logic_or_intro(positive,
                                  term(require_real_less(topology_state), t,
                                       boolean.False),
                                  false))));
  smallArc = fol_rewrite(
      smallArc, proof_diagonal_congruence(require_plane_arc(topology_state),
                                          proof_symm(definition)));
  Theorem ends = topology_implication(
      "subarc-endpoints", f, env,
      bool_implications_conjoin(subarc_real_constant(boolean.False, g), tr));
  Theorem start = topology_equal_chain(
      topology_exact_under(
          g, proof_congruence(require_graph_apply(topology_state), definition,
                              proof_refl(boolean.False))),
      logic_and_left(ends));
  Theorem finish = topology_equal_chain(
      topology_exact_under(
          g, proof_congruence(require_graph_apply(topology_state), definition,
                              proof_refl(boolean.True))),
      logic_and_right(ends));
  Theorem endHit = fc_member_value(hit, logic_eq_symmetry(finish), target);
  Theorem image = topology_equal_chain(
      topology_exact_under(g, proof_diagonal_congruence(imageOp, definition)),
      logic_from_truth(g, topology_truth("subarc-image", f, env)));
  Theorem span = topology_equal_chain(
      topology_exact_under(
          g, topology_opened(require_parameter_span(topology_state),
                             boolean.False, t)),
      bool_implication_transitive(
          positive,
          topology_paste_selection(
              term(require_real_less(topology_state), boolean.False, t), domain,
              term(require_real_interval(topology_state), t, boolean.False),
              true)));
  image = topology_equal_chain(
      image, topology_guarded_argument(require_curve_image_on(topology_state),
                                       span, f, true));
  Theorem domainSub = subarc_interval_unit_subset(boolean.False, t, zero, tm);
  Theorem contained = topology_curve_image_monotone(f, domain, unit, domainSub);
  contained = fol_eq_rewrite_bounded(
      contained,
      topology_guarded_argument(
          sets.Subset, logic_eq_symmetry(image),
          term(require_curve_image_on(topology_state), f, unit), false),
      NULL);
  contained =
      fol_rewrite(contained, proof_congruence(sets.Subset, proof_refl(hi),
                                              proof_symm(fc_image_unit(f))));
  /* Any contact of the restricted image has both u<=t and t<=u. */
  Symbol both = set_intersect2(hi, target), singleton = set_singleton(end),
         p = set_subset_witness(both, singleton),
         k = term(boolean.And, g, set_in(p, both));
  Theorem meeting = fol_rewrite(logic_and_right(logic_assume(k)),
                                set_intersection_membership(p, hi, target));
  Theorem inImage =
      fc_member_set(logic_and_left(meeting), p, logic_weaken(k, image));
  Theorem ex = fol_rewrite(inImage, curve_image_member(p, f, domain));
  Symbol u = fol_witness(get_thm(ex)->y, true);
  Theorem data = fol_exists_eliminate(ex), um = logic_and_left(data),
          value = logic_and_right(data);
  Theorem uunit = topology_subset_member(u, domain, unit,
                                         logic_weaken(k, domainSub), um),
          uhit = fc_member_value(logic_and_right(meeting), value, target);
  Theorem contact = fol_rewrite_reverse(bool_implications_conjoin(uunit, uhit),
                                        fc_member(u, f, target));
  Theorem tu = fol_apply_bounded(fol_all_eliminate(logic_weaken(k, lower), u),
                                 contact, NULL);
  Theorem bounds =
              fol_rewrite(um, topology_interval_member(u, boolean.False, t)),
          ut = logic_and_right(logic_and_right(bounds));
  Theorem equal = subarc_antisymmetric(u, t, logic_and_left(bounds),
                                       logic_weaken(k, tr), ut, tu);
  equal = topology_equal_chain(
      value, topology_guarded_argument(require_graph_apply(topology_state),
                                       equal, f, true));
  equal =
      topology_equal_chain(equal, logic_eq_symmetry(logic_weaken(k, finish)));
  Theorem forward =
      set_subset_intro(both, singleton,
                       logic_curry(fol_rewrite_reverse(
                           equal, set_singleton_membership(p, end))));
  Theorem hends = logic_from_truth(g, topology_truth("curve-endpoints", h, h));
  Theorem endBoth = fol_rewrite_reverse(
      bool_implications_conjoin(logic_and_right(hends), endHit),
      set_intersection_membership(end, hi, target));
  p = set_subset_witness(singleton, both);
  k = term(boolean.And, g, set_in(p, singleton));
  Theorem pEnd = fol_rewrite(logic_and_right(logic_assume(k)),
                             set_singleton_membership(p, end));
  Theorem backward = set_subset_intro(
      singleton, both,
      logic_curry(fc_member_value(logic_weaken(k, endBoth),
                                  logic_eq_symmetry(pEnd), both)));
  Theorem intersection =
      fol_rewrite(bool_implications_conjoin(forward, backward),
                  set_extensionality(both, singleton));
  /* Injectivity upgrades unique contact in the image to absence at all earlier
   * parameters, including the initial endpoint. */
  Symbol all = law.y;
  for (unsigned i = 0; i < 5; ++i)
    all = topology_application(all, boolean.And).y;
  Symbol v = fol_witness(all, false);
  ThmBody at = topology_application(
      get_thm(fol_evaluate(v, fol_body(all, false)))->f, boolean.Impl);
  k = term(boolean.And, g, at.x);
  Symbol bad = term(boolean.And, k, set_in(fc_value(h, v), target));
  Theorem half = topology_implication(
              "half-unit-bounds", v, v,
              logic_weaken(bad, logic_and_right(logic_assume(k)))),
          vm = logic_and_left(half), vnotOne = logic_and_right(half);
  Theorem imageMember = curve_image_member(fc_value(h, v), h, unit);
  imageMember = fol_rewrite_reverse(
      fol_exists_intro(
          get_thm(imageMember)->f, v,
          bool_implications_conjoin(
              vm, topology_exact_under(bad, proof_refl(fc_value(h, v))))),
      imageMember);
  imageMember = fol_rewrite(
      imageMember, proof_congruence(sets.In, proof_refl(fc_value(h, v)),
                                    proof_symm(fc_image_unit(h))));
  Theorem together = fol_rewrite_reverse(
      bool_implications_conjoin(imageMember,
                                logic_and_right(logic_assume(bad))),
      set_intersection_membership(fc_value(h, v), hi, target));
  together =
      fc_member_set(together, fc_value(h, v), logic_weaken(bad, intersection));
  Theorem valueEnd =
      fol_rewrite(together, set_singleton_membership(fc_value(h, v), end));
  Theorem inj = logic_and_right(
      fol_rewrite(logic_weaken(bad, smallArc),
                  topology_opened(require_plane_arc(topology_state), h, h)));
  Theorem parameterEnd =
      subarc_inject(h, unit, v, boolean.True, inj, vm,
                    subarc_unit_endpoint(boolean.True, bad), valueEnd);
  Theorem absent = topology_negate_after_contradiction(
      logic_contradiction(parameterEnd, vnotOne, boolean.False));
  Theorem earlier = fol_all_intro(all, logic_curry(absent));
  Theorem result = bool_implications_conjoin(
      smallArc,
      bool_implications_conjoin(
          start, bool_implications_conjoin(
                     endHit, bool_implications_conjoin(
                                 contained, bool_implications_conjoin(
                                                intersection, earlier)))));
  fol_operators_end(incoming, 2);
  fc_end(&scopes);
  return result;
}
/* Boundary contact uses density of the open subarc, not an epsilon search
 * for a parameter preceding the contact. */
static Theorem first_contact_open_boundary(void) {
  const char *deps[] = {"first-contact-restriction", "arc-interior-closure",
                        "curve-endpoints"};
  fc_prepare(deps, 3);
  FCScopes scopes;
  fc_begin(&scopes);
  FolFold extra[2];
  FolOperator ops[] = {{require_first_contact_arc(topology_state), 0, 2},
                       {require_plane_closure(topology_state), 0, 1}};
  fol_operators_begin(extra, 2, ops);
  ThmBody law = fc_law("first-contact-open-boundary");
  Symbol g = law.x;
  Symbol target = unary(boolean.P0, Y), inside = unary(boolean.P1, Y),
         h = term(require_first_contact_arc(topology_state), X, target),
         end = fc_value(h, boolean.True),
         image = unary(require_curve_image(topology_state), h);
  Theorem given = logic_assume(g),
          restriction = topology_implication("first-contact-restriction", X,
                                             target, logic_and_left(given));
  Theorem arc = logic_and_left(restriction), r = logic_and_right(restriction);
  r = logic_and_right(r);
  r = logic_and_right(r);
  r = logic_and_right(r);
  Theorem intersection = logic_and_left(r);
  Theorem dense = topology_implication("arc-interior-closure", h, h, arc);
  Symbol closure = topology_application(get_thm(dense)->y, sets.Subset).y;
  Symbol interior =
      topology_application(closure, require_plane_closure(topology_state)).x;
  Theorem endpoint = logic_and_right(
      logic_from_truth(g, topology_truth("curve-endpoints", h, h)));
  Theorem adherent =
      topology_subset_member(end, image, closure, dense, endpoint);
  Symbol bad = term(boolean.And, g, set_in(end, inside));
  Theorem data = logic_and_right(given),
          ex = topology_open_radius(inside, end,
                                    logic_weaken(bad, logic_and_left(data)),
                                    logic_and_right(logic_assume(bad)));
  Symbol radius = fol_witness(get_thm(ex)->y, true);
  Theorem local = fol_exists_eliminate(ex);
  Theorem cm = fol_rewrite(logic_weaken(bad, adherent),
                           topology_closure_member(end, interior));
  Theorem meet = logic_apply(fol_all_eliminate(logic_and_right(cm), radius),
                             logic_and_left(local));
  Symbol q = fol_witness(get_thm(meet)->y, true);
  Theorem chosen = fol_exists_eliminate(meet);
  Symbol ball = term(require_plane_ball(topology_state), end, radius);
  Theorem inOpen = topology_subset_member(
      q, ball, inside, logic_and_right(local), logic_and_left(chosen));
  Theorem inTarget = topology_subset_member(
      q, inside, target, logic_weaken(bad, logic_and_right(data)), inOpen);
  ThmBody sel = topology_application(interior, require_select(topology_state));
  Theorem inner = fol_rewrite(logic_and_right(chosen),
                              set_select_membership(q, sel.x, sel.y));
  inner = fol_rewrite(inner, proof_congruence(boolean.And,
                                              proof_refl(set_in(q, sel.x)),
                                              fol_evaluate(q, sel.y)));
  Theorem both = fol_rewrite_reverse(
      bool_implications_conjoin(logic_and_left(inner), inTarget),
      set_intersection_membership(q, image, target));
  Theorem single = fc_member_set(both, q, logic_weaken(bad, intersection));
  Theorem equal = fol_rewrite(single, set_singleton_membership(q, end));
  Theorem ends =
      subarc_pair_member(q, fc_value(h, boolean.False), end, equal, true);
  /* The selected interior can retain the defined start-point function;
   * align that endpoint alias before the exact contradiction rule. */
  Theorem absent = topology_matched(
      logic_and_right(inner), unary(boolean.Not, get_thm(ends)->y));
  Theorem result = topology_negate_after_contradiction(
      logic_contradiction(ends, absent, boolean.False));
  fol_operators_end(extra, 2);
  fc_end(&scopes);
  return result;
}
#include "first-contact-trimming.inc"
#include "last-contact.inc"
#include "access-outside.inc"
TopologyDerivation topology_first_contact_derivation(const char *name) {
  if (!strcmp(name,"arc-outside-after")) return arc_outside_after;
  if (!strcmp(name, "last-contact-restriction"))
    return last_contact_restriction;
  if (!strcmp(name, "square-neighborhood"))
    return square_neighborhood;
  if (!strcmp(name, "arc-trimmed-middle"))
    return arc_trimmed_middle_law;
  if (!strcmp(name, "first-contact-open-boundary"))
    return first_contact_open_boundary;
  if (!strcmp(name, "curve-contact-compact"))
    return curve_contact_compact;
  if (!strcmp(name, "curve-contact-nonempty"))
    return curve_contact_nonempty;
  if (!strcmp(name, "closed-real-first-contact"))
    return closed_real_first_contact;
  if (!strcmp(name, "first-contact-restriction"))
    return first_contact_restriction;
  return NULL;
}
