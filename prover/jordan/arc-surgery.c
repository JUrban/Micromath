#include "definitions/jordan/arc-surgery.h"
#include "definitions/jordan/accessibility.h"
#include "definitions/jordan/first-contact.h"
#include "definitions/jordan/subarcs.h"
#include "subarc-internal.h"

static Symbol as_pair(Symbol a, Symbol b) { return term(boolean.Pair, a, b); }
static Symbol as_image(Symbol f) {
  return unary(require_curve_image(topology_state), f);
}
static Symbol as_value(Symbol f, Symbol t) {
  return term(require_graph_apply(topology_state), f, t);
}
static Theorem as_both(Theorem a, Theorem b) {
  return bool_implications_conjoin(a, b);
}
static ThmBody as_law(const char *name) {
  Symbol c =
      definition_require(topology_state, &jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c, X, Y))->f,
                              boolean.Impl);
}
static void as_prepare(const char **names, size_t n) {
  for (size_t i = 0; i < n; ++i)
    require_topology_theorem(topology_state, jordan_challenge(names[i]));
}
typedef struct {
  SubarcScopes sub;
  FolFold extra[10];
} SurgeryScopes;
static void as_begin(SurgeryScopes *s) {
  subarc_begin(&s->sub);
  FolOperator ops[] = {{require_plane_closed(topology_state), 0, 1},
                       {require_first_contact_arc(topology_state), 0, 2},
                       {require_arc_between_targets(topology_state), 0, 2},
                       {require_arc_target_contacts(topology_state), 0, 2},
                       {require_intersection(topology_state), 0, 2},
                       {sets.Disjoint, 0, 2},
                       {require_real_unit_interval(topology_state), 0, 0},
                       {require_curve_outside_prefix(topology_state), 0, 2},
                       {require_plane_compact(topology_state), 0, 1},
                       {sets.Union2, 0, 2}};
  fol_operators_begin(s->extra, 10, ops);
}
static void as_end(SurgeryScopes *s) {
  fol_operators_end(s->extra, 10);
  subarc_end(&s->sub);
}
static Theorem as_rewrite(Theorem fact, Theorem eq) {
  return fol_eq_rewrite_bounded(fact, eq, NULL);
}
static Theorem as_member_value(Theorem fact, Theorem eq, Symbol set) {
  return as_rewrite(fact, topology_guarded_argument(sets.In, eq, set, false));
}
static Theorem as_image_unit(Symbol f) {
  return topology_chain(
      topology_opened(require_curve_image(topology_state), f, f),
      proof_symm(topology_opened(require_curve_image_on(topology_state), f,
                                 require_real_unit_interval(topology_state))));
}
static Theorem as_preimage(Symbol f, Symbol p, Theorem member) {
  member = fol_rewrite(
      member, proof_congruence(sets.In, proof_refl(p), as_image_unit(f)));
  return fol_rewrite(
      member,
      curve_image_member(p, f, require_real_unit_interval(topology_state)));
}
static Theorem as_image_member(Symbol f, Symbol t, Theorem unit) {
  Symbol p = as_value(f, t), g = get_thm(unit)->x;
  Theorem eq =
      curve_image_member(p, f, require_real_unit_interval(topology_state));
  Theorem member = fol_rewrite_reverse(
      fol_exists_intro(get_thm(eq)->f, t,
                       as_both(unit, topology_exact_under(g, proof_refl(p)))),
      eq);
  return fol_rewrite(member, proof_congruence(sets.In, proof_refl(p),
                                              proof_symm(as_image_unit(f))));
}
/* The targets may overlap away from the curve. */
static Theorem as_other_absent(Symbol image, Symbol k, Symbol l, Symbol p,
                               Theorem disjoint, Theorem on, Theorem hit,
                               bool hitLeft) {
  disjoint =
      topology_matched(disjoint, set_disjoint(set_intersect2(image, k), l));
  hit = topology_matched(hit, set_in(p, hitLeft ? k : l));
  on = topology_matched(on, set_in(p, image));
  Symbol g = get_thm(hit)->x, other = hitLeft ? l : k,
         h = term(boolean.And, g, set_in(p, other));
  Theorem km =
      hitLeft ? logic_weaken(h, hit) : logic_and_right(logic_assume(h));
  Theorem lm =
      hitLeft ? logic_and_right(logic_assume(h)) : logic_weaken(h, hit);
  Theorem both = fol_rewrite_reverse(as_both(logic_weaken(h, on), km),
                                     set_intersection_membership(p, image, k));
  Theorem absent = set_disjoint_member(set_intersect2(image, k), l, p,
                                       logic_weaken(h, disjoint), both);
  return topology_negate_after_contradiction(
      logic_contradiction(lm, absent, boolean.False));
}
static Theorem as_meets(Symbol image, Symbol target, Symbol p, Theorem on,
                        Theorem hit) {
  on = topology_matched(on, set_in(p, image));
  hit = topology_matched(hit, set_in(p, target));
  Symbol g = get_thm(on)->x,
         h = term(boolean.And, g, set_disjoint(image, target));
  Theorem absent = set_disjoint_member(
      image, target, p, logic_and_right(logic_assume(h)), logic_weaken(h, on));
  return topology_negate_after_contradiction(
      logic_contradiction(logic_weaken(h, hit), absent, boolean.False));
}
/* Restrict a singleton intersection, keeping its distinguished point. */
static Theorem as_contact_subset(Symbol small, Symbol big, Symbol target,
                                 Symbol end, Theorem sub, Theorem exact,
                                 Theorem endOn, Theorem endHit) {
  Symbol g = get_thm(sub)->x, meet = set_intersect2(small, target),
         single = set_singleton(end), p = set_subset_witness(meet, single),
         h = term(boolean.And, g, set_in(p, meet));
  Theorem parts = fol_rewrite(logic_and_right(logic_assume(h)),
                              set_intersection_membership(p, small, target));
  Theorem on = topology_subset_member(p, small, big, logic_weaken(h, sub),
                                      logic_and_left(parts));
  Theorem both =
      fol_rewrite_reverse(as_both(on, logic_and_right(parts)),
                          set_intersection_membership(p, big, target));
  both = as_rewrite(both, topology_guarded_argument(
                              sets.In, logic_weaken(h, exact), p, true));
  Theorem bound = set_subset_intro(meet, single, logic_curry(both));
  Theorem member = fol_rewrite_reverse(
      as_both(endOn, endHit), set_intersection_membership(end, small, target));
  return logic_apply(
      logic_from_truth(g, proof_equation(set_singleton_upper_equal(meet, end))),
      as_both(bound, member));
}

typedef struct {
  Symbol f;
  Theorem arc, start, hit, sub, contact;
} FirstContact;
static FirstContact as_first(Symbol f, Symbol target, Theorem arc,
                             Theorem closed, Theorem outside, Theorem meets) {
  FirstContact r = {0};
  r.f = term(require_first_contact_arc(topology_state), f, target);
  Theorem data = topology_implication(
      "first-contact-restriction", f, target,
      as_both(arc, as_both(closed, as_both(outside, meets))));
  r.arc = logic_and_left(data);
  data = logic_and_right(data);
  r.start = logic_and_left(data);
  data = logic_and_right(data);
  r.hit = logic_and_left(data);
  data = logic_and_right(data);
  r.sub = logic_and_left(data);
  r.contact = logic_and_left(logic_and_right(data));
  return r;
}
static Theorem arc_trim_closed_targets(void) {
  const char *deps[] = {"first-contact-restriction", "arc-reversed",
                        "reversed-endpoints", "reversed-image",
                        "curve-endpoints"};
  as_prepare(deps, 5);
  SurgeryScopes scopes;
  as_begin(&scopes);
  ThmBody law = as_law("arc-trim-closed-targets");
  Symbol g = law.x, k = unary(boolean.P0, Y), l = unary(boolean.P1, Y),
         hi = as_image(X), start = as_value(X, boolean.False),
         end = as_value(X, boolean.True);
  Theorem given = logic_assume(g), arc = logic_and_left(given),
          rest = logic_and_right(given), closed = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem ends = logic_and_left(rest), disjoint = logic_and_right(rest),
          endpoints =
              logic_from_truth(g, topology_truth("curve-endpoints", X, X));
  Theorem outside = as_other_absent(hi, k, l, start, disjoint,
                                    logic_and_left(endpoints),
                                    logic_and_left(ends), true),
          meets = as_meets(hi, l, end, logic_and_right(endpoints),
                           logic_and_right(ends));
  FirstContact a = as_first(X, l, arc, logic_and_right(closed), outside, meets);
  Symbol ai = as_image(a.f), p = as_value(a.f, boolean.True),
         r = unary(require_reversed_curve(topology_state), a.f),
         ri = as_image(r);
  Theorem aends =
              logic_from_truth(g, topology_truth("curve-endpoints", a.f, a.f)),
          pOn =
              topology_subset_member(p, ai, hi, a.sub, logic_and_right(aends)),
          pNot = as_other_absent(hi, k, l, p, disjoint, pOn, a.hit, false),
          rEnds = logic_from_truth(
              g, topology_truth("reversed-endpoints", a.f, a.f)),
          rImage = topology_truth("reversed-image", a.f, a.f),
          rArc = topology_implication("arc-reversed", a.f, a.f, a.arc);
  Theorem rOutside = as_rewrite(
      pNot, fol_predicate_congruence(
                logic_eq_symmetry(logic_and_left(rEnds)),
                unary(boolean.Not, set_in(context.Bvar0, ctx_lift(k)))));
  Theorem rLast = topology_equal_chain(logic_and_right(rEnds), a.start),
          rHit = as_member_value(logic_and_left(ends), logic_eq_symmetry(rLast),
                                 k),
          rEndpoints =
              logic_from_truth(g, topology_truth("curve-endpoints", r, r)),
          rMeets = as_meets(ri, k, as_value(r, boolean.True),
                            logic_and_right(rEndpoints), rHit);
  FirstContact b =
      as_first(r, k, rArc, logic_and_left(closed), rOutside, rMeets);
  Symbol j = unary(require_reversed_curve(topology_state), b.f),
         ji = as_image(j), jq = as_value(j, boolean.True);
  Theorem jArc = topology_implication("arc-reversed", b.f, b.f, b.arc),
          jEnds = logic_from_truth(
              g, topology_truth("reversed-endpoints", b.f, b.f)),
          jImage = topology_truth("reversed-image", b.f, b.f),
          jStart = logic_and_left(jEnds),
          jEnd = topology_equal_chain(
              logic_and_right(jEnds),
              topology_equal_chain(b.start, logic_and_left(rEnds))),
          jHitK = as_member_value(b.hit, logic_eq_symmetry(jStart), k),
          jHitL = as_member_value(a.hit, logic_eq_symmetry(jEnd), l);
  Theorem ja = fol_rewrite(
              b.sub, proof_congruence(sets.Subset,
                                      proof_symm(topology_exact_truth(jImage)),
                                      topology_exact_truth(rImage))),
          jh = topology_subset_chain(ji, ai, hi, ja, a.sub);
  Theorem kContact = as_rewrite(
      b.contact,
      topology_guarded_argument(
          equality_axioms.Eq,
          topology_guarded_argument(
              require_intersection(topology_state),
              logic_eq_symmetry(logic_from_truth(g, jImage)), k, false),
          set_singleton(as_value(b.f, boolean.True)), false));
  kContact = as_rewrite(kContact,
                        topology_guarded_argument(
                            equality_axioms.Eq,
                            fol_object_congruence(logic_eq_symmetry(jStart),
                                                  set_singleton(context.Bvar0)),
                            set_intersect2(ji, k), true));
  Theorem jPoints =
      logic_from_truth(g, topology_truth("curve-endpoints", j, j));
  Theorem lExact = as_rewrite(
      a.contact, topology_guarded_argument(
                     equality_axioms.Eq,
                     fol_object_congruence(logic_eq_symmetry(jEnd),
                                           set_singleton(context.Bvar0)),
                     set_intersect2(ai, l), true));
  Theorem lContact = as_contact_subset(ji, ai, l, jq, ja, lExact,
                                       logic_and_right(jPoints), jHitL);
  Theorem contacts = fol_rewrite_reverse(
      as_both(jArc,
              as_both(as_both(jHitK, jHitL), as_both(kContact, lContact))),
      topology_opened(require_arc_target_contacts(topology_state), j, Y));
  Theorem def =
      topology_opened(require_arc_between_targets(topology_state), X, Y);
  contacts = fol_rewrite(
      contacts, proof_congruence(require_arc_target_contacts(topology_state),
                                 proof_symm(def), proof_refl(Y)));
  jh = fol_rewrite(jh, proof_congruence(sets.Subset,
                                        proof_diagonal_congruence(
                                            require_curve_image(topology_state),
                                            proof_symm(def)),
                                        proof_refl(hi)));
  Theorem result = as_both(contacts, jh);
  as_end(&scopes);
  return result;
}

/* Select an actual parameter of a contact, not merely a point in the image. */
static Theorem as_contact_parameter(Symbol f, Symbol target, Theorem meets,
                                    Symbol *t) {
  Theorem dis = set_definition(sets.Disjoint, as_image(f), target);
  Symbol ex = topology_application(get_thm(dis)->f, boolean.Not).x;
  Theorem found =
      fol_rewrite(meets, proof_diagonal_congruence(boolean.Not, dis));
  found = fol_rewrite(
      found, proof_equation_symm(proof_instantiate(boolean.involution, ex, Y)));
  Symbol p = fol_witness(get_thm(found)->y, true);
  Theorem point = fol_exists_eliminate(found),
          pre = as_preimage(f, p, logic_and_left(point));
  *t = fol_witness(get_thm(pre)->y, true);
  Theorem data = fol_exists_eliminate(pre),
          hit = as_member_value(logic_and_right(point), logic_and_right(data),
                                target);
  return as_both(logic_and_left(data), hit);
}
static Theorem as_distinct_parameters(Symbol u, Symbol v, Theorem um,
                                      Theorem vm, Theorem ne) {
  Symbol g = get_thm(um)->x, le = require_real_le(topology_state),
         lt = require_real_less(topology_state), uv = term(le, u, v),
         vu = term(le, v, u),
         h[2] = {term(boolean.And, g, uv), term(boolean.And, g, vu)};
  Theorem ur = subarc_real(u, um), vr = subarc_real(v, vm), cases[2];
  Theorem left = subarc_strict_from_unequal(
      u, v, logic_weaken(h[0], ur), logic_weaken(h[0], vr),
      logic_and_right(logic_assume(h[0])), logic_weaken(h[0], ne));
  Theorem opposite = fol_rewrite(
      ne, proof_diagonal_congruence(boolean.Not, eq_symmetric_values(u, v)));
  Theorem right = subarc_strict_from_unequal(
      v, u, logic_weaken(h[1], vr), logic_weaken(h[1], ur),
      logic_and_right(logic_assume(h[1])), logic_weaken(h[1], opposite));
  cases[0] = logic_or_intro(left, term(lt, v, u), false);
  cases[1] = logic_or_intro(right, term(lt, u, v), true);
  return logic_or_cases(
      logic_from_truth(g, real_truth(topology_state, "real-le-linear", u, v)),
      cases[0], cases[1]);
}
static Theorem arc_between_closed_targets(void) {
  const char *deps[] = {"arc-trim-closed-targets", "arc-subarc",
                        "subarc-endpoints", "subarc-contained"};
  as_prepare(deps, 4);
  require_real_theorem(topology_state, real_challenge("real-le-linear"));
  require_real_theorem(topology_state, real_challenge("real-le-antisymmetric"));
  SurgeryScopes scopes;
  as_begin(&scopes);
  FolFold uf;
  fol_unfold_begin(&uf, require_real_unit_interval(topology_state));
  ThmBody law = as_law("arc-between-closed-targets");
  Symbol g = law.x, k = unary(boolean.P0, Y), l = unary(boolean.P1, Y),
         hi = as_image(X);
  Theorem given = logic_assume(g), arc = logic_and_left(given),
          rest = logic_and_right(given), closed = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem meets = logic_and_left(rest), disjoint = logic_and_right(rest);
  Symbol u, v;
  Theorem uc = as_contact_parameter(X, k, logic_and_left(meets), &u),
          vc = as_contact_parameter(X, l, logic_and_right(meets), &v),
          um = logic_and_left(uc), vm = logic_and_left(vc),
          uh = logic_and_right(uc), vh = logic_and_right(vc),
          outside = as_other_absent(hi, k, l, as_value(X, u), disjoint,
                                    as_image_member(X, u, um), uh, true);
  Symbol h = term(boolean.And, g, eq_value(u, v));
  Theorem same = topology_guarded_argument(
              require_graph_apply(topology_state),
              logic_eq_symmetry(logic_and_right(logic_assume(h))), X, true),
          hit = as_member_value(logic_weaken(h, vh), same, l),
          ne = topology_negate_after_contradiction(logic_contradiction(
              hit, logic_weaken(h, outside), boolean.False));
  Symbol params = as_pair(u, v),
         seed = term(require_subarc(topology_state), X, params),
         si = as_image(seed),
         j = term(require_arc_between_targets(topology_state), seed, Y);
  Theorem units = as_both(um, vm),
          seedArc = topology_implication(
              "arc-subarc", X, params,
              as_both(arc, as_both(units,
                                   as_distinct_parameters(u, v, um, vm, ne)))),
          ends = topology_implication(
              "subarc-endpoints", X, params,
              as_both(subarc_real(u, um), subarc_real(v, vm))),
          seedK =
              as_member_value(uh, logic_eq_symmetry(logic_and_left(ends)), k),
          seedL =
              as_member_value(vh, logic_eq_symmetry(logic_and_right(ends)), l),
          seedSub = topology_implication("subarc-contained", X, params, units);
  Theorem subMeet = logic_apply(
      logic_from_truth(g,
                       proof_equation(set_intersection_monotone(si, k, hi, k))),
      as_both(seedSub, logic_from_truth(g, set_subset_reflexive(k))));
  Theorem sd = logic_apply(
      logic_from_truth(
          g, proof_equation(set_disjoint_subset(l, set_intersect2(hi, k),
                                                set_intersect2(si, k)))),
      as_both(fol_rewrite(disjoint,
                          set_disjoint_symmetric(set_intersect2(hi, k), l)),
              subMeet));
  sd = fol_rewrite(sd, set_disjoint_symmetric(l, set_intersect2(si, k)));
  Theorem trim = topology_implication(
              "arc-trim-closed-targets", seed, Y,
              as_both(seedArc,
                      as_both(closed, as_both(as_both(seedK, seedL), sd)))),
          contained = topology_subset_chain(as_image(j), si, hi,
                                            logic_and_right(trim), seedSub);
  fol_fold_end(&uf);
  Theorem result = fol_exists_intro(
      law.y, params,
      as_both(units,
              as_both(ne, as_both(as_both(uh, vh),
                                  as_both(logic_and_left(trim), contained)))));
  as_end(&scopes);
  return result;
}

static Theorem as_union_part(Symbol a, Symbol b, bool right, Symbol g) {
  Symbol from = right ? b : a, to = set_union2(a, b),
         p = set_subset_witness(from, to),
         h = term(boolean.And, g, set_in(p, from));
  Theorem hit =
      fol_rewrite_reverse(logic_or_intro(logic_and_right(logic_assume(h)),
                                         set_in(p, right ? a : b), right),
                          set_union2_membership(p, a, b));
  return set_subset_intro(from, to, logic_curry(hit));
}
static Theorem as_join_finish(Symbol ex, Symbol f, Theorem arc, Theorem ends,
                              Theorem contained) {
  return fol_exists_intro(ex, f, as_both(arc, as_both(ends, contained)));
}
static Theorem two_arcs_join(void) {
  const char *deps[] = {"arc-compact",
                        "compact-closed",
                        "first-contact-restriction",
                        "arc-follow-boundary-contained",
                        "curve-endpoints",
                        "arc-subarc",
                        "subarc-endpoints",
                        "subarc-contained"};
  as_prepare(deps, 8);
  require_real_theorem(topology_state, real_challenge("real-le-linear"));
  require_real_theorem(topology_state, real_challenge("real-le-antisymmetric"));
  SurgeryScopes scopes;
  as_begin(&scopes);
  FolFold uf;
  fol_unfold_begin(&uf, require_real_unit_interval(topology_state));
  ThmBody law = as_law("two-arcs-join");
  Symbol g = law.x, fi = as_image(X), gi = as_image(Y),
         p = as_value(X, boolean.False), q = as_value(Y, boolean.True),
         total = set_union2(fi, gi), test = set_in(p, gi),
         yes = term(boolean.And, g, test),
         no = term(boolean.And, g, unary(boolean.Not, test));
  Theorem given = logic_assume(g), arcs = logic_and_left(given),
          rest = logic_and_right(given), meets = logic_and_left(rest),
          ne = logic_and_right(rest), fa = logic_and_left(arcs),
          ga = logic_and_right(arcs),
          qm = logic_and_right(
              logic_from_truth(g, topology_truth("curve-endpoints", Y, Y))),
          branches[2];
  proof_profile_enter("arc surgery: endpoint already on second arc");
  /* If the first endpoint is already on the second arc, use that arc alone. */
  Theorem pre = as_preimage(Y, p, logic_and_right(logic_assume(yes)));
  Symbol u = fol_witness(get_thm(pre)->y, true);
  Theorem data = fol_exists_eliminate(pre), um = logic_and_left(data),
          value = logic_and_right(data),
          one = subarc_unit_endpoint(boolean.True, yes);
  Symbol equal = term(boolean.And, yes, eq_value(u, boolean.True));
  Theorem impossible = topology_equal_chain(
      logic_weaken(equal, value),
      topology_guarded_argument(require_graph_apply(topology_state),
                                logic_and_right(logic_assume(equal)), Y, true));
  Theorem uneq = topology_negate_after_contradiction(
      logic_contradiction(impossible, logic_weaken(equal, ne), boolean.False));
  Symbol params = as_pair(u, boolean.True),
         d = term(require_subarc(topology_state), Y, params);
  Theorem units = as_both(um, one),
          da = topology_implication(
              "arc-subarc", Y, params,
              as_both(logic_weaken(yes, ga),
                      as_both(units, as_distinct_parameters(u, boolean.True, um,
                                                            one, uneq)))),
          ends = topology_implication(
              "subarc-endpoints", Y, params,
              as_both(subarc_real(u, um),
                      subarc_real_constant(boolean.True, yes))),
          start = topology_equal_chain(logic_and_left(ends),
                                       logic_eq_symmetry(value)),
          sub = topology_implication("subarc-contained", Y, params, units);
  sub = topology_subset_chain(as_image(d), gi, total, sub,
                              as_union_part(fi, gi, true, yes));
  branches[0] =
      as_join_finish(law.y, d, da, as_both(start, logic_and_right(ends)), sub);
  proof_profile_leave();
  proof_profile_enter("arc surgery: first contact and splicing");
  /* Otherwise first contact on the second trace removes all unwanted overlaps.
   */
  Theorem compact =
              topology_implication("arc-compact", Y, Y, logic_weaken(no, ga)),
          closed = topology_implication("compact-closed", gi, gi, compact);
  FirstContact e =
      as_first(X, gi, logic_weaken(no, fa), closed,
               logic_and_right(logic_assume(no)), logic_weaken(no, meets));
  Symbol ei = as_image(e.f), end = as_value(e.f, boolean.True);
  Theorem bound = as_rewrite(
      logic_from_truth(no, set_subset_reflexive(set_singleton(end))),
      topology_guarded_argument(sets.Subset, logic_eq_symmetry(e.contact),
                                set_singleton(end), false));
  Theorem followed = topology_implication(
      "arc-follow-boundary-contained", as_pair(e.f, Y), as_pair(gi, q),
      as_both(as_both(e.arc, logic_weaken(no, ga)),
              as_both(logic_from_truth(no, set_subset_reflexive(gi)),
                      as_both(e.hit, as_both(logic_weaken(no, qm), bound)))));
  Symbol j = fol_witness(get_thm(followed)->y, true);
  Theorem props = fol_exists_eliminate(followed), old = logic_and_left(props),
          jarc = logic_and_left(old),
          jends = logic_and_left(logic_and_right(old)),
          unionSub = logic_apply(
              logic_from_truth(no,
                               proof_equation(set_union_monotone(ei, fi, gi))),
              e.sub),
          jsub = topology_subset_chain(as_image(j), set_union2(ei, gi), total,
                                       logic_and_right(props), unionSub);
  branches[1] = as_join_finish(
      law.y, j, jarc,
      as_both(topology_equal_chain(logic_and_left(jends), e.start),
              logic_and_right(jends)),
      jsub);
  proof_profile_leave();
  Theorem result =
      logic_or_cases(logic_from_truth(g, proof_symm(bool_or_complement(test))),
                     branches[0], branches[1]);
  fol_fold_end(&uf);
  as_end(&scopes);
  return result;
}
#include "arc-star.inc"
#include "arc-disjoint-star.inc"

TopologyDerivation topology_arc_surgery_derivation(const char *name) {
  if (!strcmp(name, "arc-trim-closed-targets"))
    return arc_trim_closed_targets;
  if (!strcmp(name, "arc-between-closed-targets"))
    return arc_between_closed_targets;
  if (!strcmp(name, "two-arcs-join"))
    return two_arcs_join;
  if (!strcmp(name, "arc-split-interior"))
    return arc_split_interior;
  if (!strcmp(name, "two-arcs-recenter"))
    return two_arcs_recenter;
  if (!strcmp(name, "three-arcs-protected-arm"))
    return three_arcs_protected_arm;
  if (!strcmp(name, "arc-endpoints-distinct"))
    return arc_endpoints_distinct;
  if (!strcmp(name, "protected-arcs-disjoint-star"))
    return protected_arcs_disjoint_star;
  if (!strcmp(name, "three-arcs-disjoint-star"))
    return three_arcs_disjoint_star;
  if (!strcmp(name, "three-arc-star-arms"))
    return three_arc_star_arms;
  return NULL;
}
