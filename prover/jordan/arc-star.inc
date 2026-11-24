/* Arc splitting and protected-arm surgery. The two nonprotected arms may
 * overlap; all containment/leaf-avoidance facts are kept for the next surgery.
 */
#include "definitions/jordan/star-surgery.h"
static Theorem star_false(Theorem yes, Theorem no) {
  no = topology_matched(no, unary(boolean.Not, get_thm(yes)->y));
  return logic_contradiction(yes, no, boolean.False);
}
static Theorem star_in_set(Theorem member, Symbol point, Theorem same) {
  return as_rewrite(member,
                    topology_guarded_argument(sets.In, same, point, true));
}
static Theorem star_not_subset(Symbol p, Symbol small, Symbol large,
                               Theorem sub, Theorem absent) {
  Symbol g = get_thm(sub)->x, h = term(boolean.And, g, set_in(p, small));
  Theorem hit = topology_subset_member(p, small, large, logic_weaken(h, sub),
                                       logic_and_right(logic_assume(h)));
  return topology_negate_after_contradiction(
      star_false(hit, logic_weaken(h, absent)));
}
static Theorem star_not_value(Theorem absent, Theorem eq, Symbol set) {
  return as_rewrite(absent, fol_predicate_congruence(
                                eq, unary(boolean.Not, set_in(context.Bvar0,
                                                              ctx_lift(set)))));
}
static Theorem arc_split_interior(void) {
  const char *deps[] = {"arc-subarc", "subarc-endpoints", "subarc-contained",
                        "subarc-image", "curve-endpoints"};
  as_prepare(deps, 5);
  require_real_theorem(topology_state, real_challenge("real-le-linear"));
  require_real_theorem(topology_state, real_challenge("real-le-antisymmetric"));
  SurgeryScopes scopes;
  as_begin(&scopes);
  FolFold uf;
  fol_unfold_begin(&uf, require_real_unit_interval(topology_state));
  ThmBody law = as_law("arc-split-interior");
  Symbol g = law.x, unit = require_real_unit_interval(topology_state),
         at = require_graph_apply(topology_state),
         interval = require_real_interval(topology_state),
         le = require_real_le(topology_state),
         a = term(require_subarc(topology_state), X, as_pair(Y, boolean.False)),
         b = term(require_subarc(topology_state), X, as_pair(Y, boolean.True)),
         ai = as_image(a), bi = as_image(b), c = as_value(X, Y),
         p = as_value(X, boolean.False), q = as_value(X, boolean.True),
         domain[2] = {term(interval, boolean.False, Y),
                      term(interval, Y, boolean.True)};
  Theorem given = logic_assume(g), arc = logic_and_left(given),
          rest = logic_and_right(given), ym = logic_and_left(rest),
          neq[2] = {logic_and_left(logic_and_right(rest)),
                    logic_and_right(logic_and_right(rest))},
          endUnit[2] = {subarc_unit_endpoint(boolean.False, g),
                        subarc_unit_endpoint(boolean.True, g)},
          yr = subarc_real(Y, ym),
          scalar = fol_rewrite(ym, subarc_unit_member(Y)),
          bounds = logic_and_right(scalar),
          high = subarc_strict_from_unequal(
              Y, boolean.True, yr, subarc_real_constant(boolean.True, g),
              logic_and_right(bounds), neq[1]);
  Theorem arcs[2], ends[2], subs[2], unitSub[2];
  Symbol endpoint[2] = {boolean.False, boolean.True}, curves[2] = {a, b};
  for (unsigned i = 0; i < 2; ++i) {
    Symbol params = as_pair(Y, endpoint[i]);
    Theorem units = as_both(ym, endUnit[i]);
    arcs[i] = topology_implication(
        "arc-subarc", X, params,
        as_both(arc,
                as_both(units, as_distinct_parameters(Y, endpoint[i], ym,
                                                      endUnit[i], neq[i]))));
    ends[i] =
        topology_implication("subarc-endpoints", X, params,
                             as_both(yr, subarc_real_constant(endpoint[i], g)));
    subs[i] = topology_implication("subarc-contained", X, params, units);
    unitSub[i] =
        i ? subarc_interval_unit_subset(Y, boolean.True, ym, endUnit[1])
          : subarc_interval_unit_subset(boolean.False, Y, endUnit[0], ym);
  }
  Theorem notBelow = fol_rewrite(
              logic_and_left(bounds),
              proof_symm(proof_equation_symm(proof_instantiate(
                  boolean.involution, term(le, boolean.False, Y), Y)))),
          imageEq[2];
  notBelow = fol_rewrite_reverse(
      notBelow,
      proof_diagonal_congruence(
          boolean.Not, topology_opened(require_real_less(topology_state), Y,
                                       boolean.False)));
  /* weak Y>=0 is precisely not(Y<0). */
  imageEq[0] = subarc_selected_image(X, Y, boolean.False, notBelow, false);
  imageEq[1] = subarc_selected_image(X, Y, boolean.True, high, true);
  Theorem inj = logic_and_right(fol_rewrite(
      arc, topology_opened(require_plane_arc(topology_state), X, X)));
  Symbol meet = set_intersect2(ai, bi), single = set_singleton(c),
         z = set_subset_witness(meet, single),
         h = term(boolean.And, g, set_in(z, meet));
  Theorem both = fol_rewrite(logic_and_right(logic_assume(h)),
                             set_intersection_membership(z, ai, bi)),
          um[2], values[2], parts[2];
  Symbol u[2];
  for (unsigned i = 0; i < 2; ++i) {
    Theorem hit = star_in_set(i ? logic_and_right(both) : logic_and_left(both),
                              z, logic_weaken(h, imageEq[i]));
    Theorem ex = fol_rewrite(hit, curve_image_member(z, X, domain[i]));
    u[i] = fol_witness(get_thm(ex)->y, true);
    Theorem data = fol_exists_eliminate(ex), member = logic_and_left(data);
    values[i] = logic_and_right(data);
    parts[i] = fol_rewrite(member,
                           topology_interval_member(u[i], i ? Y : boolean.False,
                                                    i ? boolean.True : Y));
    um[i] = topology_subset_member(u[i], domain[i], unit,
                                   logic_weaken(h, unitSub[i]), member);
  }
  Theorem equal = subarc_inject(
      X, unit, u[0], u[1], logic_weaken(h, inj), um[0], um[1],
      topology_equal_chain(logic_eq_symmetry(values[0]), values[1]));
  Theorem upper = logic_and_right(logic_and_right(parts[0])),
          lower = logic_and_left(logic_and_right(parts[1]));
  lower = as_rewrite(
      lower, topology_guarded_argument(le, logic_eq_symmetry(equal), Y, true));
  Theorem cut = subarc_antisymmetric(u[0], Y, logic_and_left(parts[0]),
                                     logic_weaken(h, yr), upper, lower);
  Theorem zc = topology_equal_chain(
      values[0], topology_guarded_argument(at, cut, X, true));
  Theorem bound = set_subset_intro(
      meet, single,
      logic_curry(fol_rewrite_reverse(zc, set_singleton_membership(z, c))));
  Theorem centerOn[2];
  for (unsigned i = 0; i < 2; ++i) {
    Theorem startOn = logic_and_left(logic_from_truth(
        g, topology_truth("curve-endpoints", curves[i], curves[i])));
    centerOn[i] =
        as_member_value(startOn, logic_and_left(ends[i]), as_image(curves[i]));
  }
  Theorem centerMeet =
              fol_rewrite_reverse(as_both(centerOn[0], centerOn[1]),
                                  set_intersection_membership(c, ai, bi)),
          exact = logic_apply(
              logic_from_truth(
                  g, proof_equation(set_singleton_upper_equal(meet, c))),
              as_both(bound, centerMeet)),
          absent[2];
  for (unsigned i = 0; i < 2; ++i) {
    unsigned other = 1 - i;
    Symbol ep = other ? boolean.True : boolean.False, point = other ? q : p,
           inside = i ? bi : ai, elsewhere = other ? bi : ai,
           bad = term(boolean.And, g, set_in(point, inside));
    Theorem otherEnd = logic_and_right(logic_from_truth(
        bad, topology_truth("curve-endpoints", curves[other], curves[other])));
    otherEnd = as_member_value(
        otherEnd, logic_weaken(bad, logic_and_right(ends[other])), elsewhere);
    Theorem am = i ? otherEnd : logic_and_right(logic_assume(bad)),
            bm = i ? logic_and_right(logic_assume(bad)) : otherEnd;
    Theorem hit = fol_rewrite_reverse(
        as_both(am, bm), set_intersection_membership(point, ai, bi));
    hit = star_in_set(hit, point, logic_weaken(bad, exact));
    Theorem pc = fol_rewrite(hit, set_singleton_membership(point, c));
    Theorem parameter = subarc_inject(
        X, unit, Y, ep, logic_weaken(bad, inj), logic_weaken(bad, ym),
        logic_weaken(bad, endUnit[other]), logic_eq_symmetry(pc));
    absent[i] = topology_negate_after_contradiction(
        star_false(parameter, logic_weaken(bad, neq[other])));
  }
  Theorem result =
      as_both(as_both(arcs[0], arcs[1]),
              as_both(as_both(ends[0], ends[1]),
                      as_both(as_both(subs[0], subs[1]),
                              as_both(as_both(absent[0], absent[1]), exact))));
  fol_fold_end(&uf);
  as_end(&scopes);
  return result;
}

static Theorem star_absent_union(Symbol p, Symbol a, Symbol b, Theorem na,
                                 Theorem nb) {
  Theorem none = fol_rewrite_reverse(as_both(na, nb),
                                     bool_not_or(set_in(p, a), set_in(p, b)));
  return fol_rewrite_reverse(
      none,
      proof_diagonal_congruence(boolean.Not, set_union2_membership(p, a, b)));
}
static Theorem star_distinct(Symbol a, Symbol b, Symbol set, Theorem member,
                             Theorem absent) {
  Symbol g = get_thm(member)->x, h = term(boolean.And, g, eq_value(a, b));
  Theorem hit = as_member_value(logic_weaken(h, member),
                                logic_and_right(logic_assume(h)), set);
  return topology_negate_after_contradiction(
      star_false(hit, logic_weaken(h, absent)));
}
static Theorem two_arcs_recenter(void) {
  const char *deps[] = {"arc-split-interior", "two-arcs-join",
                        "curve-endpoints"};
  as_prepare(deps, 3);
  SurgeryScopes scopes;
  as_begin(&scopes);
  FolFold uf;
  fol_unfold_begin(&uf, require_real_unit_interval(topology_state));
  ThmBody law = as_law("two-arcs-recenter");
  Symbol guard = law.x, f = boolean.P0, g = boolean.P1, fi = as_image(f),
         gi = as_image(g), total = set_union2(fi, gi),
         p = as_value(f, boolean.False), q = as_value(f, boolean.True),
         r = as_value(g, boolean.True);
  Theorem given = logic_assume(guard), arcs = logic_and_left(given),
          rest = logic_and_right(given), shared = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem avoid = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem member = topology_matched(logic_and_left(rest), set_in(Y, fi)),
          ne = logic_and_right(rest), pre = as_preimage(f, Y, member);
  Symbol u = fol_witness(get_thm(pre)->y, true);
  Theorem data = fol_exists_eliminate(pre), um = logic_and_left(data),
          value = logic_and_right(data), neq[2];
  Symbol ep[2] = {boolean.False, boolean.True};
  for (unsigned i = 0; i < 2; ++i) {
    Symbol h = term(boolean.And, guard, eq_value(u, ep[i]));
    Theorem equal = topology_equal_chain(
        logic_weaken(h, value),
        topology_guarded_argument(require_graph_apply(topology_state),
                                  logic_and_right(logic_assume(h)), f, true));
    neq[i] = topology_negate_after_contradiction(star_false(
        equal, logic_weaken(h, i ? logic_and_right(ne) : logic_and_left(ne))));
  }
  Theorem split = topology_implication(
              "arc-split-interior", f, u,
              as_both(logic_and_left(arcs),
                      as_both(um, as_both(neq[0], neq[1])))),
          pieces = logic_and_left(split);
  rest = logic_and_right(split);
  Theorem ends = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem subs = logic_and_left(rest),
          prefixAvoid = logic_and_left(logic_and_left(logic_and_right(rest)));
  Symbol prefix =
             term(require_subarc(topology_state), f, as_pair(u, boolean.False)),
         tail =
             term(require_subarc(topology_state), f, as_pair(u, boolean.True)),
         pi = as_image(prefix), ti = as_image(tail);
  Theorem prefixStart = topology_equal_chain(
              logic_and_left(logic_and_left(ends)), logic_eq_symmetry(value)),
          tailStart = topology_equal_chain(
              logic_and_left(logic_and_right(ends)), logic_eq_symmetry(value)),
          prefixEnd = logic_and_right(logic_and_left(ends)),
          tailEnd = logic_and_right(logic_and_right(ends)),
          pOnPrefix = as_member_value(
              logic_and_right(logic_from_truth(
                  guard, topology_truth("curve-endpoints", prefix, prefix))),
              prefixEnd, pi),
          pOnG = as_member_value(
              logic_and_left(logic_from_truth(
                  guard, topology_truth("curve-endpoints", g, g))),
              shared, gi),
          meet = as_meets(pi, gi, p, pOnPrefix, pOnG),
          yr = star_distinct(Y, r, fi, member, logic_and_left(avoid)),
          distinct = as_rewrite(
              yr,
              fol_predicate_congruence(
                  logic_eq_symmetry(prefixStart),
                  unary(boolean.Not, eq_value(context.Bvar0, ctx_lift(r)))));
  Theorem joined = topology_implication(
      "two-arcs-join", prefix, g,
      as_both(as_both(logic_and_left(pieces), logic_and_right(arcs)),
              as_both(meet, distinct)));
  Symbol j = fol_witness(get_thm(joined)->y, true);
  Theorem props = fol_exists_eliminate(joined), ja = logic_and_left(props),
          jr = logic_and_right(props), jends = logic_and_left(jr),
          jsub = logic_and_right(jr);
  Theorem fiSub = as_union_part(fi, gi, false, guard),
          tailSub = topology_subset_chain(ti, fi, total, logic_and_right(subs),
                                          fiSub),
          unionSub = logic_apply(
              logic_from_truth(guard,
                               proof_equation(set_union_monotone(pi, fi, gi))),
              logic_and_left(subs));
  jsub = topology_subset_chain(as_image(j), set_union2(pi, gi), total, jsub,
                               unionSub);
  Theorem tailAvoid = star_not_subset(r, ti, fi, logic_and_right(subs),
                                      logic_and_left(avoid)),
          unionAvoid =
              star_absent_union(q, pi, gi, prefixAvoid, logic_and_right(avoid)),
          joinAvoid = star_not_subset(q, as_image(j), set_union2(pi, gi),
                                      logic_and_right(jr), unionAvoid);
  Theorem result = fol_exists_intro(
      law.y, as_pair(tail, j),
      as_both(
          as_both(logic_and_right(pieces), ja),
          as_both(as_both(tailStart, topology_equal_chain(logic_and_left(jends),
                                                          prefixStart)),
                  as_both(as_both(tailEnd, logic_and_right(jends)),
                          as_both(as_both(tailSub, jsub),
                                  as_both(tailAvoid, joinAvoid))))));
  fol_fold_end(&uf);
  as_end(&scopes);
  return result;
}

typedef struct {
  Symbol f;
  Theorem arc, start, end, sub, avoid[3];
} StarArm;
typedef struct {
  Symbol h[3], image[3], q[3], p, k, total, c;
  Theorem arc[3], start[3], avoid[3][3], contact, centerOnH0;
  StarArm protected;
} StarData;
static Theorem star_contact(StarData *d, StarArm arm) {
  Symbol g = get_thm(arm.arc)->x, ai = as_image(d->protected.f),
         bi = as_image(arm.f), c = d->c;
  Theorem centerOn = as_member_value(
              logic_and_left(logic_from_truth(
                  g, topology_truth("curve-endpoints", arm.f, arm.f))),
              arm.start, bi),
          centerProtected = logic_and_left(logic_from_truth(
              g, topology_truth("curve-endpoints", d->protected.f,
                                d->protected.f))),
          reverse = fol_rewrite(
              logic_weaken(g, d->contact),
              proof_congruence(equality_axioms.Eq,
                               set_lattice_commutative(false, ai, d->k),
                               proof_refl(set_singleton(c))));
  Theorem contact = as_contact_subset(bi, d->k, ai, c, arm.sub, reverse,
                                      centerOn, centerProtected);
  return fol_rewrite(contact,
                     proof_congruence(equality_axioms.Eq,
                                      set_lattice_commutative(false, bi, ai),
                                      proof_refl(set_singleton(c))));
}
static Theorem star_finish(StarData *d, Symbol ex, StarArm b, StarArm c) {
  Symbol g = get_thm(b.arc)->x, arms = require_three_arc_arms(topology_state),
         tuple = as_pair(d->protected.f, as_pair(b.f, c.f));
  StarArm a = d->protected;
  a.arc = logic_weaken(g, a.arc);
  a.end = logic_weaken(g, a.end);
  a.sub = logic_weaken(g, a.sub);
  a.start = topology_exact_under(g, proof_refl(d->c));
  for (unsigned i = 1; i < 3; ++i)
    a.avoid[i] = logic_weaken(g, a.avoid[i]);
  StarArm v[3] = {a, b, c};
  Theorem absent[3][3];
  for (unsigned i = 0; i < 3; ++i)
    for (unsigned j = 0; j < 3; ++j)
      if (i != j)
        absent[i][j] = star_not_value(
            v[i].avoid[j], logic_eq_symmetry(v[j].end), as_image(v[i].f));
  Theorem sameStarts = as_both(b.start, c.start),
          raw = as_both(
              as_both(a.arc, as_both(b.arc, c.arc)),
              as_both(sameStarts,
                      as_both(as_both(absent[0][1], absent[0][2]),
                              as_both(as_both(absent[1][0], absent[1][2]),
                                      as_both(absent[2][0], absent[2][1]))))),
          valid = fol_rewrite_reverse(raw, topology_opened(arms, tuple, tuple)),
          ends = as_both(a.end, as_both(b.end, c.end)), bounds[3];
  for (unsigned i = 0; i < 3; ++i) {
    Symbol from = i ? d->k : d->image[0];
    Theorem larger = as_union_part(d->image[0], d->k, i != 0, g);
    bounds[i] = topology_subset_chain(as_image(v[i].f), from, d->total,
                                      v[i].sub, larger);
  }
  return fol_exists_intro(
      ex, tuple,
      as_both(
          valid,
          as_both(ends,
                  as_both(as_both(bounds[0], as_both(bounds[1], bounds[2])),
                          as_both(star_contact(d, b), star_contact(d, c))))));
}
static StarArm star_original(StarData *d, unsigned i, Symbol g,
                             Theorem oldCenter) {
  StarArm a = {0};
  a.f = d->h[i];
  a.arc = logic_weaken(g, d->arc[i]);
  a.start = topology_equal_chain(logic_weaken(g, d->start[i]),
                                 logic_eq_symmetry(oldCenter));
  a.end = topology_exact_under(g, proof_refl(d->q[i]));
  a.sub = as_union_part(d->image[1], d->image[2], i == 2, g);
  for (unsigned j = 0; j < 3; ++j)
    if (i != j)
      a.avoid[j] = logic_weaken(g, d->avoid[i][j]);
  return a;
}
/* Every branch supplies the same remaining-arm interface. The final
 * three-arm contract and protected intersections are assembled only once. */
static Theorem star_pair_intro(Symbol ex, StarArm a, StarArm b) {
  return fol_exists_intro(
      ex, as_pair(a.f, b.f),
      as_both(as_both(a.arc, b.arc),
              as_both(as_both(a.start, b.start),
                      as_both(as_both(a.end, b.end),
                              as_both(as_both(a.sub, b.sub),
                                      as_both(a.avoid[2], b.avoid[1]))))));
}
static Theorem star_moved(StarData *d, Symbol ex, unsigned first,
                          Theorem member, Theorem different) {
  unsigned second = 3 - first;
  Symbol g = get_thm(member)->x;
  Theorem same = topology_equal_chain(
              logic_weaken(g, d->start[second]),
              logic_eq_symmetry(logic_weaken(g, d->start[first]))),
          neStart = as_rewrite(
              different,
              fol_predicate_congruence(
                  logic_eq_symmetry(logic_weaken(g, d->start[first])),
                  unary(boolean.Not, eq_value(ctx_lift(d->c), context.Bvar0)))),
          neEnd = star_distinct(d->c, d->q[first], d->image[0],
                                logic_weaken(g, d->centerOnH0),
                                logic_weaken(g, d->avoid[0][first]));
  Theorem recentered = topology_implication(
      "two-arcs-recenter", as_pair(d->h[first], d->h[second]), d->c,
      as_both(as_both(logic_weaken(g, d->arc[first]),
                      logic_weaken(g, d->arc[second])),
              as_both(same,
                      as_both(as_both(logic_weaken(g, d->avoid[first][second]),
                                      logic_weaken(g, d->avoid[second][first])),
                              as_both(member, as_both(neStart, neEnd))))));
  if (first == 1)
    return topology_matched(recentered, ex);
  Symbol pair = fol_witness(get_thm(recentered)->y, true);
  Theorem props = fol_exists_eliminate(recentered),
          arcs = logic_and_left(props), r = logic_and_right(props),
          starts = logic_and_left(r);
  r = logic_and_right(r);
  Theorem ends = logic_and_left(r);
  r = logic_and_right(r);
  Theorem subsets = logic_and_left(r), avoids = logic_and_right(r);
  StarArm a[3] = {{0}};
  for (unsigned j = 0; j < 2; ++j) {
    unsigned i = j ? second : first;
    a[i].f = unary(j ? boolean.P1 : boolean.P0, pair);
    a[i].arc = j ? logic_and_right(arcs) : logic_and_left(arcs);
    a[i].start = j ? logic_and_right(starts) : logic_and_left(starts);
    a[i].end = j ? logic_and_right(ends) : logic_and_left(ends);
    a[i].sub = j ? logic_and_right(subsets) : logic_and_left(subsets);
    if (first == 2)
      a[i].sub = fol_rewrite(
          a[i].sub, proof_congruence(sets.Subset, proof_refl(as_image(a[i].f)),
                                     set_lattice_commutative(true, d->image[2],
                                                             d->image[1])));
    a[i].avoid[j ? first : second] =
        j ? logic_and_right(avoids) : logic_and_left(avoids);
  }
  return star_pair_intro(ex, a[1], a[2]);
}
static Theorem three_arcs_protected_arm(void) {
  const char *deps[] = {"two-arcs-recenter",  "first-contact-restriction",
                        "arc-compact",        "compact-union",
                        "compact-closed",     "arc-reversed",
                        "reversed-endpoints", "reversed-image",
                        "curve-endpoints"};
  as_prepare(deps, 9);
  SurgeryScopes scopes;
  as_begin(&scopes);
  FolFold named;
  Symbol arms = require_three_arc_arms(topology_state);
  fol_fold_begin(&named, arms);
  ThmBody law = as_law("three-arcs-protected-arm");
  StarData d = {0};
  d.h[0] = X;
  d.h[1] = unary(boolean.P0, Y);
  d.h[2] = unary(boolean.P1, Y);
  for (unsigned i = 0; i < 3; ++i) {
    d.image[i] = as_image(d.h[i]);
    d.q[i] = as_value(d.h[i], boolean.True);
  }
  d.p = as_value(X, boolean.False);
  d.k = set_union2(d.image[1], d.image[2]);
  d.total = set_union2(d.image[0], d.k);
  Theorem given =
              fol_rewrite(logic_assume(law.x),
                          topology_opened(arms, as_pair(X, Y), as_pair(X, Y))),
          arcs = logic_and_left(given), rest = logic_and_right(given),
          starts = logic_and_left(rest), avoid = logic_and_right(rest);
  d.arc[0] = logic_and_left(arcs);
  d.arc[1] = logic_and_left(logic_and_right(arcs));
  d.arc[2] = logic_and_right(logic_and_right(arcs));
  d.start[0] = topology_exact_under(law.x, proof_refl(d.p));
  d.start[1] = logic_and_left(starts);
  d.start[2] = logic_and_right(starts);
  Theorem rows[3] = {logic_and_left(avoid),
                     logic_and_left(logic_and_right(avoid)),
                     logic_and_right(logic_and_right(avoid))};
  for (unsigned i = 0; i < 3; ++i) {
    unsigned k = 0;
    for (unsigned j = 0; j < 3; ++j)
      if (i != j) {
        d.avoid[i][j] =
            k++ ? logic_and_right(rows[i]) : logic_and_left(rows[i]);
        d.avoid[i][j] = topology_matched(
            d.avoid[i][j], unary(boolean.Not, set_in(d.q[j], d.image[i])));
      }
  }
  proof_profile_enter("protected arm: first contact");
  Symbol g = law.x, reverse = unary(require_reversed_curve(topology_state), X),
         ri = as_image(reverse);
  Theorem outside = star_absent_union(d.q[0], d.image[1], d.image[2],
                                      d.avoid[1][0], d.avoid[2][0]),
          revEnds =
              logic_from_truth(g, topology_truth("reversed-endpoints", X, X)),
          revOutside = star_not_value(
              outside, logic_eq_symmetry(logic_and_left(revEnds)), d.k),
          compact = topology_implication(
              "compact-union", d.image[1], d.image[2],
              as_both(
                  topology_implication("arc-compact", d.h[1], d.h[1], d.arc[1]),
                  topology_implication("arc-compact", d.h[2], d.h[2],
                                       d.arc[2]))),
          closed = topology_implication("compact-closed", d.k, d.k, compact),
          pOn = as_member_value(
              logic_and_left(logic_from_truth(
                  g, topology_truth("curve-endpoints", d.h[1], d.h[1]))),
              d.start[1], d.image[1]);
  pOn = fol_rewrite_reverse(logic_or_intro(pOn, set_in(d.p, d.image[2]), false),
                            set_union2_membership(d.p, d.image[1], d.image[2]));
  Theorem rEndHit = as_member_value(
              pOn, logic_eq_symmetry(logic_and_right(revEnds)), d.k),
          rEndOn = logic_and_right(logic_from_truth(
              g, topology_truth("curve-endpoints", reverse, reverse))),
          rArc = topology_implication("arc-reversed", X, X, d.arc[0]),
          meets = as_meets(ri, d.k, as_value(reverse, boolean.True), rEndOn,
                           rEndHit);
  FirstContact e = as_first(reverse, d.k, rArc, closed, revOutside, meets);
  StarArm *a = &d.protected;
  a->f = unary(require_reversed_curve(topology_state), e.f);
  d.c = as_value(a->f, boolean.False);
  Theorem ends = logic_from_truth(
              g, topology_truth("reversed-endpoints", e.f, e.f)),
          image =
              topology_exact_truth(topology_truth("reversed-image", e.f, e.f)),
          oldImage =
              topology_exact_truth(topology_truth("reversed-image", X, X));
  a->arc = topology_implication("arc-reversed", e.f, e.f, e.arc);
  a->start = topology_exact_under(g, proof_refl(d.c));
  a->end = topology_equal_chain(
      logic_and_right(ends),
      topology_equal_chain(e.start, logic_and_left(revEnds)));
  a->sub = fol_rewrite(
      e.sub, proof_congruence(sets.Subset, proof_symm(image), oldImage));
  d.contact = fol_rewrite(
      e.contact,
      proof_congruence(equality_axioms.Eq,
                       proof_congruence(require_intersection(topology_state),
                                        proof_symm(image), proof_refl(d.k)),
                       proof_refl(set_singleton(as_value(e.f, boolean.True)))));
  d.contact = as_rewrite(
      d.contact,
      topology_guarded_argument(
          equality_axioms.Eq,
          fol_object_congruence(logic_eq_symmetry(logic_and_left(ends)),
                                set_singleton(context.Bvar0)),
          set_intersect2(as_image(a->f), d.k), true));
  Theorem centerInK = as_member_value(
              e.hit, logic_eq_symmetry(logic_and_left(ends)), d.k),
          centerOn = logic_and_left(logic_from_truth(
              g, topology_truth("curve-endpoints", a->f, a->f)));
  d.centerOnH0 =
      topology_subset_member(d.c, as_image(a->f), d.image[0], a->sub, centerOn);
  for (unsigned i = 1; i < 3; ++i)
    a->avoid[i] = star_not_subset(d.q[i], as_image(a->f), d.image[0], a->sub,
                                  d.avoid[0][i]);
  proof_profile_leave();
  proof_profile_enter("protected arm: remaining arms");
  Symbol equal = eq_value(d.c, d.p), yes = term(boolean.And, g, equal),
         no = term(boolean.And, g, unary(boolean.Not, equal));
  Theorem oldCenter = logic_and_right(logic_assume(yes)), branches[2];
  Theorem template =
      topology_truth("two-arcs-recenter", as_pair(d.h[1], d.h[2]), d.c);
  Symbol remaining = topology_application(get_thm(template)->f, boolean.Impl).y;
  branches[0] = star_pair_intro(remaining, star_original(&d, 1, yes, oldCenter),
                                star_original(&d, 2, yes, oldCenter));
  Theorem where =
              fol_rewrite(logic_weaken(no, centerInK),
                          set_union2_membership(d.c, d.image[1], d.image[2])),
          moved[2];
  for (unsigned i = 1; i < 3; ++i) {
    Symbol h = term(boolean.And, no, set_in(d.c, d.image[i]));
    moved[i - 1] =
        star_moved(&d, remaining, i, logic_and_right(logic_assume(h)),
                   logic_weaken(h, logic_and_right(logic_assume(no))));
  }
  branches[1] = logic_or_cases(where, moved[0], moved[1]);
  Theorem selection =
      logic_or_cases(logic_from_truth(g, proof_symm(bool_or_complement(equal))),
                     branches[0], branches[1]);
  proof_profile_leave();
  proof_profile_enter("protected arm: assemble");
  Symbol pair = fol_witness(get_thm(selection)->y, true);
  Theorem props = fol_exists_eliminate(selection),
          newArcs = logic_and_left(props), r = logic_and_right(props),
          newStarts = logic_and_left(r);
  r = logic_and_right(r);
  Theorem newEnds = logic_and_left(r);
  r = logic_and_right(r);
  Theorem newSubs = logic_and_left(r), newAvoid = logic_and_right(r),
          noQ0 = star_absent_union(d.q[0], d.image[1], d.image[2],
                                   d.avoid[1][0], d.avoid[2][0]);
  StarArm others[2] = {{0}};
  for (unsigned i = 0; i < 2; ++i) {
    StarArm *b = &others[i];
    b->f = unary(i ? boolean.P1 : boolean.P0, pair);
    b->arc = i ? logic_and_right(newArcs) : logic_and_left(newArcs);
    b->start = i ? logic_and_right(newStarts) : logic_and_left(newStarts);
    b->end = i ? logic_and_right(newEnds) : logic_and_left(newEnds);
    b->sub = i ? logic_and_right(newSubs) : logic_and_left(newSubs);
    b->avoid[i ? 1 : 2] =
        i ? logic_and_right(newAvoid) : logic_and_left(newAvoid);
    b->avoid[0] = star_not_subset(d.q[0], as_image(b->f), d.k, b->sub, noQ0);
  }
  Theorem result = star_finish(&d, law.y, others[0], others[1]);
  proof_profile_leave();
  fol_fold_end(&named);
  as_end(&scopes);
  return result;
}
