#include "definitions/jordan/complementary-arcs.h"
#include "definitions/jordan/subarcs.h"
#include "subarc-internal.h"

static Symbol ca_pair(Symbol a, Symbol b) { return term(boolean.Pair, a, b); }
static Symbol ca_value(Symbol f, Symbol t) {
  return term(require_graph_apply(topology_state), f, t);
}
static Symbol ca_interval(Symbol a, Symbol b) {
  return term(require_real_interval(topology_state), a, b);
}
static Symbol ca_image(Symbol f, Symbol d) {
  return term(require_curve_image_on(topology_state), f, d);
}
static ThmBody ca_law(const char *name) {
  Symbol c =
      definition_require(topology_state, &jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c, X, Y))->f,
                              boolean.Impl);
}
static void ca_prepare(const char **deps, size_t n) {
  for (size_t i = 0; i < n; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
}
static Theorem ca_member_rewrite(Theorem member, Theorem value, Symbol set) {
  return fol_eq_rewrite_bounded(
      member, topology_guarded_argument(sets.In, value, set, false), NULL);
}
static Theorem ca_set_rewrite(Theorem member, Symbol p, Theorem seteq) {
  return fol_eq_rewrite_bounded(
      member, topology_guarded_argument(sets.In, seteq, p, true), NULL);
}
/* An injective graph reflects membership in an image of a smaller domain. */
static Theorem ca_pull_member(Symbol f, Symbol d, Symbol t, Theorem inj,
                              Theorem tm, Theorem sub, Theorem image) {
  Symbol unit = require_real_unit_interval(topology_state),
         g = get_thm(image)->x;
  Theorem ex = fol_rewrite(image, curve_image_member(ca_value(f, t), f, d));
  Symbol e = get_thm(ex)->y, u = fol_witness(e, true);
  Symbol h = g;
  Theorem chosen = fol_exists_eliminate(ex), m = logic_and_left(chosen),
          eq = logic_and_right(chosen);
  Theorem um = topology_subset_member(u, d, unit, logic_weaken(h, sub), m);
  Theorem same = subarc_inject(f, unit, t, u, logic_weaken(h, inj),
                               logic_weaken(h, tm), um, eq);
  return ca_member_rewrite(m, logic_eq_symmetry(same), d);
}
static Theorem ca_interval_closed(Symbol f, Symbol a, Symbol b, Theorem cont) {
  Symbol g = get_thm(cont)->x, d = ca_interval(a, b);
  Theorem compact = topology_implication(
      "continuous-image-compact", f, d,
      bool_implications_conjoin(
          cont,
          bool_implications_conjoin(
              logic_from_truth(g, interval_subset_reals(a, b)),
              logic_from_truth(g, topology_truth("interval-compact", a, b)))));
  return topology_implication("compact-closed", ca_image(f, d), Y, compact);
}
static Theorem ca_image_unit(Symbol f) {
  return topology_chain(
      topology_opened(require_curve_image(topology_state), f, f),
      proof_symm(topology_opened(require_curve_image_on(topology_state), f,
                                 require_real_unit_interval(topology_state))));
}
static Theorem ca_unit_alias(void) {
  return topology_chain(
      topology_opened(require_real_unit_interval(topology_state), X, Y),
      proof_symm(topology_opened(require_real_interval(topology_state),
                                 boolean.False, boolean.True)));
}
/* The exact image of [0,1] is the union of the two adjacent interval images. */
static Theorem ca_split_cover(Symbol f, Symbol t, Theorem tm) {
  Symbol g = get_thm(tm)->x, on = require_curve_image_on(topology_state);
  Theorem bounds = logic_and_right(fol_rewrite(tm, subarc_unit_member(t)));
  Theorem split = topology_implication(
      "interval-split", ca_pair(boolean.False, t), boolean.True, bounds);
  Theorem image = topology_guarded_argument(on, split, f, true);
  image = topology_equal_chain(
      image, topology_exact_under(
                 g, subarc_curve_image_union(f, ca_interval(boolean.False, t),
                                             ca_interval(t, boolean.True))));
  Theorem alias = topology_chain(
      ca_image_unit(f), proof_congruence(on, proof_refl(f), ca_unit_alias()));
  return topology_equal_chain(topology_exact_under(g, alias), image);
}
static Theorem arc_connected_endpoints(void) {
  const char *deps[] = {"connected-closed-cover",   "interval-split",
                        "interval-contained",       "interval-compact",
                        "continuous-image-compact", "compact-closed"};
  ca_prepare(deps, sizeof deps / sizeof *deps);
  require_real_theorem(topology_state, real_challenge("real-le-antisymmetric"));
  require_real_theorem(topology_state, real_challenge("real-normalize"));
  SubarcScopes scopes;
  subarc_begin(&scopes);
  FolOperator ops[] = {{require_plane_connected(topology_state), 0, 1},
                       {require_plane_closed(topology_state), 0, 1},
                       {sets.Disjoint, 0, 2},
                       {require_intersection(topology_state), 0, 2}};
  FolFold folds[4];
  fol_operators_begin(folds, 4, ops);
  ThmBody law = ca_law("arc-connected-endpoints");
  Symbol g = law.x, f = X, subset = Y,
         unit = require_real_unit_interval(topology_state),
         image = unary(require_curve_image(topology_state), f);
  Theorem given = logic_assume(g), arc = logic_and_left(given),
          rest = logic_and_right(given), conn = logic_and_left(rest),
          sub = logic_and_left(logic_and_right(rest)),
          ends = logic_and_right(logic_and_right(rest));
  Theorem def = fol_rewrite(
              arc, topology_opened(require_plane_arc(topology_state), f, f)),
          cont = logic_and_left(def), inj = logic_and_right(def);
  Symbol p = set_subset_witness(image, subset),
         h = term(boolean.And, g, set_in(p, image)), test = set_in(p, subset),
         k = term(boolean.And, h, unary(boolean.Not, test));
  Theorem imageMember =
      fol_rewrite(logic_weaken(k, logic_and_right(logic_assume(h))),
                  proof_congruence(sets.In, proof_refl(p), ca_image_unit(f)));
  Theorem ex = fol_rewrite(imageMember, curve_image_member(p, f, unit));
  Symbol e = get_thm(ex)->y, t = fol_witness(e, true);
  Symbol l = k;
  Theorem data = fol_exists_eliminate(ex), tm = logic_and_left(data),
          pt = logic_and_right(data);
  Symbol doms[] = {ca_interval(boolean.False, t), ca_interval(t, boolean.True)},
         parts[] = {ca_image(f, doms[0]), ca_image(f, doms[1])};
  Theorem closed[2] = {
      ca_interval_closed(f, boolean.False, t, logic_weaken(l, cont)),
      ca_interval_closed(f, t, boolean.True, logic_weaken(l, cont))};
  Theorem domainSubs[2] = {
      subarc_interval_unit_subset(boolean.False, t,
                                  subarc_unit_endpoint(boolean.False, l), tm),
      subarc_interval_unit_subset(t, boolean.True, tm,
                                  subarc_unit_endpoint(boolean.True, l))};
  Theorem cover = fol_eq_rewrite_bounded(
      logic_weaken(l, sub),
      topology_guarded_argument(sets.Subset, ca_split_cover(f, t, tm), subset,
                                true),
      NULL);
  /* Both interval images can meet only at f(t), which was assumed absent. */
  Symbol overlap = set_intersect2(parts[0], parts[1]);
  Theorem ddef = set_disjoint_definition(subset, overlap);
  Symbol all = get_thm(ddef)->f, z = fol_witness(all, false),
         m = term(boolean.And, l, set_in(z, subset)),
         n = term(boolean.And, m, set_in(z, overlap));
  Theorem both =
      fol_rewrite(logic_and_right(logic_assume(n)),
                  set_intersection_membership(z, parts[0], parts[1]));
  Theorem first =
      fol_rewrite(logic_and_left(both), curve_image_member(z, f, doms[0]));
  Symbol ee = get_thm(first)->y, u = fol_witness(ee, true), r = n;
  Theorem ud = fol_exists_eliminate(first), um = logic_and_left(ud),
          zu = logic_and_right(ud),
          uunit = topology_subset_member(u, doms[0], unit,
                                         logic_weaken(r, domainSubs[0]), um);
  Theorem other =
      ca_member_rewrite(logic_weaken(r, logic_and_right(both)), zu, parts[1]);
  Theorem ur = ca_pull_member(f, doms[1], u, logic_weaken(r, inj), uunit,
                              logic_weaken(r, domainSubs[1]), other);
  Theorem lb = fol_rewrite(um, topology_interval_member(u, boolean.False, t)),
          rb = fol_rewrite(ur, topology_interval_member(u, t, boolean.True));
  Theorem ut = subarc_antisymmetric(u, t, logic_and_left(lb),
                                    subarc_real(t, logic_weaken(r, tm)),
                                    logic_and_right(logic_and_right(lb)),
                                    logic_and_left(logic_and_right(rb)));
  Theorem zp = topology_equal_chain(
      topology_equal_chain(
          zu, topology_guarded_argument(require_graph_apply(topology_state), ut,
                                        f, true)),
      logic_eq_symmetry(logic_weaken(r, pt)));
  Theorem pm = ca_member_rewrite(
      logic_weaken(r, logic_and_right(logic_assume(m))), zp, subset);
  Theorem impossible = logic_contradiction(
      pm, logic_extract(r, unary(boolean.Not, test)), boolean.False);
  Theorem apart = fol_rewrite_reverse(
      fol_all_intro(
          all, logic_curry(topology_negate_after_contradiction(impossible))),
      ddef);
  Theorem sides = topology_implication(
      "connected-closed-cover", subset, ca_pair(parts[0], parts[1]),
      bool_implications_conjoin(
          logic_weaken(l, conn),
          bool_implications_conjoin(
              bool_implications_conjoin(closed[0], closed[1]),
              bool_implications_conjoin(cover, apart))));
  Theorem answers[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol s = term(boolean.And, l, set_subset(subset, parts[i])),
           endpoint = i ? boolean.False : boolean.True;
    Theorem end =
        logic_weaken(s, i ? logic_and_left(ends) : logic_and_right(ends));
    Theorem im = topology_subset_member(ca_value(f, endpoint), subset, parts[i],
                                        logic_and_right(logic_assume(s)), end);
    Theorem em = ca_pull_member(f, doms[i], endpoint, logic_weaken(s, inj),
                                subarc_unit_endpoint(endpoint, s),
                                logic_weaken(s, domainSubs[i]), im);
    Theorem bounds = logic_and_right(fol_rewrite(
        em, topology_interval_member(endpoint, i ? t : boolean.False,
                                     i ? boolean.True : t)));
    Theorem tbounds = logic_and_right(
        fol_rewrite(logic_weaken(s, tm), subarc_unit_member(t)));
    Theorem equal = subarc_antisymmetric(
        t, endpoint, subarc_real(t, logic_weaken(s, tm)),
        subarc_real_constant(endpoint, s),
        i ? logic_and_left(bounds) : logic_and_right(tbounds),
        i ? logic_and_left(tbounds) : logic_and_right(bounds));
    Theorem pe = topology_equal_chain(
        logic_weaken(s, pt),
        topology_guarded_argument(require_graph_apply(topology_state), equal, f,
                                  true));
    Theorem member = ca_member_rewrite(end, logic_eq_symmetry(pe), subset);
    answers[i] = logic_contradiction(
        member, logic_extract(s, unary(boolean.Not, test)), boolean.False);
  }
  impossible = logic_or_cases(sides, answers[0], answers[1]);
  Theorem no = topology_negate_after_contradiction(impossible);
  Theorem at = fol_rewrite(
      no, proof_equation_symm(proof_instantiate(boolean.involution, test, Y)));
  Theorem reverse = set_subset_intro(image, subset, logic_curry(at));
  Theorem result = fol_rewrite(bool_implications_conjoin(sub, reverse),
                               set_extensionality(subset, image));
  fol_operators_end(folds, 4);
  subarc_end(&scopes);
  return result;
}
/* Identify the overlap of a middle restriction with a terminal/initial one.
 * The closed-curve collision theorem isolates the seam from ordinary equality.
 */
static Theorem ca_middle_overlap(Symbol f, Symbol a, Symbol b, bool head,
                                 Theorem closed, Theorem am, Theorem bm,
                                 Symbol z, Theorem middle, Theorem outside) {
  Symbol g = get_thm(middle)->x,
         unit = require_real_unit_interval(topology_state),
         md = ca_interval(a, b),
         od = head ? ca_interval(boolean.False, a)
                   : ca_interval(b, boolean.True);
  Theorem ex[2] = {fol_rewrite(middle, curve_image_member(z, f, md)),
                   fol_rewrite(outside, curve_image_member(z, f, od))};
  Symbol u = fol_witness(get_thm(ex[0])->y, true),
         v = fol_witness(get_thm(ex[1])->y, true);
  Theorem data[2] = {fol_exists_eliminate(ex[0]), fol_exists_eliminate(ex[1])},
          um = logic_and_left(data[0]), vm = logic_and_left(data[1]),
          zu = logic_and_right(data[0]);
  Theorem ap = subarc_half_parts(a, am), bp = subarc_half_parts(b, bm),
          ar = logic_and_left(ap), br = logic_and_left(bp),
          au = subarc_unit_intro(
              a, ar, logic_and_left(logic_and_right(ap)),
              topology_strict_to_weak(a, boolean.True,
                                      logic_and_right(logic_and_right(ap)))),
          bu = subarc_unit_intro(
              b, br, logic_and_left(logic_and_right(bp)),
              topology_strict_to_weak(b, boolean.True,
                                      logic_and_right(logic_and_right(bp))));
  Theorem ms = subarc_interval_unit_subset(a, b, au, bu),
          os = head ? subarc_interval_unit_subset(
                          boolean.False, a,
                          subarc_unit_endpoint(boolean.False, g), au)
                    : subarc_interval_unit_subset(
                          b, boolean.True, bu,
                          subarc_unit_endpoint(boolean.True, g));
  Theorem uu = topology_subset_member(u, md, unit, ms, um),
          vu = topology_subset_member(v, od, unit, os, vm);
  Theorem eq =
      topology_equal_chain(logic_eq_symmetry(zu), logic_and_right(data[1]));
  Theorem cases = topology_implication(
      "closed-curve-parameter-equality", f, ca_pair(u, v),
      bool_implications_conjoin(
          closed,
          bool_implications_conjoin(bool_implications_conjoin(uu, vu), eq)));
  ThmBody disj = topology_application(get_thm(cases)->y, boolean.Or),
          cross = topology_application(disj.y, boolean.Or);
  Theorem ub = fol_rewrite(um, topology_interval_member(u, a, b)),
          vb = fol_rewrite(vm,
                           topology_interval_member(v, head ? boolean.False : b,
                                                    head ? a : boolean.True));
  Symbol target = set_in(z, set_upair(ca_value(f, a), ca_value(f, b))),
         same = term(boolean.And, g, disj.x);
  Theorem uv = logic_and_right(logic_assume(same));
  Theorem bound = head ? logic_and_right(logic_and_right(vb))
                       : logic_and_left(logic_and_right(vb));
  bound = fol_eq_rewrite_bounded(
      logic_weaken(same, bound),
      topology_guarded_argument(require_real_le(topology_state),
                                logic_eq_symmetry(uv), head ? a : b, !head),
      NULL);
  Theorem endpoint = subarc_antisymmetric(
      u, head ? a : b, logic_weaken(same, logic_and_left(ub)),
      logic_weaken(same, head ? ar : br),
      head ? bound : logic_weaken(same, logic_and_right(logic_and_right(ub))),
      head ? logic_weaken(same, logic_and_left(logic_and_right(ub))) : bound);
  Theorem value = topology_equal_chain(
      logic_weaken(same, zu),
      topology_guarded_argument(require_graph_apply(topology_state), endpoint,
                                f, true));
  Theorem first = subarc_pair_member(z, ca_value(f, a), ca_value(f, b), value,
                                     !head),
          crossed[2];
  Symbol cg = term(boolean.And, g, disj.y), crosses[] = {cross.x, cross.y};
  for (unsigned i = 0; i < 2; ++i) {
    Symbol k = term(boolean.And, cg, crosses[i]);
    Theorem uend = logic_and_left(logic_and_right(logic_assume(k)));
    if (!i) {
      Theorem ua = fol_eq_rewrite_bounded(
          logic_weaken(k, logic_and_left(logic_and_right(ap))),
          topology_guarded_argument(require_real_le(topology_state),
                                    logic_eq_symmetry(uend), a, false),
          NULL);
      endpoint = subarc_antisymmetric(
          u, a, logic_weaken(k, logic_and_left(ub)), logic_weaken(k, ar), ua,
          logic_weaken(k, logic_and_left(logic_and_right(ub))));
      value = topology_equal_chain(
          logic_weaken(k, zu),
          topology_guarded_argument(require_graph_apply(topology_state),
                                    endpoint, f, true));
      crossed[i] =
          subarc_pair_member(z, ca_value(f, a), ca_value(f, b), value, false);
    } else {
      Theorem oneb = fol_eq_rewrite_bounded(
          logic_weaken(k, logic_and_right(logic_and_right(ub))),
          topology_guarded_argument(require_real_le(topology_state), uend, b,
                                    false),
          NULL);
      Theorem notOneb = fol_rewrite(
          logic_weaken(k, logic_and_right(logic_and_right(bp))),
          topology_opened(require_real_less(topology_state), b, boolean.True));
      crossed[i] = logic_contradiction(oneb, notOneb, target);
    }
  }
  return logic_or_cases(cases, first,
                        logic_or_cases(logic_and_right(logic_assume(cg)),
                                       crossed[0], crossed[1]));
}
static Theorem closed_curve_two_arcs(void) {
  const char *deps[] = {"closed-wrapped-subarc",
                        "closed-interval-arc",
                        "subarc-endpoints",
                        "subarc-image",
                        "closed-curve-parameter-equality",
                        "interval-split",
                        "interval-contained",
                        "curve-endpoints"};
  ca_prepare(deps, sizeof deps / sizeof *deps);
  SubarcScopes scopes;
  subarc_begin(&scopes);
  FolOperator ops[] = {{require_wrapped_subarc(topology_state), 0, 2},
                       {require_wrapped_parameter_span(topology_state), 0, 2},
                       {require_arc_decomposition(topology_state), 0, 2},
                       {require_intersection(topology_state), 0, 2}};
  FolFold folds[4];
  fol_operators_begin(folds, 4, ops);
  ThmBody law = ca_law("closed-curve-two-arcs");
  Symbol g = law.x, a = unary(boolean.P0, Y), b = unary(boolean.P1, Y), f = X,
         r = term(require_subarc(topology_state), f, Y),
         s = term(require_wrapped_subarc(topology_state), f, Y),
         imageOp = require_curve_image(topology_state), ri = unary(imageOp, r),
         si = unary(imageOp, s), whole = unary(imageOp, f),
         md = ca_interval(a, b), tail = ca_interval(b, boolean.True),
         head = ca_interval(boolean.False, a),
         test = eq_value(a, boolean.False);
  Theorem given = logic_assume(g), closed = logic_and_left(given),
          members = logic_and_left(logic_and_right(given)),
          order = logic_and_right(logic_and_right(given)),
          am = logic_and_left(members), bm = logic_and_right(members);
  Theorem ap = subarc_half_parts(a, am), bp = subarc_half_parts(b, bm),
          ar = logic_and_left(ap), br = logic_and_left(bp),
          low = logic_and_left(logic_and_right(ap)),
          high = logic_and_right(logic_and_right(bp)),
          au = subarc_unit_intro(
              a, ar, low,
              topology_strict_to_weak(a, boolean.True,
                                      logic_and_right(logic_and_right(ap)))),
          bu =
              subarc_unit_intro(b, br, logic_and_left(logic_and_right(bp)),
                                topology_strict_to_weak(b, boolean.True, high));
  Theorem rarc = topology_implication(
      "closed-interval-arc", f, Y,
      bool_implications_conjoin(
          closed,
          bool_implications_conjoin(
              bool_implications_conjoin(au, bu),
              bool_implications_conjoin(
                  order, logic_or_intro(high,
                                        term(require_real_less(topology_state),
                                             boolean.False, a),
                                        true)))));
  Theorem wraps = topology_implication("closed-wrapped-subarc", f, Y, given),
          sarc = logic_and_left(wraps),
          send = logic_and_left(logic_and_right(wraps)),
          simage = logic_and_right(logic_and_right(wraps));
  Theorem rend = topology_implication("subarc-endpoints", f, Y,
                                      bool_implications_conjoin(ar, br));
  /* Preserve Y's actual record: no pair eta is assumed. */
  Theorem rimage = logic_from_truth(g, topology_truth("subarc-image", f, Y));
  Theorem span = topology_opened(require_parameter_span(topology_state), a, b);
  Theorem spanEq = topology_equal_chain(
      topology_exact_under(g, span),
      bool_implication_transitive(
          order, topology_paste_selection(
                     term(require_real_less(topology_state), a, b), md,
                     ca_interval(b, a), true)));
  rimage = topology_equal_chain(
      rimage, topology_guarded_argument(require_curve_image_on(topology_state),
                                        spanEq, f, true));
  Theorem endpoints = bool_implications_conjoin(
      topology_equal_chain(logic_and_left(send),
                           logic_eq_symmetry(logic_and_right(rend))),
      topology_equal_chain(logic_and_right(send),
                           logic_eq_symmetry(logic_and_left(rend))));
  Theorem branches[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol h = term(boolean.And, g, i ? unary(boolean.Not, test) : test),
           d = i ? set_union2(tail, head) : tail;
    Theorem choice = logic_and_right(logic_assume(h));
    Theorem deq = topology_equal_chain(
        topology_exact_under(
            h, topology_opened(require_wrapped_parameter_span(topology_state),
                               a, b)),
        bool_implication_transitive(
            choice,
            topology_paste_selection(test, tail, set_union2(tail, head), !i)));
    Theorem se = topology_equal_chain(
                logic_weaken(h, simage),
                topology_guarded_argument(
                    require_curve_image_on(topology_state), deq, f, true)),
            re = logic_weaken(h, rimage);
    Theorem split = topology_implication(
        "interval-split", ca_pair(a, b), boolean.True,
        bool_implications_conjoin(
            topology_strict_to_weak(a, b, logic_weaken(h, order)),
            topology_strict_to_weak(b, boolean.True, logic_weaken(h, high))));
    Theorem domainEq;
    if (!i) {
      domainEq =
          topology_equal_chain(logic_eq_symmetry(topology_guarded_argument(
                                   require_real_interval(topology_state),
                                   choice, boolean.True, false)),
                               split);
    } else {
      domainEq = topology_implication(
          "interval-split", ca_pair(boolean.False, a), boolean.True,
          bool_implications_conjoin(
              logic_weaken(h, low),
              topology_strict_to_weak(
                  a, boolean.True,
                  logic_weaken(h, logic_and_right(logic_and_right(ap))))));
      domainEq = topology_equal_chain(
          domainEq, topology_guarded_argument(sets.Union2, split, head, true));
      Theorem rearrange = topology_chain(
          set_lattice_commutative(true, head, set_union2(md, tail)),
          set_lattice_associative(true, md, tail, head));
      domainEq =
          topology_equal_chain(domainEq, topology_exact_under(h, rearrange));
    }
    domainEq = topology_equal_chain(topology_exact_under(h, ca_unit_alias()),
                                    domainEq);
    Theorem imageEq = topology_equal_chain(
        topology_exact_under(h, ca_image_unit(f)),
        topology_guarded_argument(require_curve_image_on(topology_state),
                                  domainEq, f, true));
    imageEq = topology_equal_chain(
        imageEq, topology_exact_under(h, subarc_curve_image_union(f, md, d)));
    Theorem joins =
        fol_object_congruence(logic_eq_congruence(boolean.Pair, re, se),
                              set_union2(unary(boolean.P0, context.Bvar0),
                                         unary(boolean.P1, context.Bvar0)));
    Theorem cover = topology_equal_chain(joins, logic_eq_symmetry(imageEq));
    Symbol both = set_intersect2(ri, si),
           ends = set_upair(ca_value(f, a), ca_value(f, b)),
           z = set_subset_witness(both, ends),
           k = term(boolean.And, h, set_in(z, both));
    Theorem mem = fol_rewrite(logic_and_right(logic_assume(k)),
                              set_intersection_membership(z, ri, si)),
            left = ca_set_rewrite(logic_and_left(mem), z, logic_weaken(k, re)),
            right =
                ca_set_rewrite(logic_and_right(mem), z, logic_weaken(k, se)),
            at;
    if (!i)
      at = ca_middle_overlap(f, a, b, false, logic_weaken(k, closed),
                             logic_weaken(k, am), logic_weaken(k, bm), z, left,
                             right);
    else {
      right = fol_rewrite(
          right, proof_congruence(sets.In, proof_refl(z),
                                  subarc_curve_image_union(f, tail, head)));
      Theorem cases =
                  fol_rewrite(right, set_union2_membership(z, ca_image(f, tail),
                                                           ca_image(f, head))),
              answers[2];
      for (unsigned j = 0; j < 2; ++j) {
        Symbol local =
            term(boolean.And, k, set_in(z, ca_image(f, j ? head : tail)));
        answers[j] = ca_middle_overlap(
            f, a, b, j != 0, logic_weaken(local, closed),
            logic_weaken(local, am), logic_weaken(local, bm), z,
            logic_weaken(local, left), logic_and_right(logic_assume(local)));
      }
      at = logic_or_cases(cases, answers[0], answers[1]);
    }
    Theorem forward = set_subset_intro(both, ends, logic_curry(at));
    Theorem riEnds =
                logic_from_truth(h, topology_truth("curve-endpoints", r, r)),
            siEnds =
                logic_from_truth(h, topology_truth("curve-endpoints", s, s)),
            hits[2];
    for (unsigned j = 0; j < 2; ++j) {
      Theorem rmem = ca_member_rewrite(
          j ? logic_and_right(riEnds) : logic_and_left(riEnds),
          logic_weaken(h, j ? logic_and_right(rend) : logic_and_left(rend)),
          ri);
      Theorem smem = ca_member_rewrite(
          j ? logic_and_left(siEnds) : logic_and_right(siEnds),
          logic_weaken(h, j ? logic_and_left(send) : logic_and_right(send)),
          si);
      hits[j] = fol_rewrite_reverse(
          bool_implications_conjoin(rmem, smem),
          set_intersection_membership(ca_value(f, j ? b : a), ri, si));
    }
    Theorem backward = bool_implication_transitive(
        bool_implications_conjoin(hits[0], hits[1]),
        set_upair_subset(ca_value(f, a), ca_value(f, b), both));
    Theorem intersection =
        fol_rewrite(bool_implications_conjoin(forward, backward),
                    set_extensionality(both, ends));
    Theorem pairEq =
        logic_eq_congruence(boolean.Pair, logic_weaken(h, logic_and_left(rend)),
                            logic_weaken(h, logic_and_right(rend)));
    pairEq = fol_object_congruence(pairEq,
                                   set_upair(unary(boolean.P0, context.Bvar0),
                                             unary(boolean.P1, context.Bvar0)));
    intersection =
        topology_equal_chain(intersection, logic_eq_symmetry(pairEq));
    Theorem assembled = bool_implications_conjoin(
        bool_implications_conjoin(logic_weaken(h, rarc), logic_weaken(h, sarc)),
        bool_implications_conjoin(
            logic_weaken(h, endpoints),
            bool_implications_conjoin(cover, intersection)));
    branches[i] = fol_rewrite_reverse(
        assembled, topology_opened(require_arc_decomposition(topology_state),
                                   whole, ca_pair(r, s)));
  }
  Theorem result =
      logic_or_cases(logic_from_truth(g, proof_symm(bool_or_complement(test))),
                     branches[0], branches[1]);
  fol_operators_end(folds, 4);
  subarc_end(&scopes);
  return result;
}
static Symbol ca_ends(Symbol f) {
  return set_upair(ca_value(f, boolean.False), ca_value(f, boolean.True));
}
static Theorem ca_pair_congruence(Theorem a, Theorem b) {
  return fol_object_congruence(logic_eq_congruence(boolean.Pair, a, b),
                               set_upair(unary(boolean.P0, context.Bvar0),
                                         unary(boolean.P1, context.Bvar0)));
}
static Theorem ca_end_subset(Symbol f, Symbol g) {
  Theorem law = set_upair_subset(
      ca_value(f, boolean.False), ca_value(f, boolean.True),
      unary(require_curve_image(topology_state), f));
  /* Endpoint aliases may have been prepared by an earlier theorem. Align
   * them by a checked conversion before the exact implication composition. */
  Theorem endpoints = topology_matched(
      logic_from_truth(g, topology_truth("curve-endpoints", f, f)),
      get_thm(law)->x);
  return bool_implication_transitive(endpoints, law);
}
static Theorem arc_in_decomposition(void) {
  const char *deps[] = {"arc-connected-endpoints", "connected-closed-cover",
                        "arc-interior-connected",  "arc-compact",
                        "compact-closed",          "continuous-curve-image",
                        "curve-endpoints"};
  ca_prepare(deps, sizeof deps / sizeof *deps);
  SubarcScopes scopes;
  subarc_begin(&scopes);
  FolOperator ops[] = {{require_arc_decomposition(topology_state), 0, 2},
                       {require_plane_connected(topology_state), 0, 1},
                       {require_plane_closed(topology_state), 0, 1},
                       {require_intersection(topology_state), 0, 2},
                       {sets.Disjoint, 0, 2}};
  FolFold folds[5];
  fol_operators_begin(folds, 5, ops);
  ThmBody law = ca_law("arc-in-decomposition");
  Symbol g = law.x, c = boolean.P0, a = boolean.P1, r = unary(boolean.P0, Y),
         s = unary(boolean.P1, Y), image = require_curve_image(topology_state),
         ai = unary(image, a), ri = unary(image, r), si = unary(image, s),
         ae = ca_ends(a), re = ca_ends(r), inner = set_difference(ai, ae);
  Theorem given = logic_assume(g),
          decomp = fol_rewrite(
              logic_and_left(given),
              topology_opened(require_arc_decomposition(topology_state), c, Y)),
          rest = logic_and_right(given), arc = logic_and_left(rest),
          sub = logic_and_left(logic_and_right(rest)),
          ee = logic_and_right(logic_and_right(rest));
  arc = topology_matched(arc, unary(require_plane_arc(topology_state), a));
  sub = topology_matched(sub, set_subset(ai, c));
  ee = topology_matched(ee, eq_value(ae, re));
  Theorem arcs = logic_and_left(decomp), others = logic_and_right(decomp),
          ends = logic_and_left(others),
          cover = logic_and_left(logic_and_right(others)),
          intersection = logic_and_right(logic_and_right(others));
  Theorem conn = topology_implication("arc-interior-connected", a, a, arc),
          closed[2];
  Symbol curves[] = {r, s}, ims[] = {ri, si};
  for (unsigned i = 0; i < 2; ++i)
    closed[i] = topology_implication(
        "compact-closed", ims[i], ims[i],
        topology_implication("arc-compact", curves[i], curves[i],
                             i ? logic_and_right(arcs) : logic_and_left(arcs)));
  Theorem innerSub = topology_subset_chain(
      inner, ai, c, logic_from_truth(g, set_difference_subset(ai, ae)), sub);
  innerSub = fol_eq_rewrite_bounded(
      innerSub,
      topology_guarded_argument(sets.Subset, logic_eq_symmetry(cover), inner,
                                true),
      NULL);
  Theorem apart =
      fol_rewrite(logic_from_truth(g, set_disjoint_difference(ae, ai)),
                  set_disjoint_symmetric(ae, inner));
  Theorem overlapEq = topology_equal_chain(intersection, logic_eq_symmetry(ee));
  apart = fol_eq_rewrite_bounded(
      apart,
      topology_guarded_argument(sets.Disjoint, logic_eq_symmetry(overlapEq),
                                inner, true),
      NULL);
  Theorem choices = topology_implication(
      "connected-closed-cover", inner, ca_pair(ri, si),
      bool_implications_conjoin(
          conn, bool_implications_conjoin(
                    bool_implications_conjoin(closed[0], closed[1]),
                    bool_implications_conjoin(innerSub, apart))));
  Theorem aconn = topology_implication(
      "continuous-curve-image", a, a,
      logic_and_left(fol_rewrite(
          arc, topology_opened(require_plane_arc(topology_state), a, a))));
  Theorem aeSub = ca_end_subset(a, g), answers[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol h = term(boolean.And, g, set_subset(inner, ims[i])),
           z = set_subset_witness(ai, ims[i]),
           k = term(boolean.And, h, set_in(z, ai)), test = set_in(z, ae);
    Theorem branches[2];
    Symbol yes = term(boolean.And, k, test),
           no = term(boolean.And, k, unary(boolean.Not, test));
    Theorem both =
        ca_set_rewrite(logic_and_right(logic_assume(yes)), z,
                       logic_eq_symmetry(logic_weaken(yes, overlapEq)));
    both = fol_rewrite(both, set_intersection_membership(z, ri, si));
    branches[0] = i ? logic_and_right(both) : logic_and_left(both);
    Theorem im = fol_rewrite_reverse(
        bool_implications_conjoin(logic_extract(no, set_in(z, ai)),
                                  logic_and_right(logic_assume(no))),
        set_difference_membership(z, ai, ae));
    branches[1] = topology_subset_member(
        z, inner, ims[i], logic_weaken(no, logic_and_right(logic_assume(h))),
        im);
    Theorem contained = set_subset_intro(
        ai, ims[i],
        logic_curry(logic_or_cases(
            logic_from_truth(k, proof_symm(bool_or_complement(test))),
            branches[0], branches[1])));
    Theorem endpointMembers[2];
    for (unsigned j = 0; j < 2; ++j) {
      Symbol p = ca_value(curves[i], j ? boolean.True : boolean.False);
      Theorem hit;
      if (!i)
        hit = subarc_pair_member(
            p, ca_value(r, boolean.False), ca_value(r, boolean.True),
            topology_exact_under(h, proof_refl(p)), j != 0);
      else
        hit = subarc_pair_member(
            p, ca_value(r, boolean.False), ca_value(r, boolean.True),
            logic_weaken(h, j ? logic_and_right(ends) : logic_and_left(ends)),
            j == 0);
      hit = ca_set_rewrite(hit, p, logic_eq_symmetry(logic_weaken(h, ee)));
      endpointMembers[j] =
          topology_subset_member(p, ae, ai, logic_weaken(h, aeSub), hit);
    }
    answers[i] = topology_implication(
        "arc-connected-endpoints", curves[i], ai,
        bool_implications_conjoin(
            logic_weaken(h, i ? logic_and_right(arcs) : logic_and_left(arcs)),
            bool_implications_conjoin(
                logic_weaken(h, aconn),
                bool_implications_conjoin(
                    contained, bool_implications_conjoin(
                                   endpointMembers[0], endpointMembers[1])))));
    answers[i] = logic_or_intro(answers[i], eq_value(ai, ims[1 - i]), i != 0);
  }
  Theorem result = logic_or_cases(choices, answers[0], answers[1]);
  fol_operators_end(folds, 5);
  subarc_end(&scopes);
  return result;
}
typedef struct {
  Symbol parameter;
  Theorem member, value;
} ClosedParameter;
/* Select a half-open preimage, replacing parameter 1 by the seam parameter 0.
 */
static ClosedParameter ca_closed_parameter(Symbol f, Symbol p, Theorem closed,
                                           Theorem member) {
  Symbol g = get_thm(member)->x,
         unit = require_real_unit_interval(topology_state),
         half = require_real_half_unit_interval(topology_state);
  member = fol_rewrite(
      member, proof_congruence(sets.In, proof_refl(p), ca_image_unit(f)));
  Theorem ex = fol_rewrite(member, curve_image_member(p, f, unit)),
          data = fol_exists_eliminate(ex);
  Symbol u = fol_witness(get_thm(ex)->y, true),
         test = eq_value(u, boolean.True), t = ite(test, boolean.False, u);
  Theorem closing = logic_and_left(logic_and_right(fol_rewrite(
              closed, topology_opened(
                          require_simple_closed_curve(topology_state), f, f)))),
          branches[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol h = term(boolean.And, g, i ? unary(boolean.Not, test) : test);
    Theorem choice = logic_and_right(logic_assume(h)),
            sel = bool_implication_transitive(
                choice, topology_paste_selection(test, boolean.False, u, !i)),
            tm, pv = logic_weaken(h, logic_and_right(data));
    if (i)
      tm = subarc_unit_without_one(u, logic_weaken(h, logic_and_left(data)),
                                   choice);
    else {
      tm = subarc_half_intro(
          boolean.False, subarc_real_constant(boolean.False, h),
          logic_from_truth(h, le_reflexive(boolean.False)),
          logic_from_truth(h, real_one_positive(topology_state)));
      pv = topology_equal_chain(
          pv, topology_guarded_argument(require_graph_apply(topology_state),
                                        choice, f, true));
      pv =
          topology_equal_chain(pv, logic_eq_symmetry(logic_weaken(h, closing)));
    }
    tm = ca_member_rewrite(tm, logic_eq_symmetry(sel), half);
    pv = topology_equal_chain(
        pv, topology_guarded_argument(require_graph_apply(topology_state),
                                      logic_eq_symmetry(sel), f, true));
    branches[i] = bool_implications_conjoin(tm, pv);
  }
  Theorem result =
      logic_or_cases(logic_from_truth(g, proof_symm(bool_or_complement(test))),
                     branches[0], branches[1]);
  return (ClosedParameter){t, logic_and_left(result), logic_and_right(result)};
}
static Theorem ca_lattice_congruence(bool join, Theorem first, Theorem second) {
  Symbol a = unary(boolean.P0, context.Bvar0),
         b = unary(boolean.P1, context.Bvar0);
  return fol_object_congruence(logic_eq_congruence(boolean.Pair, first, second),
                               join ? set_union2(a, b) : set_intersect2(a, b));
}
static Theorem complementary_boundary_subarc(void) {
  const char *deps[] = {"closed-curve-two-arcs", "arc-in-decomposition",
                        "curve-endpoints",       "arc-reversed",
                        "reversed-image",        "reversed-endpoints"};
  ca_prepare(deps, sizeof deps / sizeof *deps);
  require_real_theorem(topology_state, real_challenge("real-le-linear"));
  require_real_theorem(topology_state, real_challenge("real-le-antisymmetric"));
  real_one_positive(topology_state);
  SubarcScopes scopes;
  subarc_begin(&scopes);
  FolOperator ops[] = {{require_arc_decomposition(topology_state), 0, 2},
                       {require_wrapped_subarc(topology_state), 0, 2},
                       {require_intersection(topology_state), 0, 2}};
  FolFold folds[3];
  fol_operators_begin(folds, 3, ops);
  ThmBody law = ca_law("complementary-boundary-subarc");
  Symbol g = law.x, f = X, a = Y, image = require_curve_image(topology_state),
         ai = unary(image, a), whole = unary(image, f);
  Theorem given = logic_assume(g), closed = logic_and_left(given),
          arc = logic_and_left(logic_and_right(given)),
          sub = logic_and_right(logic_and_right(given));
  sub = topology_matched(sub, set_subset(ai, whole));
  arc = topology_matched(arc, unary(require_plane_arc(topology_state), a));
  Theorem aends = logic_from_truth(g, topology_truth("curve-endpoints", a, a));
  ClosedParameter param[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol p = ca_value(a, i ? boolean.True : boolean.False);
    Theorem member = topology_subset_member(
        p, ai, whole, sub, i ? logic_and_right(aends) : logic_and_left(aends));
    param[i] = ca_closed_parameter(f, p, closed, member);
  }
  Symbol t = param[0].parameter, u = param[1].parameter;
  Theorem tp = subarc_half_parts(t, param[0].member),
          up = subarc_half_parts(u, param[1].member);
  /* Distinct arc endpoints force distinct half-open parameters. */
  Symbol bad = term(boolean.And, g, eq_value(t, u));
  Theorem equal = topology_equal_chain(
      logic_weaken(bad, param[0].value),
      topology_guarded_argument(require_graph_apply(topology_state),
                                logic_and_right(logic_assume(bad)), f, true));
  equal = topology_equal_chain(
      equal, logic_eq_symmetry(logic_weaken(bad, param[1].value)));
  Theorem ainj = logic_and_right(fol_rewrite(
      arc, topology_opened(require_plane_arc(topology_state), a, a)));
  Theorem zeroOne =
      subarc_inject(a, require_real_unit_interval(topology_state),
                    boolean.False, boolean.True, logic_weaken(bad, ainj),
                    subarc_unit_endpoint(boolean.False, bad),
                    subarc_unit_endpoint(boolean.True, bad), equal);
  Theorem different = topology_strict_unequal(
      boolean.False, boolean.True,
      logic_from_truth(bad, real_one_positive(topology_state)));
  Theorem ne = topology_negate_after_contradiction(
      logic_contradiction(zeroOne, different, boolean.False));
  Symbol le = require_real_le(topology_state),
         conditions[] = {term(le, t, u), term(le, u, t)};
  Theorem ordered[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol h = term(boolean.And, g, conditions[i]), lo = i ? u : t,
           hi = i ? t : u, env = ca_pair(lo, hi),
           r = term(require_subarc(topology_state), f, env),
           s = term(require_wrapped_subarc(topology_state), f, env),
           curves[] = {r, s}, ims[] = {unary(image, r), unary(image, s)};
    Theorem neq = logic_weaken(h, ne);
    if (i)
      neq = fol_rewrite(neq, proof_diagonal_congruence(
                                 boolean.Not, eq_symmetric_values(t, u)));
    Theorem order = subarc_strict_from_unequal(
        lo, hi, logic_weaken(h, logic_and_left(i ? up : tp)),
        logic_weaken(h, logic_and_left(i ? tp : up)),
        logic_and_right(logic_assume(h)), neq);
    Theorem decomposition = topology_implication(
        "closed-curve-two-arcs", f, env,
        bool_implications_conjoin(
            logic_weaken(h, closed),
            bool_implications_conjoin(
                bool_implications_conjoin(logic_weaken(h, param[i].member),
                                          logic_weaken(h, param[1 - i].member)),
                order)));
    Theorem parts = fol_rewrite(
                decomposition,
                topology_opened(require_arc_decomposition(topology_state),
                                whole, ca_pair(r, s))),
            arcs = logic_and_left(parts), other = logic_and_right(parts),
            sends = logic_and_left(other),
            cover = logic_and_left(logic_and_right(other)),
            intersection = logic_and_right(logic_and_right(other));
    Theorem rend =
        topology_implication("subarc-endpoints", f, env,
                             bool_implications_conjoin(
                                 logic_weaken(h, logic_and_left(i ? up : tp)),
                                 logic_weaken(h, logic_and_left(i ? tp : up))));
    Theorem endpoint[2][2];
    endpoint[0][0] = topology_equal_chain(
        logic_and_left(rend),
        logic_eq_symmetry(logic_weaken(h, param[i].value)));
    endpoint[0][1] = topology_equal_chain(
        logic_and_right(rend),
        logic_eq_symmetry(logic_weaken(h, param[1 - i].value)));
    endpoint[1][0] =
        topology_equal_chain(logic_and_left(sends), endpoint[0][1]);
    endpoint[1][1] =
        topology_equal_chain(logic_and_right(sends), endpoint[0][0]);
    Theorem endsEq = ca_pair_congruence(logic_eq_symmetry(endpoint[0][0]),
                                        logic_eq_symmetry(endpoint[0][1]));
    if (i)
      endsEq = topology_equal_chain(
          topology_exact_under(
              h, set_upair_commutative(ca_value(a, boolean.False),
                                       ca_value(a, boolean.True))),
          endsEq);
    Theorem either = topology_implication(
        "arc-in-decomposition", ca_pair(whole, a), ca_pair(r, s),
        bool_implications_conjoin(
            decomposition,
            bool_implications_conjoin(
                logic_weaken(h, arc),
                bool_implications_conjoin(logic_weaken(h, sub), endsEq))));
    Theorem chosen[2];
    for (unsigned j = 0; j < 2; ++j) {
      Symbol k = term(boolean.And, h, eq_value(ai, ims[j])),
             base = curves[1 - j];
      bool reverse = i != j;
      Symbol b =
          reverse ? unary(require_reversed_curve(topology_state), base) : base;
      Theorem barc = logic_weaken(k, j ? logic_and_left(arcs)
                                       : logic_and_right(arcs)),
              bi = topology_exact_under(k, proof_refl(ims[1 - j])), be[2];
      if (reverse) {
        barc = topology_implication("arc-reversed", base, base, barc);
        bi = logic_from_truth(k, topology_truth("reversed-image", base, base));
        Theorem reversedEnds = logic_from_truth(
            k, topology_truth("reversed-endpoints", base, base));
        be[0] = topology_equal_chain(logic_and_left(reversedEnds),
                                     logic_weaken(k, endpoint[1 - j][1]));
        be[1] = topology_equal_chain(logic_and_right(reversedEnds),
                                     logic_weaken(k, endpoint[1 - j][0]));
      } else {
        be[0] = logic_weaken(k, endpoint[1 - j][0]);
        be[1] = logic_weaken(k, endpoint[1 - j][1]);
      }
      Theorem ae = logic_and_right(logic_assume(k)),
              joined = ca_lattice_congruence(true, ae, bi),
              intersect = ca_lattice_congruence(false, ae, bi);
      if (j) {
        joined = topology_equal_chain(
            joined, topology_exact_under(
                        k, set_lattice_commutative(true, ims[1], ims[0])));
        intersect = topology_equal_chain(
            intersect, topology_exact_under(
                           k, set_lattice_commutative(false, ims[1], ims[0])));
      }
      joined = topology_equal_chain(joined, logic_weaken(k, cover));
      intersect =
          topology_equal_chain(intersect, logic_weaken(k, intersection));
      intersect = topology_equal_chain(
          intersect, logic_eq_symmetry(logic_weaken(k, endsEq)));
      Theorem body = bool_implications_conjoin(
          bool_implications_conjoin(logic_weaken(k, arc), barc),
          bool_implications_conjoin(
              bool_implications_conjoin(be[0], be[1]),
              bool_implications_conjoin(joined, intersect)));
      body = fol_rewrite_reverse(
          body, topology_opened(require_arc_decomposition(topology_state),
                                whole, ca_pair(a, b)));
      chosen[j] = fol_exists_intro(law.y, b, body);
    }
    ordered[i] = logic_or_cases(either, chosen[0], chosen[1]);
  }
  Theorem result = logic_or_cases(
      logic_from_truth(g, real_truth(topology_state, "real-le-linear", t, u)),
      ordered[0], ordered[1]);
  fol_operators_end(folds, 3);
  subarc_end(&scopes);
  return result;
}
#include "boundary-windows.inc"

TopologyDerivation topology_complementary_arcs_derivation(const char *name) {
  if (!strcmp(name, "closed-curve-three-windows"))
    return closed_curve_three_windows;
  if (!strcmp(name, "closed-curve-cut-points"))
    return closed_curve_cut_points;
  if (!strcmp(name, "complementary-boundary-subarc"))
    return complementary_boundary_subarc;
  if (!strcmp(name, "arc-in-decomposition"))
    return arc_in_decomposition;
  if (!strcmp(name, "closed-curve-two-arcs"))
    return closed_curve_two_arcs;
  if (!strcmp(name, "connected-closed-cover"))
    return topology_connected_closed_cover;
  if (!strcmp(name, "arc-connected-endpoints"))
    return arc_connected_endpoints;
  return NULL;
}
