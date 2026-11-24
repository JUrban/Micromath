/* Final three-arm surgery: a last contact, then a split and concatenation.
 * The set bounds below keep the geometric argument outside parametrizations. */
static Theorem arc_endpoints_distinct(void) {
  real_one_positive(topology_state);
  SurgeryScopes scopes;
  as_begin(&scopes);
  FolFold uf;
  fol_unfold_begin(&uf, require_real_unit_interval(topology_state));
  ThmBody law = as_law("arc-endpoints-distinct");
  Symbol h =
      term(boolean.And, law.x,
           eq_value(as_value(X, boolean.False), as_value(X, boolean.True)));
  Theorem inj = logic_and_right(fol_rewrite(
              logic_weaken(h, logic_assume(law.x)),
              topology_opened(require_plane_arc(topology_state), X, X))),
          equal = subarc_inject(X, require_real_unit_interval(topology_state),
                                boolean.False, boolean.True, inj,
                                subarc_unit_endpoint(boolean.False, h),
                                subarc_unit_endpoint(boolean.True, h),
                                logic_and_right(logic_assume(h))),
          different = topology_strict_unequal(
              boolean.False, boolean.True,
              logic_from_truth(h, real_one_positive(topology_state))),
          result =
              topology_negate_after_contradiction(star_false(equal, different));
  fol_fold_end(&uf);
  as_end(&scopes);
  return result;
}
static Theorem ds_bound(Symbol a, Symbol b, Symbol p, Theorem exact) {
  exact =
      topology_matched(exact, eq_value(set_intersect2(a, b), set_singleton(p)));
  Symbol g = get_thm(exact)->x, singleton = set_singleton(p);
  return as_rewrite(logic_from_truth(g, set_subset_reflexive(singleton)),
                    topology_guarded_argument(sets.Subset,
                                              logic_eq_symmetry(exact),
                                              singleton, false));
}
static Theorem ds_swap(Symbol a, Symbol b, Theorem exact) {
  return fol_rewrite(
      exact,
      proof_congruence(
          equality_axioms.Eq, set_lattice_commutative(false, a, b),
          proof_refl(
              topology_application(get_thm(exact)->y, equality_axioms.Eq).y)));
}
static Theorem ds_restrict(Symbol a, Symbol b, Symbol c, Symbol d,
                           Symbol target, Theorem ac, Theorem bd,
                           Theorem bound) {
  Symbol g = get_thm(ac)->x;
  Theorem sub =
      logic_apply(logic_from_truth(
                      g, proof_equation(set_intersection_monotone(a, b, c, d))),
                  as_both(ac, bd));
  return topology_subset_chain(set_intersect2(a, b), set_intersect2(c, d),
                               target, sub, bound);
}
static Theorem ds_exact(Symbol a, Symbol b, Symbol p, Theorem bound, Theorem pa,
                        Theorem pb) {
  Symbol g = get_thm(bound)->x, meet = set_intersect2(a, b);
  bound = topology_matched(bound, set_subset(meet, set_singleton(p)));
  Theorem on = fol_rewrite_reverse(as_both(pa, pb),
                                   set_intersection_membership(p, a, b));
  return logic_apply(
      logic_from_truth(g, proof_equation(set_singleton_upper_equal(meet, p))),
      as_both(bound, on));
}
/* If A meets B only at p, p belongs to C, and B meets C only at q,
 * then A meets B only at q. Useful for both the retained and moved arms. */
static Theorem ds_transfer(Symbol a, Symbol b, Symbol c, Symbol p, Symbol q,
                           Theorem ab, Theorem pc, Theorem bc) {
  Symbol g = get_thm(ab)->x, meet = set_intersect2(a, b),
         single = set_singleton(q), z = set_subset_witness(meet, single),
         h = term(boolean.And, g, set_in(z, meet));
  Theorem both = fol_rewrite(logic_and_right(logic_assume(h)),
                             set_intersection_membership(z, a, b));
  Theorem zp =
      topology_subset_member(z, meet, set_singleton(p), logic_weaken(h, ab),
                             logic_and_right(logic_assume(h)));
  zp = fol_rewrite(zp, set_singleton_membership(z, p));
  Theorem zc = as_member_value(logic_weaken(h, pc), logic_eq_symmetry(zp), c);
  Theorem hit = fol_rewrite_reverse(as_both(logic_and_right(both), zc),
                                    set_intersection_membership(z, b, c));
  hit = topology_subset_member(z, set_intersect2(b, c), single,
                               logic_weaken(h, bc), hit);
  return set_subset_intro(meet, single, logic_curry(hit));
}
static Theorem ds_start_member(StarArm a) {
  Symbol g = get_thm(a.arc)->x;
  return as_member_value(logic_and_left(logic_from_truth(
                             g, topology_truth("curve-endpoints", a.f, a.f))),
                         a.start, as_image(a.f));
}
static StarArm ds_weaken(StarArm a, Symbol g) {
  a.arc = logic_weaken(g, a.arc);
  a.start = logic_weaken(g, a.start);
  a.end = logic_weaken(g, a.end);
  a.sub = logic_weaken(g, a.sub);
  return a;
}
/* Shared C assembly; expanding this as a separate mathematical theorem was
 * measured too: its preparation cost exceeded the saving in these two uses. */
static Theorem ds_finish(Symbol ex, Symbol c, StarArm a[3], Theorem bound[3]) {
  proof_profile_enter("disjoint star: assemble branch");
  Symbol tuple = as_pair(a[0].f, as_pair(a[1].f, a[2].f)),
         star = require_three_arc_star(topology_state);
  Theorem on[3], exact[3], distinct[3];
  for (unsigned i = 0; i < 3; ++i)
    on[i] = ds_start_member(a[i]);
  unsigned left[3] = {0, 0, 1}, right[3] = {1, 2, 2};
  for (unsigned i = 0; i < 3; ++i) {
    exact[i] = ds_exact(as_image(a[left[i]].f), as_image(a[right[i]].f), c,
                        bound[i], on[left[i]], on[right[i]]);
    exact[i] = as_rewrite(
        exact[i],
        topology_guarded_argument(
            equality_axioms.Eq,
            fol_object_congruence(logic_eq_symmetry(a[0].start),
                                  set_singleton(context.Bvar0)),
            set_intersect2(as_image(a[left[i]].f), as_image(a[right[i]].f)),
            true));
    distinct[i] = topology_implication("arc-endpoints-distinct", a[i].f, a[i].f,
                                       a[i].arc);
    if (i)
      distinct[i] = as_rewrite(
          distinct[i],
          fol_predicate_congruence(
              topology_equal_chain(a[i].start, logic_eq_symmetry(a[0].start)),
              unary(boolean.Not,
                    eq_value(context.Bvar0,
                             ctx_lift(as_value(a[i].f, boolean.True))))));
  }
  Theorem starts = as_both(
              topology_equal_chain(a[1].start, logic_eq_symmetry(a[0].start)),
              topology_equal_chain(a[2].start, logic_eq_symmetry(a[0].start))),
          raw = as_both(
              as_both(a[0].arc, as_both(a[1].arc, a[2].arc)),
              as_both(starts,
                      as_both(as_both(distinct[0],
                                      as_both(distinct[1], distinct[2])),
                              as_both(exact[0], as_both(exact[1], exact[2]))))),
          valid = fol_rewrite_reverse(raw, topology_opened(star, tuple, tuple));
  Theorem result = fol_exists_intro(
      ex, tuple,
      as_both(valid, as_both(as_both(a[0].end, as_both(a[1].end, a[2].end)),
                             as_both(a[0].sub, as_both(a[1].sub, a[2].sub)))));
  proof_profile_leave();
  return result;
}
static Theorem protected_arcs_disjoint_star(void) {
  const char *deps[] = {"arc-endpoints-distinct",
                        "arc-split-interior",
                        "first-contact-restriction",
                        "arc-compact",
                        "compact-closed",
                        "arc-reversed",
                        "reversed-endpoints",
                        "reversed-image",
                        "curve-endpoints",
                        "arc-concat",
                        "concat-endpoints",
                        "concat-image"};
  as_prepare(deps, sizeof(deps) / sizeof(*deps));
  SurgeryScopes scopes;
  as_begin(&scopes);
  FolFold named[3];
  FolOperator ops[] = {{require_three_arc_arms(topology_state), 0, 1},
                       {require_three_arc_star(topology_state), 0, 1},
                       {require_concat_curve(topology_state), 0, 2}};
  fol_operators_begin(named, 3, ops);
  ThmBody law = as_law("protected-arcs-disjoint-star");
  Symbol g = law.x, h[3] = {X, unary(boolean.P0, Y), unary(boolean.P1, Y)},
         im[3], q[3], p = as_value(X, boolean.False);
  for (unsigned i = 0; i < 3; ++i) {
    im[i] = as_image(h[i]);
    q[i] = as_value(h[i], boolean.True);
  }
  Symbol total = set_union2(im[0], set_union2(im[1], im[2]));
  Theorem given = logic_assume(g), contacts = logic_and_right(given),
          data = fol_rewrite(
              logic_and_left(given),
              topology_opened(ops[0].operation, as_pair(X, Y), as_pair(X, Y))),
          arcs = logic_and_left(data), rest = logic_and_right(data),
          starts = logic_and_left(rest), avoid = logic_and_right(rest),
          old[2] = {logic_and_left(contacts), logic_and_right(contacts)};
  StarArm orig[3] = {{0}};
  for (unsigned i = 0; i < 3; ++i) {
    orig[i].f = h[i];
    orig[i].arc = i ? (i == 1 ? logic_and_left(logic_and_right(arcs))
                              : logic_and_right(logic_and_right(arcs)))
                    : logic_and_left(arcs);
    orig[i].start =
        i ? (i == 1 ? logic_and_left(starts) : logic_and_right(starts))
          : topology_exact_under(g, proof_refl(p));
    orig[i].end = topology_exact_under(g, proof_refl(q[i]));
    orig[i].sub = as_union_part(im[0], set_union2(im[1], im[2]), i != 0, g);
    if (i)
      orig[i].sub = topology_subset_chain(
          im[i], set_union2(im[1], im[2]), total,
          as_union_part(im[1], im[2], i == 2, g), orig[i].sub);
  }
  proof_profile_enter("disjoint star: last contact");
  Symbol rev = unary(require_reversed_curve(topology_state), h[1]);
  Theorem re = logic_from_truth(
              g, topology_truth("reversed-endpoints", h[1], h[1])),
          outside = logic_and_right(logic_and_right(logic_and_right(avoid))),
          closed = topology_implication(
              "compact-closed", im[2], im[2],
              topology_implication("arc-compact", h[2], h[2], orig[2].arc)),
          pOnRev = as_member_value(
              logic_and_right(logic_from_truth(
                  g, topology_truth("curve-endpoints", rev, rev))),
              topology_equal_chain(logic_and_right(re), orig[1].start),
              as_image(rev)),
          meets = as_meets(as_image(rev), im[2], p, pOnRev,
                           ds_start_member(orig[2]));
  outside = topology_matched(outside, unary(boolean.Not, set_in(q[1], im[2])));
  outside =
      star_not_value(outside, logic_eq_symmetry(logic_and_left(re)), im[2]);
  FirstContact e = as_first(
      rev, im[2], topology_implication("arc-reversed", h[1], h[1], orig[1].arc),
      closed, outside, meets);
  StarArm t = {0};
  t.f = unary(require_reversed_curve(topology_state), e.f);
  Symbol c = as_value(t.f, boolean.False), ti = as_image(t.f),
         sc = set_singleton(c);
  Theorem te = logic_from_truth(g,
                                topology_truth("reversed-endpoints", e.f, e.f)),
          image =
              topology_exact_truth(topology_truth("reversed-image", e.f, e.f)),
          revImage = topology_exact_truth(
              topology_truth("reversed-image", h[1], h[1])),
          tSub =
              fol_rewrite(e.sub, proof_congruence(sets.Subset,
                                                  proof_symm(image), revImage)),
          tc = fol_rewrite(
              e.contact,
              proof_congruence(
                  equality_axioms.Eq,
                  proof_congruence(require_intersection(topology_state),
                                   proof_symm(image), proof_refl(im[2])),
                  proof_refl(set_singleton(as_value(e.f, boolean.True)))));
  tc = as_rewrite(
      tc, topology_guarded_argument(
              equality_axioms.Eq,
              fol_object_congruence(logic_eq_symmetry(logic_and_left(te)),
                                    set_singleton(context.Bvar0)),
              set_intersect2(ti, im[2]), true));
  t.arc = topology_implication("arc-reversed", e.f, e.f, e.arc);
  t.start = topology_exact_under(g, proof_refl(c));
  t.end = topology_equal_chain(
      logic_and_right(te), topology_equal_chain(e.start, logic_and_left(re)));
  t.sub = topology_subset_chain(ti, im[1], total, tSub, orig[1].sub);
  Theorem cOnC = as_member_value(e.hit, logic_eq_symmetry(logic_and_left(te)),
                                 im[2]),
          cOnB = topology_subset_member(c, ti, im[1], tSub, ds_start_member(t)),
          boundTC = ds_bound(ti, im[2], c, tc),
          boundAT =
              ds_restrict(im[0], ti, im[0], im[1], set_singleton(p),
                          logic_from_truth(g, set_subset_reflexive(im[0])),
                          tSub, ds_bound(im[0], im[1], p, old[0]));
  boundAT = ds_transfer(im[0], ti, im[2], p, c, boundAT,
                        ds_start_member(orig[2]), boundTC);
  proof_profile_leave();
  Symbol equal = eq_value(c, p), yes = term(boolean.And, g, equal),
         no = term(boolean.And, g, unary(boolean.Not, equal));
  Theorem branches[2];
  proof_profile_enter("disjoint star: old center");
  StarArm same[3] = {ds_weaken(orig[0], yes), ds_weaken(t, yes),
                     ds_weaken(orig[2], yes)};
  Theorem cp = logic_and_right(logic_assume(yes));
  same[0].start = topology_equal_chain(same[0].start, logic_eq_symmetry(cp));
  same[2].start = topology_equal_chain(same[2].start, logic_eq_symmetry(cp));
  Theorem ac =
      as_rewrite(logic_weaken(yes, old[1]),
                 topology_guarded_argument(
                     equality_axioms.Eq,
                     fol_object_congruence(logic_eq_symmetry(cp),
                                           set_singleton(context.Bvar0)),
                     set_intersect2(im[0], im[2]), true));
  Theorem sameBounds[3] = {logic_weaken(yes, boundAT),
                           ds_bound(im[0], im[2], c, ac),
                           logic_weaken(yes, boundTC)};
  branches[0] = ds_finish(law.y, c, same, sameBounds);
  proof_profile_leave();
  proof_profile_enter("disjoint star: split and append");
  FolFold uf;
  fol_unfold_begin(&uf, require_real_unit_interval(topology_state));
  Theorem pre = as_preimage(h[2], c, logic_weaken(no, cOnC));
  Symbol u = fol_witness(get_thm(pre)->y, true);
  Theorem vals = fol_exists_eliminate(pre), um = logic_and_left(vals),
          value = logic_and_right(vals), neq[2],
          notEnd = star_distinct(
              c, q[2], im[1], logic_weaken(no, cOnB),
              logic_weaken(
                  no, logic_and_right(logic_and_left(logic_and_right(avoid)))));
  for (unsigned i = 0; i < 2; ++i) {
    Symbol ep = i ? boolean.True : boolean.False,
           k = term(boolean.And, no, eq_value(u, ep));
    Theorem eq =
        topology_equal_chain(logic_weaken(k, value),
                             topology_guarded_argument(
                                 require_graph_apply(topology_state),
                                 logic_and_right(logic_assume(k)), h[2], true));
    if (!i)
      eq = topology_equal_chain(eq, logic_weaken(k, orig[2].start));
    neq[i] = topology_negate_after_contradiction(star_false(
        eq, logic_weaken(k, i ? notEnd : logic_and_right(logic_assume(no)))));
  }
  Theorem split = topology_implication(
              "arc-split-interior", h[2], u,
              as_both(logic_weaken(no, orig[2].arc),
                      as_both(um, as_both(neq[0], neq[1])))),
          sa = logic_and_left(split), sr = logic_and_right(split),
          se = logic_and_left(sr);
  sr = logic_and_right(sr);
  Theorem ss = logic_and_left(sr),
          contact = logic_and_right(logic_and_right(sr));
  StarArm pieces[2] = {{0}};
  for (unsigned i = 0; i < 2; ++i) {
    pieces[i].f = term(require_subarc(topology_state), h[2],
                       as_pair(u, i ? boolean.True : boolean.False));
    pieces[i].arc = i ? logic_and_right(sa) : logic_and_left(sa);
    Theorem ends = i ? logic_and_right(se) : logic_and_left(se);
    pieces[i].start =
        topology_equal_chain(logic_and_left(ends), logic_eq_symmetry(value));
    pieces[i].end = logic_and_right(ends);
    pieces[i].sub =
        topology_subset_chain(as_image(pieces[i].f), im[2], total,
                              i ? logic_and_right(ss) : logic_and_left(ss),
                              logic_weaken(no, orig[2].sub));
  }
  pieces[0].end =
      topology_equal_chain(pieces[0].end, logic_weaken(no, orig[2].start));
  Symbol pi = as_image(pieces[0].f), di = as_image(pieces[1].f);
  contact = as_rewrite(contact,
                       topology_guarded_argument(
                           equality_axioms.Eq,
                           fol_object_congruence(logic_eq_symmetry(value),
                                                 set_singleton(context.Bvar0)),
                           set_intersect2(pi, di), true));
  Theorem pd = ds_bound(pi, di, c, contact),
          ct = ds_bound(im[2], ti, c, ds_swap(ti, im[2], logic_weaken(no, tc))),
          pt = ds_restrict(pi, ti, im[2], ti, sc, logic_and_left(ss),
                           logic_from_truth(no, set_subset_reflexive(ti)), ct),
          td = ds_restrict(ti, di, ti, im[2], sc,
                           logic_from_truth(no, set_subset_reflexive(ti)),
                           logic_and_right(ss), logic_weaken(no, boundTC)),
          ap = ds_bound(im[0], im[2], p, logic_weaken(no, old[1])),
          ad = ds_restrict(im[0], di, im[0], im[2], set_singleton(p),
                           logic_from_truth(no, set_subset_reflexive(im[0])),
                           logic_and_right(ss), ap),
          pOnP = as_member_value(
              logic_and_right(logic_from_truth(
                  no,
                  topology_truth("curve-endpoints", pieces[0].f, pieces[0].f))),
              pieces[0].end, pi),
          dp = ds_bound(di, pi, c, ds_swap(pi, di, contact));
  ad = ds_transfer(im[0], di, pi, p, c, ad, pOnP, dp);
  Theorem pa =
      ds_restrict(pi, im[0], im[2], im[0], set_singleton(p), logic_and_left(ss),
                  logic_from_truth(no, set_subset_reflexive(im[0])),
                  ds_bound(im[2], im[0], p,
                           ds_swap(im[0], im[2], logic_weaken(no, old[1]))));
  pa =
      as_rewrite(pa, topology_guarded_argument(
                         sets.Subset,
                         fol_object_congruence(logic_eq_symmetry(pieces[0].end),
                                               set_singleton(context.Bvar0)),
                         set_intersect2(pi, im[0]), true));
  StarArm out[3] = {{0}, ds_weaken(t, no), pieces[1]};
  out[0].f = term(require_concat_curve(topology_state), pieces[0].f, h[0]);
  out[0].arc = topology_implication(
      "arc-concat", pieces[0].f, h[0],
      as_both(as_both(pieces[0].arc, logic_weaken(no, orig[0].arc)),
              as_both(pieces[0].end, pa)));
  Theorem ce = logic_from_truth(
              no, topology_truth("concat-endpoints", pieces[0].f, h[0])),
          ci = topology_implication("concat-image", pieces[0].f, h[0],
                                    pieces[0].end);
  out[0].start = topology_equal_chain(logic_and_left(ce), pieces[0].start);
  out[0].end = logic_and_right(ce);
  out[0].sub = logic_apply(
      logic_from_truth(no, proof_equation(set_union_subset(pi, im[0], total))),
      as_both(pieces[0].sub, logic_weaken(no, orig[0].sub)));
  out[0].sub = as_rewrite(
      out[0].sub, topology_guarded_argument(sets.Subset, logic_eq_symmetry(ci),
                                            total, false));
  Theorem movedBounds[3];
  Symbol other[2] = {ti, di};
  Theorem first[2] = {pt, pd}, second[2] = {logic_weaken(no, boundAT), ad};
  for (unsigned i = 0; i < 2; ++i) {
    movedBounds[i] = logic_apply(
        logic_from_truth(no, proof_equation(set_intersection_union_bound(
                                 pi, im[0], other[i], sc))),
        as_both(first[i], second[i]));
    movedBounds[i] = as_rewrite(
        movedBounds[i],
        topology_guarded_argument(
            sets.Subset,
            topology_guarded_argument(require_intersection(topology_state),
                                      logic_eq_symmetry(ci), other[i], false),
            sc, false));
  }
  movedBounds[2] = td;
  fol_fold_end(&uf);
  branches[1] = ds_finish(law.y, c, out, movedBounds);
  proof_profile_leave();
  Theorem result =
      logic_or_cases(logic_from_truth(g, proof_symm(bool_or_complement(equal))),
                     branches[0], branches[1]);
  fol_operators_end(named, 3);
  as_end(&scopes);
  return result;
}

static Theorem three_arcs_disjoint_star(void) {
  const char *deps[] = {"three-arcs-protected-arm",
                        "protected-arcs-disjoint-star"};
  as_prepare(deps, 2);
  SurgeryScopes scopes;
  as_begin(&scopes);
  FolFold folds[2];
  FolOperator ops[] = {{require_three_arc_arms(topology_state), 0, 1},
                       {require_three_arc_star(topology_state), 0, 1}};
  fol_operators_begin(folds, 2, ops);
  ThmBody law = as_law("three-arcs-disjoint-star");
  Theorem protected = topology_implication("three-arcs-protected-arm", X, Y,
                                           logic_assume(law.x));
  Symbol t = fol_witness(get_thm(protected)->y, true), a = unary(boolean.P0, t),
         bc = unary(boolean.P1, t);
  Theorem props = fol_exists_eliminate(protected), r = logic_and_right(props),
          ends = logic_and_left(r);
  r = logic_and_right(r);
  Theorem subs = logic_and_left(r), contacts = logic_and_right(r);
  Symbol tuple = as_pair(a, bc);
  Theorem valid =
      fol_rewrite_reverse(fol_rewrite(logic_and_left(props),
                                      topology_opened(ops[0].operation, t, t)),
                          topology_opened(ops[0].operation, tuple, tuple));
  Theorem star = topology_implication("protected-arcs-disjoint-star", a, bc,
                                      as_both(valid, contacts));
  Symbol w = fol_witness(get_thm(star)->y, true);
  Theorem data = fol_exists_eliminate(star), s = logic_and_right(data),
          newEnds = logic_and_left(s), newSubs = logic_and_right(s);
  Symbol old[3] = {a, unary(boolean.P0, bc), unary(boolean.P1, bc)},
         fresh[3] = {unary(boolean.P0, w),
                     unary(boolean.P0, unary(boolean.P1, w)),
                     unary(boolean.P1, unary(boolean.P1, w))},
         middle = set_union2(as_image(old[0]),
                             set_union2(as_image(old[1]), as_image(old[2]))),
         total = set_union2(as_image(X),
                            set_union2(as_image(unary(boolean.P0, Y)),
                                       as_image(unary(boolean.P1, Y))));
  Theorem e[3], b[3],
      oldSub[3] = {logic_and_left(subs), logic_and_left(logic_and_right(subs)),
                   logic_and_right(logic_and_right(subs))},
      oldEnd[3] = {logic_and_left(ends), logic_and_left(logic_and_right(ends)),
                   logic_and_right(logic_and_right(ends))};
  for (unsigned i = 0; i < 3; ++i)
    oldSub[i] =
        topology_matched(oldSub[i], set_subset(as_image(old[i]), total));
  Theorem pairSub = logic_apply(
              logic_from_truth(law.x,
                               proof_equation(set_union_subset(
                                   as_image(old[1]), as_image(old[2]), total))),
              as_both(oldSub[1], oldSub[2])),
          allSub = logic_apply(
              logic_from_truth(
                  law.x,
                  proof_equation(set_union_subset(
                      as_image(old[0]),
                      set_union2(as_image(old[1]), as_image(old[2])), total))),
              as_both(oldSub[0], pairSub));
  for (unsigned i = 0; i < 3; ++i) {
    Theorem ei = i ? (i == 1 ? logic_and_left(logic_and_right(newEnds))
                             : logic_and_right(logic_and_right(newEnds)))
                   : logic_and_left(newEnds),
            bi = i ? (i == 1 ? logic_and_left(logic_and_right(newSubs))
                             : logic_and_right(logic_and_right(newSubs)))
                   : logic_and_left(newSubs);
    e[i] = topology_equal_chain(ei, oldEnd[i]);
    b[i] = topology_subset_chain(as_image(fresh[i]), middle, total, bi, allSub);
  }
  Theorem result =
      fol_exists_intro(law.y, w,
                       as_both(logic_and_left(data),
                               as_both(as_both(e[0], as_both(e[1], e[2])),
                                       as_both(b[0], as_both(b[1], b[2])))));
  fol_operators_end(folds, 2);
  as_end(&scopes);
  return result;
}

static Theorem three_arc_star_arms(void) {
  const char *deps[]={"curve-endpoints"};as_prepare(deps,1);
  SurgeryScopes scopes;as_begin(&scopes);
  FolFold folds[2];FolOperator ops[]={{require_three_arc_star(topology_state),0,1},{require_three_arc_arms(topology_state),0,1}};
  fol_operators_begin(folds,2,ops);
  ThmBody law=as_law("three-arc-star-arms");Symbol g=law.x,
    f[3]={boolean.P0,unary(boolean.P0,boolean.P1),unary(boolean.P1,boolean.P1)},im[3],q[3],p=as_value(f[0],boolean.False);
  Theorem raw=fol_rewrite(logic_assume(g),topology_opened(ops[0].operation,X,X)),arcs=logic_and_left(raw),r=logic_and_right(raw),starts=logic_and_left(r);
  r=logic_and_right(r);Theorem neq=logic_and_left(r),contacts=logic_and_right(r),
    distinct[3]={logic_and_left(neq),logic_and_left(logic_and_right(neq)),logic_and_right(logic_and_right(neq))},
    contact[3]={logic_and_left(contacts),logic_and_left(logic_and_right(contacts)),logic_and_right(logic_and_right(contacts))},on[3],absent[3][3];
  for(unsigned i=0;i<3;++i){im[i]=as_image(f[i]);q[i]=as_value(f[i],boolean.True);on[i]=logic_and_right(logic_from_truth(g,topology_truth("curve-endpoints",f[i],f[i])));}
  for(unsigned i=0;i<3;++i)for(unsigned j=0;j<3;++j)if(i!=j){
    Symbol h=term(boolean.And,g,set_in(q[j],im[i]));unsigned a=i<j?i:j,b=i<j?j:i,k=a==0?b-1:2;
    Theorem own=logic_and_right(logic_assume(h)),other=logic_weaken(h,on[j]),
      meet=fol_rewrite_reverse(as_both(i<j?own:other,i<j?other:own),set_intersection_membership(q[j],im[a],im[b])),
      single=star_in_set(meet,q[j],logic_weaken(h,contact[k])),
      equal=logic_eq_symmetry(fol_rewrite(single,set_singleton_membership(q[j],p)));
    absent[i][j]=topology_negate_after_contradiction(star_false(equal,logic_weaken(h,distinct[j])));
  }
  Theorem out=as_both(arcs,as_both(starts,as_both(as_both(absent[0][1],absent[0][2]),as_both(as_both(absent[1][0],absent[1][2]),as_both(absent[2][0],absent[2][1]))))),
    result=fol_rewrite_reverse(out,topology_opened(ops[1].operation,X,X));
  fol_operators_end(folds,2);as_end(&scopes);return result;
}
