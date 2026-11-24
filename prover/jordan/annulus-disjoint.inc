static Theorem an_trace_witness(Symbol p, Symbol curve, Theorem member) {
  Symbol unit = require_real_unit_interval(topology_state);
  Theorem image = topology_chain(
      topology_opened(require_curve_image(topology_state), curve, curve),
      proof_symm(topology_opened(require_curve_image_on(topology_state), curve,
                                 unit)));
  return fol_rewrite(
      fol_rewrite(member, proof_congruence(sets.In, proof_refl(p), image)),
      curve_image_member(p, curve, unit));
}
static Theorem connector_disjoint(void) {
  const char *deps[] = {
      "annulus-connector-radius", "segment-parameter-injective",
      "plane-similarity-injective", "segment-parameter-ordered"};
  an_prepare(deps, 4);
  an_geometry_prepare();
  AnnulusScopes scope;
  an_begin(&scope);
  ThmBody law = an_law("square-annulus-connectors");
  Symbol g = law.x, image = require_curve_image(topology_state),
         at = require_graph_apply(topology_state),
         hu = require_real_half_unit_interval(topology_state),
         lt = require_real_less(topology_state), first = unary(boolean.P0, Y),
         second = unary(boolean.P1, Y);
  Annulus a = an_view(X, first), b = an_view(X, second);
  Symbol ia = unary(image, a.curve), ib = unary(image, b.curve);
  Theorem def = set_disjoint_definition(ia, ib);
  Symbol all = get_thm(def)->f, p = fol_witness(all, false),
         h = term(boolean.And, g, set_in(p, ia)),
         k = term(boolean.And, h, set_in(p, ib));
  Theorem va = logic_extract(
              k,
              term(require_annulus_connector_valid(topology_state), X, first)),
          vb = logic_extract(
              k,
              term(require_annulus_connector_valid(topology_state), X, second));
  Theorem ae = an_trace_witness(p, a.curve, logic_extract(k, set_in(p, ia))),
          be = an_trace_witness(p, b.curve, logic_extract(k, set_in(p, ib)));
  Symbol t = fol_witness(get_thm(ae)->y, true),
         u = fol_witness(get_thm(be)->y, true);
  Theorem aw = fol_exists_eliminate(ae), bw = fol_exists_eliminate(be),
          tm = logic_and_left(aw), um = logic_and_left(bw);
  Theorem equal = topology_equal_chain(logic_eq_symmetry(logic_and_right(aw)),
                                       logic_and_right(bw));
  Theorem times = an_same_time(&a, &b, t, u, va, vb, tm, um, equal);
  equal = topology_equal_chain(
      equal,
      topology_guarded_argument(at, logic_eq_symmetry(times), b.curve, true));
  equal =
      topology_equal_chain(logic_eq_symmetry(an_value(&a, t, tm)),
                           topology_equal_chain(equal, an_value(&b, t, tm)));
  Symbol aa = an_angle(&a, t), ba = an_angle(&b, t), pa = term(at, a.base, aa),
         pb = term(at, a.base, ba),
         radius = term(require_annulus_radius(topology_state), a.r, t);
  Theorem openedA = fol_rewrite(
              va,
              topology_opened(require_annulus_connector_valid(topology_state),
                              X, first)),
          openedB = fol_rewrite(
              vb,
              topology_opened(require_annulus_connector_valid(topology_state),
                              X, second)),
          rp = logic_and_right(logic_and_left(openedA));
  Theorem range = an_radius_range(a.r, t, logic_and_left(rp),
                                  logic_and_right(rp), tm),
          positive = logic_and_left(logic_and_right(range));
  Theorem normalized = topology_implication(
      "plane-similarity-injective", term(boolean.Pair, a.center, radius),
      term(boolean.Pair, pa, pb), bool_implications_conjoin(positive, equal));
  Theorem half[2] = {topology_implication("segment-half-range", first, t,
                                          bool_implications_conjoin(
                                              logic_and_right(openedA), tm)),
                     topology_implication("segment-half-range", second, t,
                                          bool_implications_conjoin(
                                              logic_and_right(openedB), tm))};
  Theorem loop = topology_implication("square-boundary-loop", boolean.False,
                                      boolean.True, an_unit_square_valid(k)),
          simple = fol_rewrite(
              logic_and_left(loop),
              topology_opened(require_simple_closed_curve(topology_state),
                              a.base, a.base)),
          continuous = logic_and_left(simple),
          inject = logic_and_right(logic_and_right(simple));
  Theorem coords[2];
  Symbol args[] = {aa, ba}, points[] = {pa, pb};
  for (unsigned i = 0; i < 2; ++i) {
    Theorem real = logic_and_left(subarc_half_parts(args[i], half[i]));
    Theorem member = fol_rewrite_reverse(
        real, an_eq("real-set-membership", args[i], args[i]));
    Theorem typed =
        topology_curve_map_output(a.base, args[i], continuous, member);
    coords[i] = complex_fixed(points[i], typed);
  }
  normalized =
      topology_equal_chain(logic_eq_symmetry(coords[0]),
                           topology_equal_chain(normalized, coords[1]));
  Theorem same = fol_apply_bounded(
      fol_apply_bounded(fol_all_eliminate(inject, term(boolean.Pair, aa, ba)),
                        bool_implications_conjoin(half[0], half[1]), NULL),
      normalized, NULL);
  Theorem ordered = topology_implication(
      "segment-parameter-ordered", Y, t,
      bool_implications_conjoin(logic_and_right(logic_extract(k, g)), tm));
  ordered = fol_eq_rewrite_bounded(
      ordered, topology_guarded_argument(lt, same, ba, false), NULL);
  ordered = fol_rewrite(ordered, topology_opened(lt, ba, ba));
  Theorem no = logic_contradiction(logic_from_truth(k, le_reflexive(ba)),
                                   ordered, boolean.False);
  Theorem result = topology_negate_after_contradiction(no);
  result = fol_rewrite_reverse(fol_all_intro(all, logic_curry(result)), def);
  (void)hu;
  an_end(&scope);
  return result;
}
