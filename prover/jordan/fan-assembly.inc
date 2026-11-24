/* All geometry is proved once for ordered parameters; the final wrapper only
 * changes the three labels. */
static Theorem fan_valid(Symbol geometry, Symbol u, Symbol s, Theorem geom,
                         Theorem uh, Theorem sh) {
  return fol_rewrite_reverse(
      bool_implications_conjoin(geom, bool_implications_conjoin(uh, sh)),
      topology_opened(require_annulus_connector_valid(topology_state), geometry,
                      term(boolean.Pair, u, s)));
}
static Theorem fan_spoke_valid_from(Symbol geometry, Symbol ends,
                                    Theorem valid) {
  Theorem p = fol_rewrite(
      valid, topology_opened(require_annulus_connector_valid(topology_state),
                             geometry, ends));
  Symbol u = unary(boolean.P0, ends);
  Theorem uh = logic_and_left(logic_and_right(p));
  return fol_rewrite_reverse(
      fan_valid(geometry, u, u, logic_and_left(p), uh, uh),
      topology_opened(require_square_spoke_valid(topology_state), geometry, u));
}
static Theorem fan_trace_cases(Symbol z, Symbol geometry, Symbol ends,
                               Theorem member) {
  Symbol p = term(require_square_spoke(topology_state), geometry,
                  unary(boolean.P0, ends)),
         c = term(require_annulus_connector(topology_state), geometry, ends),
         im = require_curve_image(topology_state);
  member = fol_rewrite(
      member,
      proof_congruence(sets.In, proof_refl(z),
                       topology_opened(require_square_fan_trace(topology_state),
                                       geometry, ends)));
  return fol_rewrite(member,
                     set_union2_membership(z, unary(im, p), unary(im, c)));
}
static Theorem fan_trace_include(Symbol z, Symbol geometry, Symbol ends,
                                 Theorem member, bool connector) {
  Symbol im = require_curve_image(topology_state),
         p = term(require_square_spoke(topology_state), geometry,
                  unary(boolean.P0, ends)),
         c = term(require_annulus_connector(topology_state), geometry, ends);
  member = logic_or_intro(member, set_in(z, unary(im, connector ? p : c)),
                          connector);
  member = fol_rewrite_reverse(
      member, set_union2_membership(z, unary(im, p), unary(im, c)));
  return fol_rewrite_reverse(
      member,
      proof_congruence(sets.In, proof_refl(z),
                       topology_opened(require_square_fan_trace(topology_state),
                                       geometry, ends)));
}
static Theorem fan_arm_build(Symbol geometry, Symbol ends, Theorem valid,
                             Theorem axes) {
  Symbol g = get_thm(valid)->x, p = unary(boolean.P0, geometry),
         r = unary(boolean.P1, geometry), u = unary(boolean.P0, ends),
         prefix = term(require_square_spoke(topology_state), geometry, u),
         connector =
             term(require_annulus_connector(topology_state), geometry, ends),
         at = require_graph_apply(topology_state),
         q = term(at, prefix, boolean.True),
         last = term(at, connector, boolean.True),
         im = require_curve_image(topology_state),
         rh = term(require_real_mul(topology_state), r, an_half()),
         lt = require_real_less(topology_state),
         le = require_real_le(topology_state);
  Theorem parts = fol_rewrite(
              valid,
              topology_opened(require_annulus_connector_valid(topology_state),
                              geometry, ends)),
          geom = logic_and_left(parts), rp = logic_and_right(geom),
          sv = fan_spoke_valid_from(geometry, ends, valid),
          pe = topology_implication("square-spoke-endpoints", geometry, u, sv),
          ce = topology_implication("annulus-connector-endpoints", geometry,
                                    ends, valid),
          joined = topology_equal_chain(logic_and_left(ce),
                                        logic_eq_symmetry(logic_and_right(pe))),
          arc = topology_implication("annulus-connector-arc", geometry, ends,
                                     valid);
  Theorem definition =
      topology_opened(require_square_fan_arm(topology_state), geometry, ends);
  Symbol rest = topology_application(get_thm(definition)->f, boolean.And).y;
  rest = topology_application(rest, boolean.And).y;
  rest = topology_application(rest, boolean.And).y;
  rest = topology_application(rest, boolean.And).y;
  Symbol all = topology_application(rest, boolean.And).x,
         z = fol_witness(all, false),
         trace = term(require_square_fan_trace(topology_state), geometry, ends),
         h = term(boolean.And, g, set_in(z, trace));
  Theorem cases = fan_trace_cases(z, geometry, ends,
                                  logic_and_right(logic_assume(h))),
          branches[2];
  Symbol images[] = {unary(im, prefix), unary(im, connector)};
  for (unsigned i = 0; i < 2; ++i) {
    Symbol k = term(boolean.And, h, set_in(z, images[i])),
           distance = term(require_plane_distance(topology_state), z, p);
    Theorem member = logic_and_right(logic_assume(k)),
            radial = topology_implication(
                i ? "annulus-trace-radial" : "square-spoke-trace-ray",
                term(boolean.Pair, geometry, i ? ends : u), z,
                bool_implications_conjoin(logic_weaken(k, i ? valid : sv),
                                          member)),
            typed = i ? logic_and_left(logic_and_left(radial))
                      : logic_and_left(radial),
            upper =
                i ? logic_and_right(logic_and_right(logic_and_left(radial)))
                  : logic_and_right(logic_and_left(logic_and_right(radial)));
    Theorem interval =
                an_radius_interval(r, logic_weaken(k, logic_and_left(rp)),
                                   logic_weaken(k, logic_and_right(rp))),
            strict = 0;
    if (!i) {
      strict = topology_weak_strict(distance, rh, r, upper,
                                    logic_and_right(interval));
      upper = topology_strict_to_weak(distance, r, strict);
    }
    Theorem inside =
        fol_rewrite_reverse(bool_implications_conjoin(typed, upper),
                            topology_exact_truth(topology_truth(
                                "closed-square-metric", geometry, z)));
    Symbol boundary =
               set_in(z, term(require_square_boundary(topology_state), p, r)),
           b = term(boolean.And, k, boundary);
    Theorem radius = topology_implication(
                "square-boundary-radius", geometry, z,
                bool_implications_conjoin(logic_weaken(b, geom),
                                          logic_and_right(logic_assume(b)))),
            contact;
    if (i)
      contact = fol_apply_bounded(
          logic_weaken(b, logic_and_right(logic_and_right(radial))), radius,
          NULL);
    else {
      Theorem impossible = fol_eq_rewrite_bounded(
          logic_weaken(b, strict),
          topology_guarded_argument(lt, radius, r, false), NULL);
      impossible = fol_rewrite(impossible, topology_opened(lt, r, r));
      contact = logic_contradiction(logic_from_truth(b, le_reflexive(r)),
                                    impossible, eq_value(z, last));
    }
    branches[i] = bool_implications_conjoin(inside, logic_curry(contact));
  }
  Theorem local = fol_all_intro(all, logic_curry(logic_or_cases(
                                         cases, branches[0], branches[1]))),
          center = fan_trace_member(p, prefix, boolean.False,
                                    subarc_unit_endpoint(boolean.False, g),
                                    logic_eq_symmetry(logic_and_left(pe)));
  center = fan_trace_include(p, geometry, ends, center, false);
  Theorem facts = bool_implications_conjoin(
      valid,
      bool_implications_conjoin(
          axes,
          bool_implications_conjoin(
              arc, bool_implications_conjoin(
                       joined, bool_implications_conjoin(local, center)))));
  (void)q;
  (void)le;
  return fol_rewrite_reverse(facts, definition);
}
static Theorem fan_pair_build(Symbol geometry, Symbol a, Symbol b, Theorem va,
                              Theorem vb, Theorem ordered) {
  Symbol g = get_thm(va)->x, p = unary(boolean.P0, geometry),
         u = unary(boolean.P0, a), v = unary(boolean.P0, b),
         im = require_curve_image(topology_state),
         ps[] = {term(require_square_spoke(topology_state), geometry, u),
                 term(require_square_spoke(topology_state), geometry, v)},
         cs[] = {term(require_annulus_connector(topology_state), geometry, a),
                 term(require_annulus_connector(topology_state), geometry, b)},
         traces[] = {
             term(require_square_fan_trace(topology_state), geometry, a),
             term(require_square_fan_trace(topology_state), geometry, b)};
  Theorem sa = fan_spoke_valid_from(geometry, a, va),
          sb = fan_spoke_valid_from(geometry, b, vb),
          ne = topology_strict_unequal(u, v, logic_and_left(ordered)),
          disjoint = topology_implication(
              "square-annulus-connectors", geometry, term(boolean.Pair, a, b),
              bool_implications_conjoin(bool_implications_conjoin(va, vb),
                                        ordered));
  Theorem def = topology_opened(require_square_fan_separated(topology_state),
                                geometry, term(boolean.Pair, a, b));
  Symbol all = get_thm(def)->f, z = fol_witness(all, false),
         members =
             term(boolean.And, set_in(z, traces[0]), set_in(z, traces[1])),
         h = term(boolean.And, g, members);
  Theorem left = fan_trace_cases(
              z, geometry, a, logic_and_left(logic_and_right(logic_assume(h)))),
          outer[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol m1 = set_in(z, unary(im, i ? cs[0] : ps[0])),
           k = term(boolean.And, h, m1);
    Theorem right = fan_trace_cases(
                z, geometry, b,
                logic_weaken(
                    k, logic_and_right(logic_and_right(logic_assume(h))))),
            inner[2];
    for (unsigned j = 0; j < 2; ++j) {
      Symbol m2 = set_in(z, unary(im, j ? cs[1] : ps[1])),
             l = term(boolean.And, k, m2);
      Theorem ma = logic_extract(l, m1), mb = logic_and_right(logic_assume(l));
      if (!i && !j)
        inner[j] = topology_implication(
            "square-spokes-meet",
            term(boolean.Pair, geometry, term(boolean.Pair, u, v)), z,
            bool_implications_conjoin(
                bool_implications_conjoin(
                    logic_weaken(l, sa),
                    bool_implications_conjoin(logic_weaken(l, sb),
                                              logic_weaken(l, ne))),
                bool_implications_conjoin(ma, mb)));
      else if (i && j) {
        Theorem no = set_disjoint_member(unary(im, cs[0]), unary(im, cs[1]), z,
                                         logic_weaken(l, disjoint), ma);
        inner[j] = logic_contradiction(mb, no, eq_value(z, p));
      } else {
        Theorem contact = topology_implication(
                    "spoke-connector-contact",
                    term(boolean.Pair, geometry,
                         term(boolean.Pair, i ? v : u, i ? a : b)),
                    z,
                    bool_implications_conjoin(
                        bool_implications_conjoin(logic_weaken(l, i ? sb : sa),
                                                  logic_weaken(l, i ? va : vb)),
                        bool_implications_conjoin(i ? mb : ma, i ? ma : mb))),
                same = logic_and_left(contact);
        if (i)
          same = logic_eq_symmetry(same);
        inner[j] =
            logic_contradiction(same, logic_weaken(l, ne), eq_value(z, p));
      }
    }
    outer[i] = logic_or_cases(right, inner[0], inner[1]);
  }
  return fol_rewrite_reverse(
      fol_all_intro(all, logic_curry(logic_or_cases(left, outer[0], outer[1]))),
      def);
}
typedef struct {
  AnnulusScopes base;
  FolFold folds[12];
} FanScopes;
static void fan_begin(FanScopes *s) {
  an_begin(&s->base);
  FolOperator ops[] = {{require_square_spoke(topology_state), 0, 2},
                       {require_square_spoke_valid(topology_state), 0, 2},
                       {require_square_fan_trace(topology_state), 0, 2},
                       {require_square_fan_arm(topology_state), 0, 2},
                       {require_square_fan_separated(topology_state), 0, 2},
                       {require_square_fan(topology_state), 0, 2},
                       {require_square_port_parameters(topology_state), 0, 0},
                       {require_axis_trace(topology_state), 0, 2},
                       {require_axis_aligned(topology_state), 0, 2},
                       {require_scaled_square_parameter(topology_state), 0, 2},
                       {require_closed_square(topology_state), 0, 2},
                       {require_square_boundary(topology_state), 0, 2}};
  fol_operators_begin(s->folds, 12, ops);
}
static void fan_end(FanScopes *s) {
  fol_operators_end(s->folds, 12);
  an_end(&s->base);
}
static Theorem ordered_square_fan(void) {
  const char *deps[] = {
      "square-spoke-axes",           "annulus-connector-arc",
      "annulus-connector-endpoints", "annulus-trace-radial",
      "square-spoke-trace-ray",      "square-boundary-radius",
      "closed-square-metric",        "square-spokes-meet",
      "spoke-connector-contact",     "square-annulus-connectors"};
  an_prepare(deps, 10);
  FanScopes sc;
  fan_begin(&sc);
  ThmBody law = an_law("ordered-square-fan");
  Symbol g = law.x,
         s[] = {unary(boolean.P0, Y), unary(boolean.P0, unary(boolean.P1, Y)),
                unary(boolean.P1, unary(boolean.P1, Y))},
         e[3];
  Theorem given = logic_assume(g), geom = logic_and_left(given),
          half = logic_and_left(logic_and_right(given)),
          order = logic_and_right(logic_and_right(given)),
          frame =
              logic_from_truth(g, topology_truth("square-port-frame", X, Y)),
          axes = topology_implication("square-spoke-axes", X, Y, geom), va[3],
          arms[3];
  for (unsigned i = 0; i < 3; ++i) {
    e[i] = term(boolean.Pair, fan_port(i), s[i]);
    Theorem sh = i ? (i == 1 ? logic_and_left(logic_and_right(half))
                             : logic_and_right(logic_and_right(half)))
                   : logic_and_left(half),
            ax = i ? (i == 1 ? logic_and_left(logic_and_right(axes))
                             : logic_and_right(logic_and_right(axes)))
                   : logic_and_left(axes);
    va[i] = fan_valid(X, fan_port(i), s[i], geom,
                      fan_port_part(frame, i, false), sh);
    arms[i] = fan_arm_build(X, e[i], va[i], ax);
  }
  Theorem u01 = logic_and_left(logic_and_left(logic_and_right(frame))),
          u12 = logic_and_right(logic_and_left(logic_and_right(frame))),
          u02 = topology_strict_weak(
              fan_port(0), fan_port(1), fan_port(2), u01,
              topology_strict_to_weak(fan_port(1), fan_port(2), u12)),
          s01 = logic_and_left(order), s12 = logic_and_right(order),
          s02 = topology_strict_weak(s[0], s[1], s[2], s01,
                                     topology_strict_to_weak(s[1], s[2], s12));
  Theorem pair01 = fan_pair_build(X, e[0], e[1], va[0], va[1],
                                  bool_implications_conjoin(u01, s01)),
          pair02 = fan_pair_build(X, e[0], e[2], va[0], va[2],
                                  bool_implications_conjoin(u02, s02)),
          pair12 = fan_pair_build(X, e[1], e[2], va[1], va[2],
                                  bool_implications_conjoin(u12, s12));
  Symbol es = term(boolean.Pair, e[0], term(boolean.Pair, e[1], e[2]));
  Theorem result = fol_rewrite_reverse(
      bool_implications_conjoin(
          bool_implications_conjoin(
              arms[0], bool_implications_conjoin(arms[1], arms[2])),
          bool_implications_conjoin(pair01,
                                    bool_implications_conjoin(pair02, pair12))),
      topology_opened(require_square_fan(topology_state), X, es));
  fan_end(&sc);
  return result;
}
