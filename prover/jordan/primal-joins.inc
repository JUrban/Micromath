typedef struct {
  Symbol graph, vertexSet, edges[2], support[2];
  DrawnSplice splice;
  Theorem input, simple, carrier[2], reps[2], fullNodes[2], primal[2], planar[2], supported;
} PrimalJoin;

static void primal_join_blocks(PrimalJoin *p, Symbol vertices, const Symbol edges[2], const Symbol maps[2],
                               Theorem simple, Theorem disjoint, const Theorem primal[2], const Theorem plans[2]) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(simple)->x;
  p->input = logic_assume(g);
  p->vertexSet = vertices;
  p->simple = simple;
  p->graph = pair(vertices,set_union2(edges[0],edges[1]));
  EarMap block[2];
  Theorem rows[2];
  for (unsigned j = 0; j < 2; ++j) {
    p->edges[j] = edges[j];
    p->support[j] = set_bigunion(edges[j]);
    Symbol graph = pair(vertices,edges[j]);
    Theorem records = fol_rewrite(primal[j],topology_opened(require_drawn_primal_map(s),graph,maps[j]));
    Theorem rest = logic_and_right(logic_and_right(records)), more = logic_and_right(rest);
    p->carrier[j] = logic_and_left(rest);
    p->reps[j] = logic_and_left(logic_and_right(more));
    p->primal[j] = primal[j];
    p->planar[j] = plans[j];
    rows[j] = logic_and_left(more);
    block[j] = ear_map_view(maps[j],logic_and_left(records));
  }
  Theorem canon = logic_from_truth(g,topology_truth("drawn-darts-edge-partition",vertices,pair(edges[0],edges[1])));
  Theorem law = logic_and_right(canon);
  Theorem separate = logic_apply(law,topology_matched(disjoint,topology_application(get_thm(law)->y,boolean.Impl).x));
  Symbol d0 = block[0].d, d1 = block[1].d;
  Symbol u = drawn_dart_set(vertices,edges[0]), v = drawn_dart_set(vertices,edges[1]), x = context.Bvar0;
  Theorem bothCarrier = logic_eq_congruence(boolean.Pair,p->carrier[0],p->carrier[1]);
  Theorem transformed = fol_predicate_congruence(logic_eq_symmetry(bothCarrier),set_disjoint(fst(x),snd(x)));
  Theorem dartApart = topology_matched(rewrite(separate,transformed),set_disjoint(d0,d1));
  DartMapUnion unionMap = dart_map_union(&block[0],&block[1],dartApart);
  DrawnSplice *sp = &p->splice;
  sp->old = block[0];
  sp->ear = block[1];
  sp->before = unionMap.joined;
  sp->face.rows = rows[0];
  sp->earRows = rows[1];
  sp->blockRow[0] = unionMap.rows[0];
  sp->blockRow[1] = unionMap.rows[1];
  sp->disjoint = dartApart;
  Theorem from = fol_object_congruence(bothCarrier,set_union2(fst(x),snd(x)));
  sp->carrier = topology_equal_chain(topology_matched(from,eq_value(sp->before.d,set_union2(u,v))),
      logic_eq_symmetry(logic_and_left(canon)));
  Theorem orbits = dart_union_orbits(&unionMap,1);
  Theorem sides = logic_and_left(orbits);
  Theorem prev[] = {logic_and_right(logic_and_left(sides)),logic_and_right(logic_and_right(sides))};
  for (unsigned j = 0; j < 2; ++j) {
    Symbol x0 = context.Bvar0, d = block[j].d, dAll = sp->before.d, n = sp->before.n;
    Symbol all = quant_all_implies(set_in(x0,ctx_lift(d)),
        eq_value(map_orbit(ctx_lift(dAll),ctx_lift(n),x0),set_select(ctx_lift(d),same_tail_body(x0))));
    Symbol dart = fol_witness(all,false), h = both(g,set_in(dart,d));
    Theorem member = logic_and_right(logic_assume(h));
    Theorem value = guarded_all_at(prev[j],dart,member);
    Theorem old = guarded_all_at(rows[j],dart,member);
    Theorem fiber = logic_and_left(logic_and_right(logic_and_right(old)));
    p->fullNodes[j] = fol_all_intro(all,logic_curry(topology_equal_chain(value,fiber)));
  }
}

static Theorem primal_join_dart_tail(const PrimalJoin *p, unsigned side, Symbol dart, Theorem member) {
  PrimalComponent view = {.graph=pair(p->vertexSet,p->edges[side]),.carrier=p->carrier[side]};
  Theorem edge;
  return primal_active_tail(&view,dart,member,&edge);
}

static Theorem primal_join_other_tail(const PrimalJoin *p, unsigned side, Symbol x, Symbol y, Theorem xIn,
                                     Theorem yIn, Theorem equal) {
  Symbol g = get_thm(equal)->x, a = p->support[0], b = p->support[1], tail = fst(x);
  Theorem member = primal_join_dart_tail(p,side,x,xIn);
  Theorem outside = primal_join_dart_tail(p,1-side,y,yIn);
  outside = rewrite(outside,topology_guarded_argument(sets.In,logic_eq_symmetry(equal),p->support[1-side],false));
  Theorem deny = dir_no_point(a,b,tail,logic_weaken(g,p->supported),side ? outside : member);
  return refute(side ? member : outside,deny);
}

static Theorem primal_join_disjoint_fiber(const PrimalJoin *p, unsigned side, Symbol root, Theorem live) {
  const DrawnSplice *sp = &p->splice;
  Symbol g = get_thm(live)->x, d[] = {sp->old.d,sp->ear.d}, full = sp->before.d, body = same_tail_body(root);
  Symbol local = set_select(d[side],body), all = set_select(full,body), x = set_subset_witness(local,all);
  Symbol h = both(g,set_in(x,local));
  Theorem member = fol_rewrite(logic_and_right(logic_assume(h)),evaluated_selection(d[side],body,x));
  Theorem intoUnion = ear_block_member(sp,side,x,logic_and_left(member));
  Theorem intoFull = fol_rewrite_reverse(conjoin(intoUnion,logic_and_right(member)),evaluated_selection(full,body,x));
  Theorem into = set_subset_intro(local,all,logic_curry(intoFull));
  x = set_subset_witness(all,local);
  h = both(g,set_in(x,all));
  Theorem pieces = fol_rewrite(logic_and_right(logic_assume(h)),evaluated_selection(full,body,x));
  Theorem choices = fol_rewrite(logic_and_left(pieces),set_union2_membership(x,d[0],d[1]));
  Symbol yes = both(h,set_in(x,d[side])), no = both(h,set_in(x,d[1-side]));
  Theorem good = fol_rewrite_reverse(conjoin(logic_and_right(logic_assume(yes)),logic_weaken(yes,logic_and_right(pieces))),
      evaluated_selection(d[side],body,x));
  Theorem angle = logic_eq_symmetry(logic_weaken(no,logic_and_right(pieces)));
  Theorem off = primal_join_other_tail(p,side,root,x,logic_weaken(no,live),logic_and_right(logic_assume(no)),angle);
  Theorem contradiction = logic_contradiction(off,logic_from_truth(no,proof_symm(bool_evaluate(neg(boolean.False)))),set_in(x,local));
  Theorem back = side ? logic_or_cases(choices,contradiction,good) : logic_or_cases(choices,good,contradiction);
  Theorem intoSmall = set_subset_intro(all,local,logic_curry(back));
  return fol_rewrite(conjoin(into,intoSmall),set_extensionality(local,all));
}

static Theorem primal_join_disjoint_nodes(const PrimalJoin *p, Symbol dart, Theorem member) {
  const DrawnSplice *sp = &p->splice;
  Symbol g = get_thm(member)->x, d[] = {sp->old.d,sp->ear.d};
  Theorem choices = fol_rewrite(member,set_union2_membership(dart,d[0],d[1])), outcomes[2];
  for (unsigned j = 0; j < 2; ++j) {
    Symbol h = both(g,set_in(dart,d[j]));
    Theorem live = logic_and_right(logic_assume(h));
    Theorem orbit = guarded_all_at(p->fullNodes[j],dart,live);
    outcomes[j] = topology_equal_chain(orbit,primal_join_disjoint_fiber(p,j,dart,live));
  }
  return logic_or_cases(choices,outcomes[0],outcomes[1]);
}

static Theorem primal_join_incidence(const PrimalJoin *p, const EarMap *m, bool swapped,
                                     const Theorem *faceMoves, const Theorem *heads, Theorem nodes) {
  const DrawnSplice *sp = &p->splice;
  Symbol g = get_thm(p->input)->x;
  Symbol all = cycle_incidence(m->d,m->e,m->n,m->f), x = fol_witness(all,false), h = both(g,set_in(x,m->d));
  Theorem member = logic_and_right(logic_assume(h));
  Theorem edge = ear_joined_reversal(sp,x,member);
  Theorem face = swapped ? ear_face_head_after(sp,1,x,faceMoves,heads,member) : ear_joined_face_head(sp,x,member);
  Theorem node = swapped ? guarded_all_at(nodes,x,member) : primal_join_disjoint_nodes(p,x,member);
  Theorem rows = fol_all_intro(all,logic_curry(conjoin(edge,conjoin(face,node))));
  return topology_implication("drawn-primal-map-from-incidence",p->graph,m->map,
      conjoin(p->simple,conjoin(m->valid,conjoin(sp->carrier,rows))));
}

static Theorem drawn_primal_map_disjoint_union(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"drawn-darts-edge-partition","disjoint-finite-map-union","disjoint-permutation-union-orbits",
    "disjoint-finite-map-union-planar","drawn-primal-map-from-incidence"};
  for (unsigned j = 0; j < sizeof names / sizeof *names; ++j)
    require_topology_theorem(s,jordan_challenge(names[j]));
  FolOperator operators[] = {{require_simple_graph(s),0,1},{require_graph_apply(s),0,2},
    {require_finite(s),0,1},{require_is_finite_map(s),0,1},{require_drawn_darts(s),0,2},{require_finite_orbit(s),0,2},
    {require_drawn_primal_map(s),0,2},{require_permutation_on(s),0,2},{require_map_planar(s),0,1},
    {require_select(s),2,2},{sets.Union2,0,2},{sets.Disjoint,0,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-primal-map-disjoint-union");
  Symbol g = statement.x, vertices = fst(X), edges[] = {fst(snd(X)),snd(snd(X))}, maps[] = {fst(Y),snd(Y)};
  Theorem input = logic_assume(g), details = logic_and_right(input), separate = logic_and_left(details);
  Theorem blocks = logic_and_right(details), left = logic_and_left(blocks), right = logic_and_right(blocks);
  Theorem primal[] = {logic_and_left(left),logic_and_left(right)}, plans[] = {logic_and_right(left),logic_and_right(right)};
  PrimalJoin join = {.supported=logic_and_right(separate)};
  primal_join_blocks(&join,vertices,edges,maps,logic_and_left(input),logic_and_left(separate),primal,plans);
  DrawnSplice *sp = &join.splice;
  Theorem formed = primal_join_incidence(&join,&sp->before,false,NULL,NULL,0);
  Theorem typed = conjoin(sp->old.valid,conjoin(sp->ear.valid,sp->disjoint));
  Theorem planarity = topology_implication("disjoint-finite-map-union-planar",maps[0],maps[1],
      conjoin(typed,conjoin(plans[0],plans[1])));
  Theorem output = fol_exists_intro(statement.y,sp->before.map,conjoin(formed,planarity));
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  return output;
}
