static Theorem cycle_closing_edge(const DrawnSplice *s, Symbol edge, Theorem original, Theorem endpoints, Theorem distinct) {
  DefinitionState *st = topology_state;
  const DrawnPath *p = &s->path.path;
  Symbol g = get_thm(original)->x, a = at(p->seq,boolean.False), b = at(p->seq,step_index(p->n));
  Symbol v = s->face.drawing.vertices, graph = s->face.drawing.graph;
  Symbol on = require_graph_edge_on(st), simple = require_simple_graph(st), close = set_upair(a,b);
  Theorem law = fol_rewrite(s->face.drawing.simple,topology_opened(simple,graph,graph));
  Theorem typed = guarded_all_at(law,edge,original);
  Theorem ex = fol_rewrite(typed,topology_opened(on,edge,v));
  Symbol w = fol_witness(get_thm(ex)->y,true), u = fst(w), z = snd(w), other = set_upair(u,z);
  Theorem values = fol_exists_eliminate(ex), edgeEq = logic_and_right(logic_and_right(values));
  Theorem single = logic_from_truth(g,topology_walk_set_truth("singleton-union",edge,edge));
  Theorem aEdge = replace_set(a,logic_and_left(endpoints),single), bEdge = replace_set(b,logic_and_right(endpoints),single);
  aEdge = replace_set(a,aEdge,edgeEq);
  bEdge = replace_set(b,bEdge,edgeEq);
  Theorem whole = apply(conjoin(aEdge,conjoin(bEdge,distinct)),set_upair_exhaust(u,z,a,b));
  Theorem covers = apply(conjoin(aEdge,bEdge),set_upair_subset(a,b,other));
  Theorem same = fol_rewrite(conjoin(whole,covers),set_extensionality(other,close));
  return topology_equal_chain(edgeEq,same);
}

static Theorem cycle_darts_of_edge(Symbol vertices, Symbol edge, Symbol a, Symbol b, Theorem edgeEq,
                                    Theorem endpointTypes, Theorem distinct) {
  Symbol g = get_thm(edgeEq)->x, kept = set_singleton(edge), canonical = drawn_dart_set(vertices,kept);
  Symbol directed[2] = {pair(a,b),pair(b,a)}, local = set_upair(directed[0],directed[1]);
  Symbol x = set_subset_witness(canonical,local), h = both(g,set_in(x,canonical));
  Theorem extracted = fol_rewrite(logic_and_right(logic_assume(h)),drawn_dart_member(x,vertices,kept));
  Theorem pairShape = logic_and_left(fol_rewrite(logic_and_left(extracted),set_product_membership(x,vertices,vertices)));
  Theorem exact = fol_rewrite(logic_and_right(extracted),set_singleton_membership(dart_edge(x),edge));
  Theorem view = topology_equal_chain(exact,logic_weaken(h,edgeEq));
  Theorem ordered = path_dart_order(x,a,b,pairShape,view,logic_weaken(h,distinct));
  Theorem forward = set_subset_intro(canonical,local,logic_curry(fol_rewrite_reverse(ordered,
      set_upair_membership(x,directed[0],directed[1]))));

  x = set_subset_witness(local,canonical);
  h = both(g,set_in(x,local));
  Theorem cases = fol_rewrite(logic_and_right(logic_assume(h)),set_upair_membership(x,directed[0],directed[1]));
  Theorem choices[2];
  for (unsigned j = 0; j < 2; ++j) {
    Symbol q = both(h,eq_value(x,directed[j]));
    Theorem membership = logic_weaken(q,endpointTypes);
    if (j)
      membership = conjoin(logic_and_right(membership),logic_and_left(membership));
    Theorem prod = set_product_membership(directed[j],vertices,vertices);
    Theorem typed = fol_rewrite_reverse(topology_matched(conjoin(eq_under(q,directed[j]),membership),get_thm(prod)->f),prod);
    Theorem alias = logic_eq_symmetry(logic_weaken(q,edgeEq));
    if (j)
      alias = topology_equal_chain(topology_exact_under(q,set_upair_commutative(b,a)),alias);
    Theorem inK = fol_rewrite_reverse(topology_matched(alias,eq_value(dart_edge(directed[j]),edge)),
        set_singleton_membership(dart_edge(directed[j]),edge));
    Theorem rendered = fol_rewrite_reverse(conjoin(typed,inK),drawn_dart_member(directed[j],vertices,kept));
    choices[j] = rewrite(rendered,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(logic_assume(q))),canonical,false));
  }
  Theorem reverse = set_subset_intro(local,canonical,logic_curry(logic_or_cases(cases,choices[0],choices[1])));
  return fol_rewrite(conjoin(reverse,forward),set_extensionality(local,canonical));
}

static Theorem cycle_edge_tail_fiber(Symbol first, Symbol second, bool flip, Theorem apart) {
  Symbol d = set_upair(first,second), u = flip ? second : first, v = flip ? first : second;
  Symbol g = get_thm(apart)->x, fiber = set_select(d,same_tail_body(u)), single = set_singleton(u);
  Symbol x = set_subset_witness(fiber,single), h = both(g,set_in(x,fiber));
  Theorem in = fol_rewrite(logic_and_right(logic_assume(h)),evaluated_selection(d,same_tail_body(u),x));
  Theorem cases = fol_rewrite(logic_and_left(in),set_upair_membership(x,first,second));
  Symbol q = both(h,eq_value(x,v));
  Theorem tail = fol_object_congruence(logic_and_right(logic_assume(q)),fst(context.Bvar0));
  Theorem conflict = topology_equal_chain(logic_eq_symmetry(tail),logic_weaken(q,logic_and_right(in)));
  Theorem unequal = neg_eq_flip(fst(u),fst(v),logic_weaken(q,apart));
  Theorem no = logic_contradiction(conflict,topology_matched(unequal,neg(get_thm(conflict)->y)),set_in(x,single));
  Theorem yes = fol_rewrite_reverse(logic_and_right(logic_assume(both(h,eq_value(x,u)))),set_singleton_membership(x,u));
  Theorem forward = set_subset_intro(fiber,single,logic_curry(logic_or_cases(cases,flip ? no : yes,flip ? yes : no)));

  Symbol y = set_subset_witness(single,fiber), k = both(g,set_in(y,single));
  Theorem match = fol_rewrite(logic_and_right(logic_assume(k)),set_singleton_membership(y,u));
  Theorem uIn = subarc_pair_member(u,first,second,eq_under(k,u),flip);
  Theorem yIn = rewrite(uIn,topology_guarded_argument(sets.In,logic_eq_symmetry(match),d,false));
  Theorem appear = fol_rewrite_reverse(conjoin(yIn,fol_object_congruence(match,fst(context.Bvar0))),
      evaluated_selection(d,same_tail_body(u),y));
  Theorem reverse = set_subset_intro(single,fiber,logic_curry(appear));
  return fol_rewrite(conjoin(forward,reverse),set_extensionality(fiber,single));
}

static Symbol cycle_incidence(Symbol d, Symbol edge, Symbol n, Symbol f) {
  Symbol x = context.Bvar0, tail = fst(x), head = snd(x);
  Symbol reverse = at(ctx_lift(edge),x), step = at(ctx_lift(f),x);
  Symbol fiber = set_select(ctx_lift(d),same_tail_body(x));
  return quant_all_implies(set_in(x,ctx_lift(d)),both(eq_value(reverse,pair(head,tail)),
      both(eq_value(fst(step),head),eq_value(map_orbit(ctx_lift(d),ctx_lift(n),x),fiber))));
}

static Theorem cycle_edge_rows(const EarMap *m, Symbol a, Symbol b, Theorem apart, Theorem edges, Theorem nodes) {
  Symbol g = get_thm(edges)->x, x = context.Bvar0, d = m->d, t = fol_witness(cycle_incidence(d,m->e,m->n,m->f),false);
  Symbol all = cycle_incidence(d,m->e,m->n,m->f);
  ThmBody row = topology_application(get_thm(fol_evaluate(t,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x), bothDarts[] = {pair(a,b),pair(b,a)};
  Theorem options = fol_rewrite(logic_and_right(logic_assume(h)),set_upair_membership(t,bothDarts[0],bothDarts[1]));
  Theorem first[] = {logic_and_left(edges),logic_and_right(edges)}, fixed[] = {logic_and_left(nodes),logic_and_right(nodes)};
  Theorem closed = node_named_law("permutation-closed-carrier",d,m->n,m->fields[1]);
  Theorem cases[2];
  for (unsigned j = 0; j < 2; ++j) {
    Symbol root = bothDarts[j], k = both(h,eq_value(t,root));
    Theorem equal = logic_and_right(logic_assume(k));
    Theorem reverse = topology_equal_chain(topology_guarded_argument(require_graph_apply(topology_state),equal,m->e,true),
        logic_weaken(k,first[j]));
    Theorem right = fol_object_congruence(logic_eq_symmetry(equal),pair(snd(x),fst(x)));
    Theorem flip = topology_equal_chain(reverse,right);
    Theorem face = fol_object_congruence(flip,fst(x));
    Theorem rootLive = subarc_pair_member(root,bothDarts[0],bothDarts[1],eq_under(k,root),j != 0);
    Theorem test = node_named_law("orbit-fixed-singleton",pair(d,m->n),root,conjoin(logic_weaken(k,closed),rootLive));
    Theorem one = rewrite(logic_weaken(k,fixed[j]),logic_eq_symmetry(test));
    Theorem fiber = cycle_edge_tail_fiber(bothDarts[0],bothDarts[1],j != 0,logic_weaken(k,j ? neg_eq_flip(a,b,apart) : apart));
    Theorem atRoot = topology_equal_chain(one,logic_eq_symmetry(fiber));
    Theorem compare = fol_object_congruence(equal,map_orbit(ctx_lift(d),ctx_lift(m->n),x));
    Theorem shift = fol_object_congruence(logic_eq_symmetry(equal),set_select(ctx_lift(d),same_tail_body(x)));
    Theorem result = topology_equal_chain(compare,topology_equal_chain(atRoot,shift));
    cases[j] = topology_matched(conjoin(flip,conjoin(face,result)),row.y);
  }
  return fol_all_intro(all,logic_curry(logic_or_cases(options,cases[0],cases[1])));
}

static Theorem cycle_edge_simple_tails(const EarMap *m, Symbol a, Symbol b, Theorem apart) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(apart)->x, d = m->d, z = context.Bvar0, x = fst(z), y = snd(z), f = m->f;
  Symbol body = both(set_in(x,ctx_lift(d)),set_in(y,map_orbit(ctx_lift(d),ctx_lift(f),x)));
  Symbol all = quant_all_implies(body,term(boolean.Impl,eq_value(fst(x),fst(y)),eq_value(x,y)));
  Symbol k = fol_witness(all,false), u = fst(k), v = snd(k);
  ThmBody row = topology_application(get_thm(fol_evaluate(k,fol_body(all,false)))->f,boolean.Impl);
  ThmBody equal = topology_application(row.y,boolean.Impl);
  Symbol h = both(both(g,row.x),equal.x), orbit = map_orbit(d,f,u);
  Theorem fields = logic_extract(h,row.x), same = logic_and_right(logic_assume(h));
  Theorem definition = topology_opened(require_finite_orbit(s),pair(d,f),u);
  ThmBody selector = topology_application(get_thm(definition)->f,require_select(s));
  Theorem subset = logic_from_truth(h,proof_equation(set_select_subset(selector.x,selector.y)));
  subset = fol_rewrite_reverse(subset,proof_congruence(sets.Subset,definition,proof_refl(d)));
  Theorem vIn = sub_at(v,orbit,d,subset,logic_and_right(fields));
  Symbol ordered[] = {pair(a,b),pair(b,a)};
  Theorem cases = fol_rewrite(logic_and_left(fields),set_upair_membership(u,ordered[0],ordered[1]));
  Theorem outcomes[2];
  for (unsigned j = 0; j < 2; ++j) {
    Symbol local = both(h,eq_value(u,ordered[j])), pivot = ordered[j];
    Theorem uEq = logic_and_right(logic_assume(local));
    Theorem tails = topology_equal_chain(logic_eq_symmetry(logic_weaken(local,same)),fol_object_congruence(uEq,fst(z)));
    Theorem member = fol_rewrite_reverse(conjoin(logic_weaken(local,vIn),tails),evaluated_selection(d,same_tail_body(pivot),v));
    Theorem fiber = cycle_edge_tail_fiber(ordered[0],ordered[1],j != 0,logic_weaken(local,j ? neg_eq_flip(a,b,apart) : apart));
    Theorem inSingleton = replace_set(v,member,fiber);
    Theorem point = fol_rewrite(inSingleton,set_singleton_membership(v,pivot));
    outcomes[j] = topology_equal_chain(uEq,logic_eq_symmetry(point));
  }
  Theorem finished = logic_or_cases(cases,outcomes[0],outcomes[1]);
  return fol_all_intro(all,logic_curry(logic_curry(topology_matched(finished,equal.y))));
}

static Theorem cycle_singleton_bound(Symbol edge, Symbol edges, Theorem original) {
  Symbol single = set_singleton(edge), x = set_subset_witness(single,edges);
  Symbol h = both(get_thm(original)->x,set_in(x,single));
  Theorem same = fol_rewrite(logic_and_right(logic_assume(h)),set_singleton_membership(x,edge));
  Theorem in = rewrite(logic_weaken(h,original),
      topology_guarded_argument(sets.In,logic_eq_symmetry(same),edges,false));
  return set_subset_intro(single,edges,logic_curry(in));
}

static Theorem cycle_missing_tail(Symbol root, Symbol other, Theorem distinct) {
  Symbol g = get_thm(distinct)->x, x = context.Bvar0, single = set_singleton(root);
  Symbol all = quant_all_implies(set_in(x,ctx_lift(single)),neg(eq_value(fst(x),ctx_lift(other))));
  Symbol dart = fol_witness(all,false), h = both(g,set_in(dart,single));
  Theorem same = fol_rewrite(logic_and_right(logic_assume(h)),set_singleton_membership(dart,root));
  Theorem tail = fol_object_congruence(logic_eq_symmetry(same),fst(x));
  Theorem off = rewrite(logic_weaken(h,distinct),
      fol_object_congruence(tail,neg(eq_value(x,ctx_lift(other)))));
  return fol_all_intro(all,logic_curry(off));
}

static Theorem cycle_no_other_old_orbits(const DrawnSplice *s) {
  Symbol g = get_thm(s->after.valid)->x, x = context.Bvar0, d = s->old.d;
  Symbol old = map_orbit(ctx_lift(d),ctx_lift(s->old.f),x);
  Symbol after = map_orbit(ctx_lift(s->after.d),ctx_lift(s->after.f),x);
  Symbol member = set_in(x,ctx_lift(d));
  Symbol all = quant_all_implies(member,term(boolean.Impl,neg(member),eq_value(after,old)));
  Symbol root = fol_witness(all,false), on = set_in(root,d), h = both(both(g,on),neg(on));
  Symbol target = eq_value(map_orbit(s->after.d,s->after.f,root),map_orbit(d,s->old.f,root));
  Theorem impossible = logic_contradiction(logic_extract(h,on),logic_and_right(logic_assume(h)),target);
  return fol_all_intro(all,logic_curry(logic_curry(impossible)));
}

static Theorem cycle_face_family(const EarState *s) {
  const EarMap *m = ear_new_map(s);
  Symbol g = get_thm(m->valid)->x, family = s->faces;
  Symbol a = s->child[0], b = s->child[1], two = set_upair(a,b);
  Symbol x = set_subset_witness(family,two), h = both(g,set_in(x,family)), root;
  Theorem live, value = ear_family_dart(m,x,logic_and_right(logic_assume(h)),&root,&live);
  Theorem cases = ear_root_cases(s,root,live);
  ThmBody kinds = topology_application(get_thm(cases)->y,boolean.Or);
  ThmBody children = topology_application(kinds.x,boolean.Or);
  Symbol k = both(h,kinds.x), types[] = {children.x,children.y}, child[] = {a,b};
  Theorem matches[2];
  for (unsigned j = 0; j < 2; ++j) {
    Symbol t = both(k,types[j]);
    Theorem same = topology_equal_chain(logic_weaken(t,value),logic_and_right(logic_assume(t)));
    matches[j] = subarc_pair_member(x,a,b,same,j != 0);
  }
  Theorem inPair = logic_or_cases(logic_and_right(logic_assume(k)),matches[0],matches[1]);
  Symbol t = both(h,kinds.y);
  Theorem contradiction = logic_contradiction(logic_extract(t,set_in(root,s->face)),
      logic_extract(t,neg(set_in(root,s->face))),set_in(x,two));
  Theorem forward = set_subset_intro(family,two,logic_curry(logic_or_cases(cases,inPair,contradiction)));

  x = set_subset_witness(two,family);
  h = both(g,set_in(x,two));
  cases = fol_rewrite(logic_and_right(logic_assume(h)),set_upair_membership(x,a,b));
  for (unsigned j = 0; j < 2; ++j) {
    t = both(h,eq_value(x,child[j]));
    Theorem same = logic_eq_symmetry(logic_and_right(logic_assume(t)));
    matches[j] = rewrite(logic_weaken(t,s->childMembers[j]),topology_guarded_argument(sets.In,same,family,false));
  }
  Theorem reverse = set_subset_intro(two,family,logic_curry(logic_or_cases(cases,matches[0],matches[1])));
  return fol_rewrite(conjoin(forward,reverse),set_extensionality(family,two));
}

static Theorem cycle_faces_distinct(const EarState *s, Symbol ab, Symbol ba, Theorem distinct) {
  const DrawnSplice *sp = &s->splice;
  Symbol g = get_thm(distinct)->x, a = s->child[0], b = s->child[1];
  Symbol h = both(g,eq_value(a,b)), inFirst = set_in(ab,s->piece[1]), inSecond = set_in(ab,s->dir[1]);
  Theorem abIn = fol_rewrite_reverse(eq_under(h,ab),set_singleton_membership(ab,ab));
  Theorem inA = fol_rewrite_reverse(logic_or_intro(abIn,set_in(ab,s->dir[0]),false),
      set_union2_membership(ab,s->piece[0],s->dir[0]));
  Theorem inB = replace_set(ab,inA,logic_and_right(logic_assume(h)));
  Theorem cases = fol_rewrite(inB,set_union2_membership(ab,s->piece[1],s->dir[1]));
  Symbol p = both(h,inFirst), q = both(h,inSecond), d = sp->ear.d;
  Theorem abEq = fol_rewrite(logic_and_right(logic_assume(p)),set_singleton_membership(ab,ba));
  Theorem impossibility = refute(logic_eq_symmetry(abEq),logic_weaken(p,distinct));
  Theorem directionBound = cut_piece_subset(s->dir[1],s->dir[0],false,logic_weaken(q,logic_and_left(s->directions)));
  Theorem inPath = sub_at(ab,s->dir[1],d,directionBound,logic_and_right(logic_assume(q)));
  Theorem offPath = ear_not_in_block(sp,0,ab,logic_weaken(q,sp->inBlock[2]));
  return topology_negate_after_contradiction(logic_or_cases(cases,impossibility,refute(inPath,offPath)));
}

static Theorem cycle_old_cut(DrawnSplice *s, Symbol a, Symbol b, Theorem apart,
                            const Theorem onFace[2], Theorem edgeValues, Theorem singletons[2]) {
  const EarMap *old = &s->old;
  Symbol d = old->d, f = old->f, cuts = pair(b,a);
  Theorem roots = conjoin(onFace[0],conjoin(onFace[1],apart));
  Theorem change = topology_implication("permutation-swap-exists",pair(d,f),cuts,conjoin(old->fields[2],roots));
  Symbol q = fol_witness(get_thm(change)->y,true);
  Theorem facts = fol_exists_eliminate(change);
  Theorem swap = topology_implication("successor-swap-values",pair(d,pair(f,q)),cuts,
      conjoin(logic_and_right(facts),roots));
  Theorem closed = node_named_law("permutation-closed-carrier",d,q,logic_and_left(facts));
  Theorem rows[] = {logic_and_left(swap),logic_and_left(logic_and_right(swap))};
  Theorem values[] = {logic_and_left(edgeValues),logic_and_right(edgeValues)};
  Symbol order[] = {b,a};
  for (unsigned j = 0; j < 2; ++j) {
    Theorem fixed = topology_equal_chain(rows[j],values[j]);
    Theorem one = node_named_law("orbit-fixed-singleton",pair(d,q),order[j],conjoin(closed,onFace[j]));
    singletons[1-j] = rewrite(topology_matched(fixed,eq_value(at(q,order[j]),order[j])),logic_eq_symmetry(one));
  }
  s->cutOriginal = q;
  return facts;
}

static Theorem drawn_cycle_dart_map(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"single-drawn-edge-map","graph-edge-vertices","permutation-swap-exists",
    "drawn-path-contour","drawn-path-darts","drawn-darts-edge-partition","drawn-path-direction-supports",
    "disjoint-finite-map-union","disjoint-permutation-union-orbits","two-corner-face-splice","four-cut-stitch-orbits",
    "successor-swap-values","successor-swap-block-agreement","drawn-path-direction-orbits","two-tail-fiber-swaps"};
  const char *finite[] = {"orbit-self","orbit-subset","orbit-equal","permutation-closed-carrier",
    "orbit-closed-agreement","orbit-fixed-singleton"};
  for (unsigned i = 0; i < sizeof names / sizeof *names; ++i)
    require_topology_theorem(s,jordan_challenge(names[i]));
  for (unsigned i = 0; i < sizeof finite / sizeof *finite; ++i)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(finite[i]));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator operators[] = {{require_drawn_darts(s),0,2},{require_drawn_path_edges(s),0,1},
    {require_finite_graph(s),0,1},{require_simple_graph(s),0,1},{require_graph_edge_on(s),0,2},
    {require_drawn_ear(s),0,2},{require_finite(s),0,1},{require_is_finite_map(s),0,1},
    {require_permutation_on(s),0,2},{require_finite_orbit(s),0,2},{require_orbit_family(s),0,2},
    {require_closed_under(s),0,2},{require_permutation_successor_swap(s),0,2},{sets.Disjoint,0,2},{sets.Image,2,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-cycle-dart-map");
  Symbol g = statement.x, graph = fst(X), embedding = snd(X), edge = fst(Y), path = snd(Y), kept = set_singleton(edge);
  Theorem input = logic_assume(g), tail = logic_and_right(input), attachments = logic_and_right(tail);
  Theorem finiteGraph = logic_and_left(input), embedded = logic_and_left(tail), original = logic_and_left(attachments);
  Theorem ear = fol_rewrite(logic_and_right(attachments),topology_opened(require_drawn_ear(s),pair(graph,kept),path));
  Theorem locality = logic_and_right(logic_and_right(ear)), endpoints = logic_and_left(locality);
  Theorem pathProof = logic_and_left(ear);
  EarState state = {.input = input, .interior = logic_and_right(locality)};
  EarState *e = &state;
  DrawnSplice *sp = &e->splice;
  sp->path.input = pair(graph,path);
  sp->path.path = path_index_view(sp->path.input,pathProof);
  sp->face.drawing = drawing_view(graph,embedding,embedded);
  const DrawnPath *p = &sp->path.path;
  Symbol a = at(p->seq,boolean.False), b = at(p->seq,step_index(p->n));
  Symbol ab = pair(a,b), ba = pair(b,a), d = set_upair(ab,ba);
  Theorem distinct = two_path_ends_differ(&sp->path,g);
  Theorem edgeEq = cycle_closing_edge(sp,edge,original,endpoints,distinct);
  Theorem origPair = rewrite(original,topology_guarded_argument(sets.In,edgeEq,snd(graph),false));
  Theorem typed = topology_implication("graph-edge-vertices",graph,pair(a,b),conjoin(sp->face.drawing.simple,origPair));
  Theorem one = topology_implication("single-drawn-edge-map",a,b,distinct);
  Symbol rotations = fol_witness(get_thm(one)->y,true), rev = fst(rotations), n = snd(rotations);
  Theorem maps = fol_exists_eliminate(one), rows = logic_and_right(maps);
  Theorem edgeValues = logic_and_left(rows), rest = logic_and_right(rows);
  sp->old = ear_map_view(pair(d,pair(rev,pair(n,rev))),logic_and_left(maps));
  OldFace *f = &sp->face;
  f->kept = kept;
  f->d = d;
  f->f = rev;
  f->face = d;
  f->root = ab;
  f->finite = sp->old.finite;
  f->permutation = sp->old.fields[2];
  f->subset = logic_from_truth(g,set_subset_reflexive(d));
  f->rootEq = logic_eq_symmetry(logic_and_right(rest));
  f->retained = cycle_singleton_bound(edge,snd(graph),original);
  f->carrier = cycle_darts_of_edge(f->drawing.vertices,edge,a,b,edgeEq,typed,distinct);
  f->rows = cycle_edge_rows(&sp->old,a,b,distinct,edgeValues,logic_and_left(rest));
  f->simpleTails = cycle_edge_simple_tails(&sp->old,a,b,distinct);
  Theorem on[] = {subarc_pair_member(ba,ab,ba,eq_under(g,ba),true),
                  subarc_pair_member(ab,ab,ba,eq_under(g,ab),false)};
  Theorem heads = conjoin(topology_matched(eq_under(g,a),eq_value(snd(ba),a)),
                         topology_matched(eq_under(g,b),eq_value(snd(ab),b)));
  Symbol h = both(g,eq_value(ba,ab));
  Theorem headEq = fol_object_congruence(logic_and_right(logic_assume(h)),snd(context.Bvar0));
  Theorem apart = topology_negate_after_contradiction(refute(topology_matched(headEq,eq_value(a,b)),logic_weaken(h,distinct)));
  Theorem singletons[2];
  Theorem cut = cycle_old_cut(sp,ab,ba,apart,on,edgeValues,singletons);
  ear_attach_maps(sp,finiteGraph,ear,cut);
  ear_splice_points(sp,ba,ab,on[0],on[1],heads);
  Theorem separated = ear_joint_orbits(sp,on);
  Theorem swaps = ear_two_swaps(sp,separated,on);
  Theorem exact = ear_virtual_cuts(sp,swaps);
  Theorem supports = ear_orbit_replacement(sp,exact);
  e->face = d;
  e->faces = term(require_orbit_family(s),sp->after.d,sp->after.f);
  e->joinedD = eq_under(g,sp->before.d);
  e->earD = eq_under(g,sp->ear.d);
  e->directions = logic_and_left(topology_implication("drawn-path-direction-supports",sp->path.input,embedding,pathProof));
  e->apartDarts = sp->disjoint;
  e->unchangedOrbits = cycle_no_other_old_orbits(sp);
  e->partition = topology_exact_under(g,set_union_singletons(ab,ba));
  e->missingTail[0] = cycle_missing_tail(ab,b,distinct);
  e->missingTail[1] = cycle_missing_tail(ba,a,neg_eq_flip(a,b,distinct));
  Symbol darts[] = {ab,ba};
  Theorem joined[] = {logic_and_left(supports),logic_and_right(supports)};
  for (unsigned j = 0; j < 2; ++j) {
    e->corner[j] = darts[1-j];
    e->piece[j] = set_singleton(darts[j]);
    e->dir[j] = path_direction_set(&sp->path.path,j == 0);
    e->child[j] = set_union2(e->piece[j],e->dir[j]);
    Theorem moved = topology_guarded_argument(sets.Union2,singletons[j],e->dir[j],false);
    e->childOrbits[j] = topology_equal_chain(joined[j],moved);
    e->childMembers[j] = ear_face_family_entry(&sp->after,darts[j],e->child[j],sp->members[2*(1-j)],
                                               logic_eq_symmetry(e->childOrbits[j]));
  }
  Symbol goal = get_thm(fol_evaluate(sp->after.map,fol_body(statement.y,true)))->f;
  Symbol duties = topology_application(topology_application(goal,boolean.And).y,boolean.And).y;
  ThmBody incidences = topology_application(duties,boolean.And), local = topology_application(incidences.y,boolean.And);
  Theorem nodes = ear_final_incidence(sp,incidences.x,swaps,heads,e->interior);
  Theorem simple = ear_simple_tails(e,local.x);
  Theorem family = conjoin(cycle_face_family(e),cycle_faces_distinct(e,ab,ba,apart));
  Theorem output = conjoin(sp->after.valid,conjoin(sp->carrier,
      conjoin(nodes,conjoin(simple,conjoin(conjoin(edgeEq,distinct),family)))));
  Theorem result = fol_exists_intro(statement.y,sp->after.map,topology_matched(output,goal));
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  drawn_end(&scopes);
  return result;
}
