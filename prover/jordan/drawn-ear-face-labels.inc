typedef struct {
  PathCarrier path;
  Symbol problem, data, stored, labelMap, face, root, boundary, ear, oldTrace, outside, region, expanded, nextOutside;
  Symbol cutTrace, point[2], vertex[2], corner[2], originallyCut, piece[2], arcs, arc[2], children, child[2], support[2], loop[2];
  Theorem input, state, embedding, faceMember, oldClosed, rootIn, rootEq, boundarySimple, boundaryEq,
          boundaryIn, oldClosure, earArc, earTrace, ends, endsInBoundary, interior;
  Theorem cornerFacts[2], cornerApart, cutFacts, cutPartition, decomposition, arcTrace[2], arcEnds[2],
          noTail[2], actualChildren, childPartition, childClosure[2], childRoots[2], otherRoots, outsideEq;
} EarLabels;

static Symbol path_component_at(Symbol p, Symbol u) {
  return term(require_path_component(topology_state),p,u);
}

static void ear_label_input(EarLabels *e, Symbol problem, Symbol path, Theorem input) {
  DefinitionState *s = topology_state;
  e->input = input;
  e->problem = problem;
  e->data = fst(problem);
  e->stored = snd(problem);
  e->labelMap = snd(e->stored);
  Symbol fixed = fst(e->data), graph = fst(fixed), kept = snd(e->data), embedding = snd(fixed);
  Symbol v = fst(graph), edges = unary(require_drawn_path_edges(s),path);
  Theorem info = logic_and_right(input), tail = logic_and_right(info);
  e->embedding = logic_and_left(info);
  e->state = logic_and_left(tail);
  Theorem ear = fol_rewrite(logic_and_right(tail),topology_opened(require_drawn_ear(s),pair(graph,kept),path));
  Theorem pathProof = logic_and_left(ear);
  e->path = (PathCarrier){pair(graph,path),drawn_dart_set(v,edges),edges,v,path_index_view(pair(graph,path),pathProof),pathProof};
  const DrawnPath *p = &e->path.path;
  e->vertex[0] = at(p->seq,boolean.False);
  e->vertex[1] = at(p->seq,step_index(p->n));
  Symbol positions = fst(embedding);
  for (unsigned k = 0; k < 2; ++k)
    e->point[k] = at(positions,e->vertex[k]);
  Symbol trace = require_drawn_edge_trace_union(s), pathTrace = require_drawn_path_trace(s);
  e->oldTrace = term(trace,embedding,kept);
  e->outside = outside(e->oldTrace);
  e->cutTrace = term(pathTrace,embedding,path);
  e->expanded = term(trace,embedding,set_union2(kept,edges));
  e->nextOutside = outside(e->expanded);
}

static void ear_label_select(EarLabels *e) {
  Symbol path = snd(e->path.input);
  Theorem old = topology_implication("drawn-ear-selected-face",e->problem,path,e->input);
  e->oldClosed = logic_and_left(old);
  Theorem chosen = logic_and_right(old);
  Symbol witness = fol_witness(get_thm(chosen)->y,true), rest = snd(witness), pairOfCurves = snd(rest);
  e->face = fst(witness);
  e->root = fst(rest);
  e->boundary = fst(pairOfCurves);
  e->ear = snd(pairOfCurves);
  e->region = at(e->labelMap,e->face);
  Theorem records = fol_exists_eliminate(chosen), selected = logic_and_left(records), tail = logic_and_right(records);
  e->faceMember = logic_and_left(selected);
  Theorem rootProps = logic_and_right(logic_and_right(selected));
  e->rootIn = logic_and_left(rootProps);
  e->rootEq = logic_and_right(rootProps);
  Theorem boundary = logic_and_left(tail), curve = logic_and_right(tail);
  e->boundarySimple = logic_and_left(boundary);
  e->boundaryEq = logic_and_left(logic_and_right(boundary));
  e->boundaryIn = logic_and_left(logic_and_right(logic_and_right(boundary)));
  e->oldClosure = logic_and_right(logic_and_right(logic_and_right(boundary)));
  e->earArc = logic_and_left(curve);
  e->earTrace = logic_and_left(logic_and_right(curve));
  Theorem endpoints = logic_and_right(logic_and_right(curve));
  e->ends = logic_and_left(endpoints);
  e->endsInBoundary = logic_and_left(logic_and_right(endpoints));
  e->interior = logic_and_right(logic_and_right(endpoints));
}

static void ear_label_arrivals(EarLabels *e) {
  const DrawnPath *p = &e->path.path;
  Symbol g = get_thm(e->input)->x, zero = boolean.False, last = step_index(p->n), j = image(e->boundary);
  Theorem zeroIn = topology_natural_zero_successor(p->indices,p->indexNatural);
  Theorem lastIn = topology_ordinal_self_successor_member(p->indices,g);
  Theorem ordinal = logic_eq_symmetry(topology_walk_next_as_successor(p->n,p->natural));
  lastIn = rewrite(lastIn,topology_guarded_argument(sets.In,ordinal,p->vertices,false));
  Theorem bounds[] = {zeroIn,lastIn};
  Theorem belongs[] = {logic_and_left(e->endsInBoundary),logic_and_right(e->endsInBoundary)};
  Symbol ix[] = {zero,last};
  for (unsigned k = 0; k < 2; ++k) {
    Theorem typed = guarded_all_at(p->vertexFacts,ix[k],bounds[k]);
    Theorem point = replace_set(e->point[k],topology_matched(belongs[k],set_in(e->point[k],j)),e->boundaryEq);
    Theorem params = conjoin(e->embedding,conjoin(e->state,conjoin(e->faceMember,conjoin(typed,point))));
    Theorem result = topology_implication("drawn-face-vertex-corner",e->problem,pair(e->face,e->vertex[k]),params);
    e->corner[k] = fol_witness(get_thm(result)->y,true);
    e->cornerFacts[k] = fol_exists_eliminate(result);
  }
  Symbol test = eq_value(e->corner[0],e->corner[1]), h = both(g,test);
  Theorem equality = fol_object_congruence(logic_and_right(logic_assume(h)),snd(context.Bvar0));
  Theorem at0 = logic_eq_symmetry(logic_weaken(h,logic_and_right(e->cornerFacts[0])));
  Theorem at1 = logic_weaken(h,logic_and_right(e->cornerFacts[1]));
  Theorem contradiction = topology_equal_chain(at0,topology_equal_chain(equality,at1));
  e->cornerApart = topology_negate_after_contradiction(refute(contradiction,logic_weaken(h,two_path_ends_differ(&e->path,g))));
}

static void ear_label_cut(EarLabels *e) {
  DefinitionState *s = topology_state;
  Symbol corners = pair(e->corner[0],e->corner[1]), data = pair(e->face,corners);
  Theorem atPoints = conjoin(logic_and_left(e->cornerFacts[0]),conjoin(logic_and_left(e->cornerFacts[1]),e->cornerApart));
  Theorem given = conjoin(e->embedding,conjoin(e->state,conjoin(e->faceMember,atPoints)));
  Theorem result = topology_implication("drawn-face-ordered-cut-pieces",e->problem,data,given);
  Symbol witness = fol_witness(get_thm(result)->y,true), arcs = snd(witness);
  e->originallyCut = fst(witness);
  e->arcs = arcs;
  e->arc[0] = fst(arcs);
  e->arc[1] = snd(arcs);
  Theorem pieces = fol_exists_eliminate(result), tail = logic_and_right(pieces);
  e->cutFacts = conjoin(logic_and_left(pieces),logic_and_left(tail));
  tail = logic_and_right(tail);
  e->cutPartition = logic_and_left(tail);
  Theorem info = logic_and_right(tail);
  e->decomposition = logic_and_left(info);
  Theorem material = logic_and_right(info), each[] = {logic_and_left(material),logic_and_right(material)};
  Symbol oldCarrier = fst(fst(e->stored));
  for (unsigned k = 0; k < 2; ++k) {
    e->piece[k] = map_orbit(oldCarrier,e->originallyCut,e->corner[1-k]);
    e->arcTrace[k] = logic_and_left(each[k]);
    Theorem remainder = logic_and_right(each[k]), ends = logic_and_left(remainder);
    Symbol op = require_graph_apply(s), positions = fst(snd(fst(e->data)));
    Theorem from = topology_guarded_argument(op,logic_and_right(e->cornerFacts[k]),positions,true);
    Theorem to = topology_guarded_argument(op,logic_and_right(e->cornerFacts[1-k]),positions,true);
    e->arcEnds[k] = conjoin(topology_equal_chain(logic_and_left(ends),from),topology_equal_chain(logic_and_right(ends),to));
    Theorem gap = logic_and_right(remainder), equality = logic_and_right(e->cornerFacts[1-k]);
    Symbol x = context.Bvar0, expected = quant_all_implies(set_in(x,ctx_lift(e->piece[k])),neg(eq_value(fst(x),ctx_lift(e->vertex[1-k]))));
    Symbol z = fol_witness(expected,false), h = both(get_thm(gap)->x,set_in(z,e->piece[k]));
    Theorem away = guarded_all_at(gap,z,logic_and_right(logic_assume(h)));
    Theorem target = fol_object_congruence(logic_weaken(h,equality),neg(eq_value(ctx_lift(fst(z)),context.Bvar0)));
    e->noTail[k] = fol_all_intro(expected,logic_curry(rewrite(away,target)));
  }
}

static Theorem ear_label_contact_bound(const EarLabels *e, Symbol curve, Theorem boundaryBound, Theorem traceEq) {
  Symbol g = get_thm(boundaryBound)->x, J = image(e->boundary), trace = image(e->ear), actual = image(curve);
  Symbol a = at(e->ear,boolean.False), b = at(e->ear,boolean.True), ends = set_upair(a,b), T = set_intersect2(actual,trace);
  Symbol z = set_subset_witness(T,ends), h = both(g,set_in(z,T)), inEnds = set_in(z,ends);
  Theorem bothOn = fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(z,actual,trace));
  Theorem onJ = sub_at(z,actual,J,boundaryBound,logic_and_left(bothOn));
  Theorem onK = sub_at(z,J,e->oldTrace,e->boundaryIn,onJ);
  Symbol yes = both(h,inEnds), no = both(h,neg(inEnds));
  Theorem conditions = conjoin(logic_weaken(no,logic_and_right(bothOn)),logic_and_right(logic_assume(no)));
  Theorem inOpen = fol_rewrite_reverse(conditions,set_difference_membership(z,trace,ends));
  Theorem atOld = sub_at(z,set_difference(trace,ends),e->region,e->interior,inOpen);
  Symbol side = path_component_at(e->root,e->outside);
  Theorem inSide = replace_set(z,atOld,logic_eq_symmetry(logic_weaken(no,e->rootEq)));
  Theorem bound = logic_from_truth(no,topology_truth("path-component-subset",e->root,e->outside));
  Theorem outsideK = sub_at(z,side,e->outside,bound,inSide);
  Theorem off = logic_and_right(fol_rewrite(outsideK,topology_complement_member(z,e->oldTrace)));
  Theorem deny = logic_contradiction(logic_weaken(no,onK),off,inEnds);
  Theorem solved = logic_or_cases(logic_from_truth(h,proof_symm(bool_or_complement(inEnds))),logic_and_right(logic_assume(yes)),deny);
  Theorem subset = set_subset_intro(T,ends,logic_curry(solved));
  Symbol inter = require_intersection(topology_state);
  Theorem replace = topology_guarded_argument(inter,traceEq,actual,true);
  return rewrite(subset,topology_guarded_argument(sets.Subset,logic_eq_symmetry(replace),ends,false));
}

static Theorem ear_loop_curve(EarLabels *e, unsigned k, Theorem portionOfJ, Theorem supportEq) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(portionOfJ)->x, zero = boolean.False, one = boolean.True;
  Symbol a = e->arc[k], p = k ? e->ear : unary(require_reversed_curve(s),e->ear);
  Theorem law = fol_rewrite(e->decomposition,topology_opened(require_arc_decomposition(s),
      drawn_dart_trace(snd(fst(e->data)),e->face),e->arcs));
  Theorem originalArcs = logic_and_left(law), arc = k ? logic_and_right(originalArcs) : logic_and_left(originalArcs);
  Theorem earArc = k ? e->earArc : topology_implication("arc-reversed",e->ear,e->ear,e->earArc);
  Theorem imageEq = k ? eq_under(g,image(e->ear)) : logic_from_truth(g,topology_truth("reversed-image",e->ear,e->ear));
  Theorem bound = ear_label_contact_bound(e,a,portionOfJ,imageEq);
  Theorem earFirst = logic_and_left(e->ends), earLast = logic_and_right(e->ends);
  if (!k) {
    Theorem swapped = logic_from_truth(g,topology_truth("reversed-endpoints",e->ear,e->ear));
    earFirst = topology_equal_chain(logic_and_left(swapped),logic_and_right(e->ends));
    earLast = topology_equal_chain(logic_and_right(swapped),logic_and_left(e->ends));
  }
  Theorem aStart = logic_and_left(e->arcEnds[k]), aEnd = logic_and_right(e->arcEnds[k]);
  Theorem joins = topology_equal_chain(aEnd,logic_eq_symmetry(earFirst));
  Theorem closes = topology_equal_chain(aStart,logic_eq_symmetry(earLast));
  Theorem endsChange = logic_eq_congruence(boolean.Pair,topology_equal_chain(logic_and_left(e->ends),logic_eq_symmetry(k ? aEnd : aStart)),
      topology_equal_chain(logic_and_right(e->ends),logic_eq_symmetry(k ? aStart : aEnd)));
  Theorem endsEq = fol_object_congruence(endsChange,set_upair(fst(context.Bvar0),snd(context.Bvar0)));
  if (!k)
    endsEq = topology_equal_chain(endsEq,topology_exact_under(g,set_upair_commutative(at(a,zero),at(a,one))));
  Theorem touch = rewrite(bound,topology_guarded_argument(sets.Subset,endsEq,set_intersect2(image(a),image(p)),true));
  Theorem valid = topology_implication("arc-cycle",a,p,conjoin(conjoin(arc,earArc),conjoin(conjoin(joins,closes),touch)));
  e->loop[k] = term(require_concat_curve(s),a,p);
  Theorem traces = topology_implication("concat-image",a,p,joins);
  Theorem traceUnion = topology_guarded_argument(sets.Union2,imageEq,image(a),true);
  return conjoin(valid,topology_equal_chain(traces,topology_equal_chain(traceUnion,supportEq)));
}

static void ear_label_children(EarLabels *e) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(e->input)->x, embedding = snd(fst(e->data)), path = snd(e->path.input), J = image(e->boundary);
  Symbol p = e->ear, arcPair = e->arcs;
  Symbol a = at(p,boolean.False), b = at(p,boolean.True), trace = image(p), ends = set_upair(a,b), open = set_difference(trace,ends);
  Theorem old = logic_eq_symmetry(e->rootEq), close = fol_object_congruence(old,closure(context.Bvar0));
  Theorem move = topology_guarded_argument(sets.Union2,old,J,false);
  Theorem boundary = topology_equal_chain(logic_eq_symmetry(close),topology_equal_chain(e->oldClosure,move));
  Theorem endpoint[] = {logic_and_left(e->ends),logic_and_right(e->ends)};
  Theorem on[] = {logic_and_left(e->endsInBoundary),logic_and_right(e->endsInBoundary)};
  for (unsigned i = 0; i < 2; ++i)
    on[i] = rewrite(on[i],topology_guarded_argument(sets.In,logic_eq_symmetry(endpoint[i]),J,false));
  Theorem inSide = rewrite(e->interior,topology_guarded_argument(sets.Subset,old,open,true));
  Theorem dir = topology_truth("drawn-ear-trace-extension",pair(embedding,snd(e->data)),path);
  Theorem traceEq = topology_guarded_argument(sets.Union2,e->earTrace,e->oldTrace,true);
  Theorem replaced = topology_equal_chain(traceEq,logic_eq_symmetry(logic_from_truth(g,dir)));
  e->outsideEq = fol_object_congruence(replaced,outside(context.Bvar0));
  Theorem decomposition = rewrite(e->decomposition,topology_guarded_argument(require_arc_decomposition(s),logic_eq_symmetry(e->boundaryEq),arcPair,false));
  Theorem fromA = topology_equal_chain(logic_and_left(e->arcEnds[0]),logic_eq_symmetry(endpoint[0]));
  Theorem toA = topology_equal_chain(logic_and_right(e->arcEnds[0]),logic_eq_symmetry(endpoint[1]));
  Theorem supplied = conjoin(decomposition,conjoin(fromA,toA));
  Theorem base = conjoin(e->oldClosed,conjoin(e->rootIn,conjoin(e->boundarySimple,conjoin(e->boundaryIn,
      conjoin(boundary,conjoin(e->earArc,conjoin(conjoin(on[0],on[1]),inSide)))))));
  Symbol data = pair(pair(e->oldTrace,pair(e->boundary,p)),arcPair);
  Theorem selected = topology_implication("drawn-face-crosscut-with-boundary-arcs",data,e->root,conjoin(base,supplied));
  Symbol children = fol_witness(get_thm(selected)->y,true);
  e->children = children;
  e->child[0] = fst(children);
  e->child[1] = snd(children);
  Theorem result = fol_exists_eliminate(selected), more = logic_and_right(result);
  e->actualChildren = logic_and_left(result);
  Theorem boxes = logic_and_left(more), rest = logic_and_right(more), roots = logic_and_left(rest);
  e->childClosure[0] = logic_and_left(boxes);
  e->childClosure[1] = logic_and_right(boxes);
  e->childRoots[0] = logic_and_left(roots);
  e->childRoots[1] = logic_and_right(roots);
  e->otherRoots = logic_and_right(rest);
  Symbol key = context.Bvar0, two = require_two_plane_components(s);
  Theorem differences = fol_object_congruence(logic_eq_congruence(boolean.Pair,e->rootEq,e->earTrace),set_difference(fst(key),snd(key)));
  e->childPartition = rewrite(e->actualChildren,topology_guarded_argument(two,differences,children,false));
}

static Theorem ear_label_roots(const EarLabels *e, unsigned k, Symbol all) {
  Symbol g = get_thm(e->input)->x, point = fol_witness(all,false), ambient = e->nextOutside;
  ThmBody detail = topology_application(get_thm(fol_evaluate(point,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,detail.x);
  Theorem member = logic_and_right(logic_assume(h));
  Theorem actual = guarded_all_at(e->childRoots[k],point,member);
  Theorem move = topology_guarded_argument(require_path_component(topology_state),logic_weaken(h,e->outsideEq),point,true);
  Theorem value = topology_equal_chain(logic_eq_symmetry(move),actual);
  Symbol component = path_component_at(point,ambient);
  Theorem typed = replace_set(point,member,logic_eq_symmetry(value));
  Theorem subset = logic_from_truth(h,topology_truth("path-component-subset",point,ambient));
  Theorem known = sub_at(point,component,ambient,subset,typed);
  Theorem result = topology_matched(conjoin(known,value),detail.y);
  return fol_all_intro(all,logic_curry(result));
}

static void ear_label_curves(EarLabels *e, Theorem loop[2]) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(e->input)->x, embedding = snd(fst(e->data));
  Symbol old = drawn_dart_trace(embedding,e->face);
  Symbol d = e->arcs;
  Theorem arcs = fol_rewrite(e->decomposition,topology_opened(require_arc_decomposition(s),old,d));
  Theorem jUnion = topology_equal_chain(logic_and_left(logic_and_right(logic_and_right(arcs))),logic_eq_symmetry(e->boundaryEq));
  Theorem directions = topology_implication("drawn-path-direction-supports",e->path.input,embedding,e->path.pathProof);
  Theorem traceDir = logic_and_right(directions), directionEq[] = {logic_and_right(traceDir),logic_and_left(traceDir)};
  for (unsigned k = 0; k < 2; ++k) {
    Symbol support = e->piece[k], direction = path_direction_set(&e->path.path,k == 0);
    e->support[k] = set_union2(support,direction);
    Theorem named = logic_from_truth(g,topology_truth("drawn-dart-trace-union",embedding,pair(support,direction)));
    Theorem earEq = topology_equal_chain(directionEq[k],logic_eq_symmetry(e->earTrace));
    Theorem reverse = logic_eq_congruence(boolean.Pair,logic_eq_symmetry(e->arcTrace[k]),earEq);
    Symbol key = context.Bvar0;
    Theorem lift = fol_object_congruence(reverse,set_union2(fst(key),snd(key)));
    Theorem supportEq = topology_equal_chain(named,lift);
    Symbol c = e->arc[k], other = e->arc[1-k], body = image(c), otherIm = image(other);
    Theorem bound = logic_from_truth(g,proof_equation(set_union_inclusion(k ? otherIm : body,k ? body : otherIm,k != 0)));
    bound = rewrite(bound,topology_guarded_argument(sets.Subset,jUnion,body,true));
    loop[k] = ear_loop_curve(e,k,bound,logic_eq_symmetry(supportEq));
    e->childClosure[k] = topology_equal_chain(e->childClosure[k],
        topology_guarded_argument(sets.Union2,logic_eq_symmetry(supportEq),e->child[k],true));
  }
}

static Theorem drawn_ear_face_labels(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"drawn-ear-selected-face","drawn-face-vertex-corner","drawn-face-ordered-cut-pieces",
    "drawn-face-crosscut-with-boundary-arcs","drawn-ear-trace-extension","drawn-path-direction-supports","drawn-dart-trace-union",
    "arc-cycle","concat-image","arc-reversed","reversed-image","reversed-endpoints","path-component-subset"};
  for (unsigned i = 0; i < sizeof names / sizeof *names; ++i)
    require_topology_theorem(s,jordan_challenge(names[i]));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator operators[] = {{require_drawn_darts(s),0,2},{require_drawn_path_edges(s),0,1},{require_drawn_face_walk_state(s),0,2},
    {require_finite_graph(s),0,1},{require_drawn_ear(s),0,2},{require_finite_orbit(s),0,2},{require_orbit_family(s),0,2},
    {require_permutation_on(s),0,2},{require_permutation_successor_swap(s),0,2},{require_simple_closed_curve(s),0,1},
    {require_drawn_edge_trace_union(s),0,2},{require_drawn_dart_trace_union(s),0,2},{require_path_component(s),0,2},
    {require_arc_decomposition(s),0,2},{require_two_plane_components(s),0,2},{require_plane_closed(s),0,1},{require_plane_open(s),0,1},
    {require_plane_connected(s),0,1},{require_plane_closure(s),0,1},{require_plane_complement(s),0,1},{require_concat_curve(s),0,2},
    {require_intersection(s),0,2},{sets.Disjoint,0,2},{sets.Image,2,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-ear-face-labels");
  Symbol g = statement.x;
  EarLabels e = {0};
  ear_label_input(&e,X,Y,logic_assume(g));
  ear_label_select(&e);
  ear_label_arrivals(&e);
  ear_label_cut(&e);
  ear_label_children(&e);
  Theorem loops[2];
  ear_label_curves(&e,loops);
  Symbol cut = pair(pair(e.corner[0],e.corner[1]),e.originallyCut), children = e.children;
  Symbol witness = pair(e.face,pair(cut,pair(children,pair(e.ear,e.arcs))));
  Symbol goal = get_thm(fol_evaluate(witness,fol_body(statement.y,true)))->f, tail = goal;
  for (unsigned i = 0; i < 6; ++i) tail = topology_application(tail,boolean.And).y;
  ThmBody end = topology_application(tail,boolean.And), geometry = topology_application(end.x,boolean.And);
  Symbol goals[] = {geometry.x,geometry.y};
  Symbol old = path_component_at(e.root,e.outside);
  Theorem labelled[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol all = topology_application(topology_application(goals[k],boolean.And).y,boolean.And).x;
    Theorem roots = ear_label_roots(&e,k,all);
    labelled[k] = conjoin(e.childClosure[k],conjoin(roots,loops[k]));
  }
  Theorem unchanged = transport_unchanged_roots(end.y,e.region,e.outside,old,e.outsideEq,e.rootEq,e.otherRoots);
  Symbol actualEnds = set_upair(at(e.ear,boolean.False),at(e.ear,boolean.True)), expectedEnds = set_upair(e.point[0],e.point[1]);
  Symbol x = context.Bvar0;
  Theorem ends = fol_object_congruence(logic_eq_congruence(boolean.Pair,logic_and_left(e.ends),logic_and_right(e.ends)),dart_edge(x));
  Theorem support = fol_object_congruence(logic_eq_congruence(boolean.Pair,e.earTrace,ends),set_difference(fst(x),snd(x)));
  Theorem move = topology_guarded_argument(sets.Subset,topology_matched(support,eq_value(set_difference(image(e.ear),actualEnds),
      set_difference(e.cutTrace,expectedEnds))),e.region,false);
  Theorem selection = conjoin(e.faceMember,rewrite(e.interior,move));
  Theorem arrivals = conjoin(logic_and_left(e.cornerFacts[0]),conjoin(logic_and_left(e.cornerFacts[1]),conjoin(e.cornerApart,
      conjoin(logic_and_right(e.cornerFacts[0]),logic_and_right(e.cornerFacts[1])))));
  Theorem partition = conjoin(logic_and_left(e.cutPartition),conjoin(logic_and_right(e.cutPartition),conjoin(e.noTail[0],e.noTail[1])));
  Theorem curves = conjoin(e.earArc,conjoin(e.earTrace,conjoin(e.decomposition,conjoin(e.arcTrace[0],e.arcTrace[1]))));
  Theorem result = conjoin(selection,conjoin(arrivals,conjoin(e.cutFacts,conjoin(partition,conjoin(curves,
      conjoin(e.childPartition,conjoin(conjoin(labelled[0],labelled[1]),unchanged)))))));
  result = fol_exists_intro(statement.y,witness,topology_matched(result,goal));
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  drawn_end(&scopes);
  return result;
}
