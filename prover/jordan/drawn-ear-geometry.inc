/* Select the old face by an interior point of the actual ear. This never
 * identifies oriented faces by their geometric boundary sets. */
static Symbol outside(Symbol a) { return unary(require_plane_complement(topology_state),a); }
static Symbol closure(Symbol a) { return unary(require_plane_closure(topology_state),a); }
static Theorem edge_subset_vertices(const Drawing *d, Symbol e, Theorem member) {
  Symbol simple = require_simple_graph(topology_state), valid = require_graph_edge_on(topology_state);
  Symbol g = get_thm(member)->x;
  Theorem simpleFact = logic_weaken(g,d->simple);
  Theorem all = fol_rewrite(simpleFact,topology_opened(simple,d->graph,d->graph));
  Theorem anEdge = fol_apply_bounded(fol_all_eliminate(all,e),member,NULL);
  Theorem exists = fol_rewrite(anEdge,topology_opened(valid,e,d->vertices));
  Symbol w = fol_witness(get_thm(exists)->y,true), u = fst(w), v = snd(w);
  Theorem facts = fol_exists_eliminate(exists);
  Theorem upper = apply(logic_and_left(facts),set_upair_subset(u,v,d->vertices));
  Theorem eq = logic_eq_symmetry(logic_and_right(logic_and_right(facts)));
  return topology_matched(rewrite(upper,topology_guarded_argument(sets.Subset,eq,d->vertices,false)),set_subset(e,d->vertices));
}
static Theorem graph_contact_vertex(const Drawing *d, Symbol q, Symbol e, Symbol b,
    Theorem eIn, Theorem bIn, Theorem distinct, Theorem onE, Theorem onB, Symbol *vertex) {
  Symbol g = get_thm(eIn)->x, meet = set_intersect2(e,b), imE = image(at(d->arcs,e)), imB = image(at(d->arcs,b));
  Theorem bound = fol_apply_bounded(fol_all_eliminate(logic_weaken(g,d->edgeContacts),pair(e,b)),
                                  conjoin(conjoin(eIn,bIn),distinct),NULL);
  Symbol restriction = term(require_graph_restrict(topology_state),d->positions,meet);
  Symbol posRange = unary(require_function_image(topology_state),restriction);
  Theorem common = fol_rewrite_reverse(conjoin(onE,onB),set_intersection_membership(q,imE,imB));
  Theorem member = sub_at(q,set_intersect2(imE,imB),posRange,bound,common);
  Symbol r = set_subset_witness(meet,d->vertices), h = both(g,set_in(r,meet));
  Theorem inE = logic_and_left(fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(r,e,b)));
  Theorem rIn = sub_at(r,e,d->vertices,edge_subset_vertices(d,e,eIn),inE);
  Theorem subset = set_subset_intro(meet,d->vertices,logic_curry(rIn));
  Theorem ranged = replace_set(q,member,position_range(d,meet,subset));
  Theorem ex = fol_rewrite(ranged,set_image_membership(q,meet,at(ctx_lift(d->positions),context.Bvar0)));
  *vertex = fol_witness(get_thm(ex)->y,true);
  return fol_exists_eliminate(ex);
}
static Theorem trace_family_compact(const Drawing *d, Symbol retained, Theorem finiteVertices, Theorem incl) {
  Symbol g = get_thm(finiteVertices)->x, traceOp = require_drawn_edge_trace_union(topology_state);
  Theorem definition = topology_opened(traceOp,d->embedding,retained);
  ThmBody def = topology_application(get_thm(definition)->f,sets.Iunion);
  Symbol powerset = set_powerset(d->vertices);
  Symbol e = set_subset_witness(retained,powerset), h = both(g,set_in(e,retained));
  Theorem inEdges = sub_at(e,retained,d->edges,incl,logic_and_right(logic_assume(h)));
  Theorem eBound = edge_subset_vertices(d,e,inEdges);
  Theorem belongs = fol_rewrite(eBound,set_powerset_membership(e,d->vertices));
  Theorem subset = set_subset_intro(retained,powerset,logic_curry(belongs));
  Theorem finitePow = apply(finiteVertices,topology_cardinal_truth("finite-powerset",d->vertices,d->vertices));
  Theorem finite = apply(conjoin(finitePow,subset),topology_cardinal_truth("finite-subset",retained,powerset));
  Symbol family = set_image(retained,def.y);
  Theorem finiteFamily = apply(finite,topology_cardinal_truth("finite-image",retained,def.y));
  Theorem rule = topology_truth("compact-finite-union",family,family);
  ThmBody statement = topology_application(get_thm(rule)->f,boolean.Impl);
  Symbol all = topology_application(statement.x,boolean.And).y, w = fol_witness(all,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  h = both(g,row.x);
  Theorem ex = fol_rewrite(logic_and_right(logic_assume(h)),set_image_membership(w,retained,def.y));
  e = fol_witness(get_thm(ex)->y,true);
  Theorem index = fol_exists_eliminate(ex), inE = sub_at(e,retained,d->edges,incl,logic_and_left(index));
  Theorem facts = fol_apply_bounded(fol_all_eliminate(logic_weaken(h,d->edgeArcs),e),inE,NULL);
  Symbol f = at(d->arcs,e);
  Theorem compact = topology_implication("arc-compact",f,f,logic_and_left(facts));
  compact = rewrite(compact,fol_predicate_congruence(logic_eq_symmetry(logic_and_right(index)),unary(require_plane_compact(topology_state),context.Bvar0)));
  Theorem every = fol_all_intro(all,logic_curry(topology_matched(compact,row.y)));
  Theorem allCompact = topology_implication("compact-finite-union",family,family,conjoin(finiteFamily,every));
  Theorem unionEq = topology_chain(set_bigunion_image(retained,def.y),proof_symm(definition));
  return fol_rewrite(allCompact,proof_diagonal_congruence(require_plane_compact(topology_state),unionEq));
}
static Theorem vertex_on_trace(const Drawing *d, Symbol kept, Symbol v, Theorem oldVertex, Theorem keptSubset) {
  Symbol g = get_thm(oldVertex)->x, p = at(d->positions,v);
  Theorem choices = fol_rewrite(oldVertex,set_bigunion_membership(v,kept));
  Symbol e = fol_witness(get_thm(choices)->y,true);
  Theorem index = fol_exists_eliminate(choices), inK = logic_and_left(index), vIn = logic_and_right(index);
  Theorem eIn = sub_at(e,kept,d->edges,keptSubset,inK);
  Theorem assets = fol_apply_bounded(fol_all_eliminate(logic_weaken(g,d->edgeArcs),e),eIn,NULL);
  Theorem range = position_range(d,e,edge_subset_vertices(d,e,eIn));
  Symbol body = at(ctx_lift(d->positions),context.Bvar0), f = at(d->arcs,e);
  Theorem definition = set_image_membership(p,e,body);
  Theorem onPos = fol_exists_intro(get_thm(definition)->f,v,conjoin(vIn,eq_under(g,p)));
  onPos = fol_rewrite_reverse(onPos,definition);
  Theorem inEnds = replace_set(p,onPos,logic_eq_symmetry(topology_equal_chain(logic_and_right(assets),range)));
  const Symbol points[] = {at(f,boolean.False),at(f,boolean.True)};
  Theorem cases = fol_rewrite(inEnds,set_upair_membership(p,points[0],points[1]));
  Theorem endpointFacts = logic_from_truth(g,topology_truth("curve-endpoints",f,f)), possible[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol h = both(g,eq_value(p,points[i]));
    Theorem endPoint = i ? logic_and_right(endpointFacts) : logic_and_left(endpointFacts);
    possible[i] = rewrite(logic_weaken(h,endPoint),topology_guarded_argument(sets.In,
        logic_eq_symmetry(logic_and_right(logic_assume(h))),image(f),false));
  }
  Theorem onF = logic_or_cases(cases,possible[0],possible[1]);
  Theorem trace = topology_opened(require_drawn_edge_trace_union(topology_state),d->embedding,kept);
  Symbol traceBody = topology_application(get_thm(trace)->f,sets.Iunion).y;
  Theorem intro = set_iunion_membership(p,kept,traceBody);
  Theorem intoUnion = fol_exists_intro(get_thm(intro)->f,e,conjoin(inK,onF));
  intoUnion = fol_rewrite_reverse(intoUnion,intro);
  return fol_rewrite_reverse(intoUnion,proof_congruence(sets.In,proof_refl(p),trace));
}

/* A listed vertex of the ear that is already an old vertex is an endpoint. */
static Theorem ear_index_endpoint(Symbol n, Symbol i, Theorem inIndices,
                                  Theorem natural, Theorem internalFresh, Theorem oldVertex) {
  Symbol g = get_thm(inIndices)->x, last = step_index(n), first = boolean.False;
  Theorem fixed = topology_walk_next_as_successor(n,natural);
  Theorem index = replace_set(i,inIndices,logic_eq_symmetry(fol_object_congruence(fixed,succ_index(context.Bvar0))));
  Theorem cases = fol_rewrite(index,topology_exact_truth(topology_walk_set_truth("successor-membership",last,i)));
  Symbol goal = term(boolean.Or,eq_value(i,first),eq_value(i,last));
  Symbol h = both(g,set_in(i,last)), test = eq_value(i,first), k = both(h,neg(test));
  Theorem neq = logic_and_right(logic_assume(k));
  Theorem absent = fol_apply_bounded(fol_all_eliminate(logic_weaken(k,internalFresh),i),
                                   conjoin(logic_extract(k,set_in(i,last)),neq),NULL);
  Theorem contradiction = logic_contradiction(logic_weaken(k,oldVertex),absent,goal);
  Theorem testCases = logic_from_truth(h,proof_symm(bool_or_complement(test)));
  Theorem onFirst = logic_or_intro(logic_and_right(logic_assume(both(h,test))),eq_value(i,last),false);
  Theorem before = logic_or_cases(testCases,onFirst,contradiction);
  Theorem onLast = logic_or_intro(logic_and_right(logic_assume(both(g,eq_value(i,last)))),test,true);
  return logic_or_cases(cases,before,onLast);
}

typedef struct {
  Symbol kept, path, n, seq, arc, oldTrace, openTrace, ends;
  Theorem keptSubset, natural, earEdgeFacts, newInside, edgesApart, arcProof, imageEq, positions;
} EarGeometry;

static Theorem point_at_ear_end(const Drawing *d, const EarGeometry *e, Symbol q, Symbol i,
                               Theorem index, Theorem oldVertex, Theorem equation) {
  Symbol g = get_thm(index)->x, zero = boolean.False, last = step_index(e->n);
  Symbol a = at(e->arc,zero), b = at(e->arc,boolean.True), vertices = e->seq;
  Theorem cases = ear_index_endpoint(e->n,i,index,logic_weaken(g,e->natural),e->newInside,oldVertex);
  const Symbol indices[] = {zero,last};
  Theorem atBoth[2];
  for (unsigned j = 0; j < 2; ++j) {
    Symbol h = both(g,eq_value(i,indices[j]));
    Theorem same = topology_guarded_argument(require_graph_apply(topology_state),logic_and_right(logic_assume(h)),vertices,true);
    same = topology_guarded_argument(require_graph_apply(topology_state),same,d->positions,true);
    Theorem eq = topology_equal_chain(logic_weaken(h,equation),same);
    Theorem ends = logic_weaken(h,j ? logic_and_right(e->positions) : logic_and_left(e->positions));
    eq = topology_equal_chain(eq,logic_eq_symmetry(ends));
    atBoth[j] = subarc_pair_member(q,a,b,eq,j != 0);
  }
  return logic_or_cases(cases,atBoth[0],atBoth[1]);
}
static Theorem ear_open_outside(const Drawing *d, const EarGeometry *e) {
  Symbol g = get_thm(e->arcProof)->x, old = e->oldTrace, ext = outside(old), ear = e->arc;
  Symbol cutTrace = image(ear), q = set_subset_witness(e->openTrace,ext), h = both(g,set_in(q,e->openTrace));
  Theorem openPoint = fol_rewrite(logic_and_right(logic_assume(h)),set_difference_membership(q,cutTrace,e->ends));
  Theorem onEar = logic_and_left(openPoint), notEnd = logic_and_right(openPoint);
  Theorem compact = topology_implication("arc-compact",ear,ear,logic_weaken(h,e->arcProof));
  Theorem cSub = logic_and_left(fol_rewrite(compact,topology_opened(require_plane_compact(topology_state),cutTrace,cutTrace)));
  Theorem typed = sub_at(q,cutTrace,require_complex_set(topology_state),cSub,onEar);
  Symbol k = both(h,set_in(q,old));
  Theorem defOld = topology_opened(require_drawn_edge_trace_union(topology_state),d->embedding,e->kept);
  Symbol oldBody = topology_application(get_thm(defOld)->f,sets.Iunion).y;
  Theorem oldMember = fol_rewrite(logic_and_right(logic_assume(k)),proof_congruence(sets.In,proof_refl(q),defOld));
  Theorem oldChoice = fol_rewrite(oldMember,set_iunion_membership(q,e->kept,oldBody));
  Symbol firstEdge = fol_witness(get_thm(oldChoice)->y,true);
  Theorem first = fol_exists_eliminate(oldChoice), kept = logic_and_left(first);
  Theorem onE = logic_and_right(first), firstIn = sub_at(firstEdge,e->kept,d->edges,e->keptSubset,kept);

  Symbol path = e->path, stepSet = succ_index(e->n), vertexSet = succ_index(stepSet), seq = e->seq;
  Theorem pathDef = topology_opened(require_drawn_path_trace(topology_state),d->embedding,path);
  Symbol traceBody = topology_application(get_thm(pathDef)->f,sets.Iunion).y;
  Theorem pathMember = replace_set(q,logic_weaken(k,onEar),logic_weaken(k,e->imageEq));
  pathMember = fol_rewrite(pathMember,proof_congruence(sets.In,proof_refl(q),pathDef));
  Theorem seed = fol_rewrite(pathMember,set_iunion_membership(q,stepSet,traceBody));
  Symbol i = fol_witness(get_thm(seed)->y,true), j = step_index(i), u = at(seq,i), v = at(seq,j), lastEdge = set_upair(u,v);
  Theorem row = fol_exists_eliminate(seed);
  Theorem inI = topology_matched(logic_and_left(row),set_in(i,stepSet));
  Theorem onB = topology_matched(logic_and_right(row),set_in(q,image(at(d->arcs,lastEdge))));
  Theorem edgeIn = fol_apply_bounded(fol_all_eliminate(logic_weaken(k,e->earEdgeFacts),i),inI,NULL);
  Symbol added = unary(require_drawn_path_edges(topology_state),path);
  Theorem addedDef = topology_opened(require_drawn_path_edges(topology_state),path,path);
  Symbol edgeBody = topology_application(get_thm(addedDef)->f,sets.Image).y;
  Theorem imageMem = set_image_membership(lastEdge,stepSet,edgeBody);
  Theorem inAdded = fol_rewrite_reverse(fol_exists_intro(get_thm(imageMem)->f,i,conjoin(inI,eq_under(k,lastEdge))),imageMem);
  inAdded = fol_rewrite_reverse(inAdded,proof_congruence(sets.In,proof_refl(lastEdge),addedDef));
  Theorem notAdded = set_disjoint_member(e->kept,added,firstEdge,logic_weaken(k,e->edgesApart),kept);
  Symbol bad = both(k,eq_value(firstEdge,lastEdge));
  Theorem atFirst = rewrite(logic_weaken(bad,inAdded),topology_guarded_argument(sets.In,
                      logic_eq_symmetry(logic_and_right(logic_assume(bad))),added,false));
  Theorem unequal = topology_negate_after_contradiction(refute(atFirst,logic_weaken(bad,notAdded)));
  Symbol vertex;
  Theorem contact = graph_contact_vertex(d,q,firstEdge,lastEdge,firstIn,edgeIn,unequal,onE,onB,&vertex);
  Theorem meet = fol_rewrite(logic_and_left(contact),set_intersection_membership(vertex,firstEdge,lastEdge));
  Symbol active = set_bigunion(e->kept);
  Theorem entry = set_bigunion_membership(vertex,e->kept);
  Theorem onOld = fol_exists_intro(get_thm(entry)->f,firstEdge,conjoin(kept,logic_and_left(meet)));
  onOld = fol_rewrite_reverse(onOld,entry);
  Theorem candidates = fol_rewrite(logic_and_right(meet),set_upair_membership(vertex,u,v));
  Theorem indicesNat = topology_walk_set_apply("nat-successor",e->n,e->n,logic_weaken(k,e->natural));
  Theorem entryIndices[2];
  topology_finite_index_bounds(stepSet,i,indicesNat,inI,&entryIndices[0],&entryIndices[1]);
  const Symbol ix[] = {i,j}, vv[] = {u,v};
  Theorem branches[2];
  for (unsigned t = 0; t < 2; ++t) {
    Symbol local = both(k,eq_value(vertex,vv[t]));
    Theorem vertexEq = logic_and_right(logic_assume(local));
    Theorem oldVertex = rewrite(logic_weaken(local,onOld),topology_guarded_argument(sets.In,vertexEq,active,false));
    Theorem pointEq = topology_equal_chain(logic_weaken(local,logic_and_right(contact)),
                           topology_guarded_argument(require_graph_apply(topology_state),vertexEq,d->positions,true));
    Theorem index = topology_matched(logic_weaken(local,entryIndices[t]),set_in(ix[t],vertexSet));
    branches[t] = point_at_ear_end(d,e,q,ix[t],index,oldVertex,pointEq);
  }
  Theorem endpoint = logic_or_cases(candidates,branches[0],branches[1]);
  Theorem off = topology_negate_after_contradiction(refute(endpoint,logic_weaken(k,notEnd)));
  Theorem member = fol_rewrite_reverse(conjoin(typed,off),topology_complement_member(q,old));
  return set_subset_intro(e->openTrace,ext,logic_curry(member));
}

static Theorem orbit_subset_darts(Symbol d, Symbol f, Symbol face, Theorem member) {
  Symbol g = get_thm(member)->x, op = require_orbit_family(topology_state);
  Theorem def = topology_opened(op,d,f);
  Symbol body = topology_application(get_thm(def)->f,sets.Image).y;
  Theorem raw = fol_rewrite(member,proof_congruence(sets.In,proof_refl(face),def));
  Theorem exists = fol_rewrite(raw,set_image_membership(face,d,body));
  Symbol root = fol_witness(get_thm(exists)->y,true);
  Theorem origin = fol_exists_eliminate(exists);
  Symbol orbit = require_finite_orbit(topology_state), space = pair(d,f), orbitSet = term(orbit,space,root);
  Theorem eq = topology_matched(logic_and_right(origin),eq_value(face,orbitSet));
  Theorem open = topology_opened(orbit,space,root);
  ThmBody select = topology_application(get_thm(open)->f,require_select(topology_state));
  Theorem subset = logic_from_truth(g,set_select_subset(select.x,select.y));
  Theorem change = topology_guarded_argument(sets.Subset,logic_eq_symmetry(eq),d,false);
  subset = fol_rewrite_reverse(subset,proof_congruence(sets.Subset,open,proof_refl(d)));
  return rewrite(subset,change);
}
static Theorem face_boundary_in_old(const Drawing *d, Symbol kept, Symbol map, Symbol face,
                                    Theorem dartEq, Theorem faceMember) {
  Symbol g = get_thm(faceMember)->x, carrier = fst(map), next = snd(snd(snd(map)));
  Symbol traceOp = require_drawn_dart_trace_union(topology_state), edgeOp = require_drawn_edge_trace_union(topology_state);
  Symbol boundary = term(traceOp,d->embedding,face), old = term(edgeOp,d->embedding,kept);
  Symbol q = set_subset_witness(boundary,old), h = both(g,set_in(q,boundary));
  Theorem definition = topology_opened(traceOp,d->embedding,face);
  Symbol body = topology_application(get_thm(definition)->f,sets.Iunion).y;
  Theorem atPoint = fol_rewrite(logic_and_right(logic_assume(h)),proof_congruence(sets.In,proof_refl(q),definition));
  Theorem choices = fol_rewrite(atPoint,set_iunion_membership(q,face,body));
  Symbol dart = fol_witness(get_thm(choices)->y,true), e = set_upair(fst(dart),snd(dart));
  Theorem occurrence = fol_exists_eliminate(choices), inFace = logic_and_left(occurrence);
  Theorem darts = orbit_subset_darts(carrier,next,face,faceMember);
  Theorem live = sub_at(dart,face,carrier,darts,inFace);
  Theorem same = replace_set(dart,live,logic_weaken(h,dartEq));
  Theorem dartDef = topology_opened(require_drawn_darts(topology_state),d->vertices,kept);
  Theorem dartData = fol_rewrite(same,proof_congruence(sets.In,proof_refl(dart),dartDef));
  ThmBody select = topology_application(get_thm(dartDef)->f,require_select(topology_state));
  Theorem elem = fol_rewrite(dartData,set_select_membership(dart,select.x,select.y));
  Theorem keptEdge = fol_rewrite(logic_and_right(elem),fol_evaluate(dart,select.y));
  keptEdge = topology_matched(keptEdge,set_in(e,kept));
  Theorem oldDef = topology_opened(edgeOp,d->embedding,kept);
  Symbol oldBody = topology_application(get_thm(oldDef)->f,sets.Iunion).y;
  Theorem join = set_iunion_membership(q,kept,oldBody);
  Theorem any = fol_exists_intro(get_thm(join)->f,e,conjoin(keptEdge,logic_and_right(occurrence)));
  any = fol_rewrite_reverse(any,join);
  any = fol_rewrite_reverse(any,proof_congruence(sets.In,proof_refl(q),oldDef));
  return set_subset_intro(boundary,old,logic_curry(any));
}

static Theorem adherent_old_endpoint(Symbol p, Symbol oldTrace, Symbol region, Symbol boundary,
                                     Theorem adherent, Theorem oldMember, Theorem unionClosure,
                                     Theorem allRoots) {
  Symbol g = get_thm(adherent)->x, h = both(g,set_in(p,region));
  Theorem rooted = fol_apply_bounded(fol_all_eliminate(logic_weaken(h,allRoots),p),logic_and_right(logic_assume(h)),NULL);
  Theorem away = logic_and_right(fol_rewrite(logic_and_left(rooted),topology_complement_member(p,oldTrace)));
  Theorem off = topology_negate_after_contradiction(refute(logic_weaken(h,oldMember),away));
  Theorem joined = replace_set(p,adherent,unionClosure);
  Theorem cases = fol_rewrite(joined,set_union2_membership(p,region,boundary));
  Theorem first = logic_contradiction(logic_and_right(logic_assume(h)),logic_weaken(h,off),set_in(p,boundary));
  Theorem second = logic_and_right(logic_assume(both(g,set_in(p,boundary))));
  return logic_or_cases(cases,first,second);
}

static Theorem drawn_ear_trace_extension(void) {
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator operators[] = {{require_drawn_edge_trace_union(topology_state),0,2},
    {require_drawn_path_edges(topology_state),0,1},{sets.Union2,0,2}};
  FolFold extra[3];
  fol_operators_begin(extra,3,operators);
  Symbol traceOp = require_drawn_edge_trace_union(topology_state), pathTraceOp = require_drawn_path_trace(topology_state);
  Symbol edgesOp = require_drawn_path_edges(topology_state), embedding = fst(X), old = snd(X), path = Y;
  Symbol added = unary(edgesOp,path), kept = set_union2(old,added);
  Theorem left = topology_opened(traceOp,embedding,kept);
  Theorem oldTrace = topology_opened(traceOp,embedding,old);
  Theorem pathTrace = topology_opened(pathTraceOp,embedding,path);
  ThmBody leftView = topology_application(get_thm(left)->f,sets.Iunion);
  Symbol family = leftView.y;
  Theorem first = topology_chain(left,proof_symm(set_bigunion_image(kept,family)));
  Theorem distribution = proof_diagonal_congruence(sets.Bigunion,set_image_union(old,added,family));
  first = topology_chain(first,distribution);
  first = topology_chain(first,set_bigunion_union(set_image(old,family),set_image(added,family)));
  Theorem expand = topology_opened(edgesOp,path,path);
  ThmBody indexed = topology_application(get_thm(expand)->f,sets.Image);
  Theorem second = proof_congruence(sets.Image,expand,proof_refl(family));
  second = topology_chain(second,set_image_composition(indexed.x,indexed.y,family));
  ThmBody final = topology_application(get_thm(second)->f,sets.Image);
  second = topology_chain(proof_diagonal_congruence(sets.Bigunion,second),set_bigunion_image(final.x,final.y));
  second = topology_chain(second,proof_symm(pathTrace));
  Theorem firstPart = topology_chain(set_bigunion_image(old,family),proof_symm(oldTrace));
  Theorem result = topology_chain(first,proof_congruence(sets.Union2,firstPart,second));
  fol_operators_end(extra,3);
  drawn_end(&scopes);
  return eq_introduce(result);
}

static Theorem drawn_ear_selected_face(void) {
  const char *deps[] = {"drawn-path-realization","curve-endpoints","arc-compact","compact-finite-union","compact-closed",
    "arc-interior-nonempty","arc-interior-connected","arc-interior-closure","connected-subset-component","closure-monotone"};
  for (unsigned i = 0; i < sizeof deps / sizeof *deps; ++i)
    require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *cardDeps[] = {"finite-powerset","finite-subset","finite-image"};
  for (unsigned i = 0; i < sizeof cardDeps / sizeof *cardDeps; ++i)
    require_cardinal_theorem(topology_state,cardinal_challenge(cardDeps[i]));
  const char *setDeps[] = {"nat-member","nat-successor","ordinal-successor-comparison","successor-membership"};
  for (unsigned i = 0; i < sizeof setDeps / sizeof *setDeps; ++i)
    require_set_theory_theorem(topology_state,set_theory_challenge(setDeps[i]));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  const FolOperator extra[] = {
    {require_finite_graph(topology_state),0,1},{require_simple_graph(topology_state),0,1},
    {require_graph_edge_on(topology_state),0,2},{require_finite(topology_state),0,1},
    {require_drawn_ear(topology_state),0,2},{require_drawn_face_walk_state(topology_state),0,2},
    {require_drawn_path_edges(topology_state),0,1},{require_drawn_darts(topology_state),0,2},
    {require_drawn_edge_trace_union(topology_state),0,2},{require_drawn_dart_trace_union(topology_state),0,2},
    {require_orbit_family(topology_state),0,2},{require_finite_orbit(topology_state),0,2},
    {require_plane_compact(topology_state),0,1},{require_plane_closed(topology_state),0,1},
    {require_plane_open(topology_state),0,1},{require_plane_connected(topology_state),0,1},
    {require_plane_complement(topology_state),0,1},{require_plane_closure(topology_state),0,1},
    {require_path_component(topology_state),0,2},{require_simple_closed_curve(topology_state),0,1},
    {require_intersection(topology_state),0,2},{require_select(topology_state),2,2},
    {sets.Union2,0,2},{sets.Disjoint,0,2}};
  FolFold scopesExtra[sizeof extra / sizeof *extra];
  fol_operators_begin(scopesExtra,sizeof extra / sizeof *extra,extra);
  ThmBody statement = law("drawn-ear-selected-face");
  Symbol g = statement.x, data = fst(X), oldState = snd(X), kept = snd(data), input = fst(data);
  Symbol graph = fst(input), embedding = snd(input), map = fst(oldState), labels = snd(oldState);
  Symbol seq = snd(Y), n = fst(Y), last = step_index(n), zero = boolean.False;
  Symbol old = term(require_drawn_edge_trace_union(topology_state),embedding,kept), ambient = outside(old);
  Theorem given = logic_assume(g), finite = logic_and_left(given), others = logic_and_right(given);
  Drawing d = drawing_view(graph,embedding,logic_and_left(others));
  Theorem state = logic_and_left(logic_and_right(others)), ear = logic_and_right(logic_and_right(others));
  Theorem stateData = fol_rewrite(state,topology_opened(require_drawn_face_walk_state(topology_state),data,oldState));
  Theorem included = logic_and_left(stateData), tail = logic_and_right(logic_and_right(stateData));
  Theorem carrier = logic_and_left(tail);
  Theorem faceData = logic_and_right(logic_and_right(logic_and_right(tail)));
  Theorem geos = logic_and_right(logic_and_right(faceData));
  Theorem geometry = logic_and_left(geos), covered = logic_and_right(geos);
  Theorem finiteVertices = logic_and_right(fol_rewrite(finite,topology_opened(require_finite_graph(topology_state),graph,graph)));
  Theorem compact = trace_family_compact(&d,kept,finiteVertices,included);
  Theorem closed = topology_implication("compact-closed",old,old,compact);
  Theorem opened = logic_and_right(fol_rewrite(closed,topology_opened(require_plane_closed(topology_state),old,old)));
  Theorem earData = fol_rewrite(ear,topology_opened(require_drawn_ear(topology_state),pair(graph,kept),Y));
  Theorem pathProof = logic_and_left(earData), rest = logic_and_right(earData);
  Theorem disjoint = logic_and_left(rest), oldEnds = logic_and_left(logic_and_right(rest)), newInside = logic_and_right(logic_and_right(rest));
  Theorem pathData = fol_rewrite(pathProof,topology_opened(require_drawn_vertex_path(topology_state),graph,Y));
  Theorem natural = logic_and_left(pathData), edgeFacts = logic_and_right(logic_and_right(logic_and_right(pathData)));
  Theorem exists = topology_implication("drawn-path-realization",input,Y,conjoin(d.proof,pathProof));
  Symbol p = fol_witness(get_thm(exists)->y,true);
  Theorem realization = fol_exists_eliminate(exists), arc = logic_and_left(realization), placed = logic_and_right(realization);
  Theorem positions = logic_and_left(placed), imageEq = logic_and_right(placed);
  Symbol endpair = set_upair(at(p,zero),at(p,boolean.True)), openEar = set_difference(image(p),endpair);
  EarGeometry e = {kept,Y,n,seq,p,old,openEar,endpair,included,natural,edgeFacts,newInside,disjoint,arc,imageEq,positions};
  Theorem subset = ear_open_outside(&d,&e);
  Theorem nonempty = topology_implication("arc-interior-nonempty",p,p,arc);
  Symbol mark = set_nonempty_witness(openEar);
  Theorem inOpen = bool_implication_transitive(topology_matched(nonempty,neg(eq_value(openEar,boolean.False))),set_nonempty_member(openEar));
  Theorem point = sub_at(mark,openEar,ambient,subset,inOpen);
  Theorem select = fol_apply_bounded(fol_all_eliminate(covered,mark),point,NULL);
  Symbol face = fol_witness(get_thm(select)->y,true), region = at(labels,face);
  Theorem oldFace = fol_exists_eliminate(select), faceMember = logic_and_left(oldFace), onRegion = logic_and_right(oldFace);
  Theorem geom = fol_apply_bounded(fol_all_eliminate(geometry,face),faceMember,NULL);
  Theorem rootFacts = logic_and_right(geom), roots = logic_and_left(rootFacts), boundFacts = logic_and_right(rootFacts);
  Theorem root = fol_apply_bounded(fol_all_eliminate(roots,mark),onRegion,NULL);
  Theorem curveExists = logic_and_right(boundFacts);
  Symbol f = fol_witness(get_thm(curveExists)->y,true), boundary = image(f);
  Theorem curve = fol_exists_eliminate(curveExists), simple = logic_and_left(curve), traceEq = logic_and_right(curve);
  Theorem boundaryIn = face_boundary_in_old(&d,kept,map,face,carrier,faceMember);
  boundaryIn = rewrite(boundaryIn,topology_guarded_argument(sets.Subset,logic_eq_symmetry(traceEq),old,false));
  Theorem closedEq = topology_equal_chain(logic_and_left(boundFacts),
                            topology_guarded_argument(sets.Union2,logic_eq_symmetry(traceEq),region,true));
  Theorem connected = topology_implication("arc-interior-connected",p,p,arc);
  Theorem inComponent = topology_implication("connected-subset-component",pair(mark,openEar),ambient,
                                             conjoin(opened,conjoin(connected,conjoin(subset,inOpen))));
  Theorem regionEq = logic_and_right(root), inRegion = rewrite(inComponent,topology_guarded_argument(sets.Subset,regionEq,openEar,true));
  Theorem closureBound = topology_implication("closure-monotone",openEar,region,inRegion);
  Theorem dense = topology_implication("arc-interior-closure",p,p,arc);
  dense = topology_matched(dense,set_subset(image(p),closure(openEar)));
  closureBound = topology_matched(closureBound,set_subset(closure(openEar),closure(region)));
  Theorem endsClose = topology_subset_chain(image(p),closure(openEar),closure(region),dense,closureBound);
  Theorem arcEnds = logic_from_truth(g,topology_truth("curve-endpoints",p,p));
  Symbol endpoint[2] = {at(d.positions,at(seq,zero)),at(d.positions,at(seq,last))};
  Theorem boundaryEnds[2];
  for (unsigned i = 0; i < 2; ++i) {
    Theorem endEq = i ? logic_and_right(positions) : logic_and_left(positions);
    Theorem inArc = i ? logic_and_right(arcEnds) : logic_and_left(arcEnds);
    inArc = rewrite(inArc,topology_guarded_argument(sets.In,endEq,image(p),false));
    Theorem adherent = sub_at(endpoint[i],image(p),closure(region),endsClose,inArc);
    Theorem inOld = vertex_on_trace(&d,kept,at(seq,i ? last : zero),i ? logic_and_right(oldEnds) : logic_and_left(oldEnds),included);
    boundaryEnds[i] = adherent_old_endpoint(endpoint[i],old,region,boundary,adherent,inOld,closedEq,roots);
  }
  Theorem selected = conjoin(faceMember,conjoin(onRegion,root));
  Theorem boundaryData = conjoin(simple,conjoin(traceEq,conjoin(boundaryIn,closedEq)));
  Theorem crosscut = conjoin(arc,conjoin(imageEq,conjoin(positions,conjoin(conjoin(boundaryEnds[0],boundaryEnds[1]),inRegion))));
  Symbol answer = topology_application(statement.y,boolean.And).y;
  Symbol witness = pair(face,pair(mark,pair(f,p)));
  Theorem found = fol_exists_intro(answer,witness,conjoin(selected,conjoin(boundaryData,crosscut)));
  Theorem result = topology_matched(conjoin(closed,found),statement.y);
  fol_operators_end(scopesExtra,sizeof extra / sizeof *extra);
  drawn_end(&scopes);
  return result;
}

static Theorem transport_region_roots(Symbol clause, Symbol region, Symbol oldOutside,
                                      Theorem after, Theorem original) {
  Symbol g = get_thm(after)->x, p = fol_witness(clause,false), component = require_path_component(topology_state);
  ThmBody detail = topology_application(get_thm(fol_evaluate(p,fol_body(clause,false)))->f,boolean.Impl);
  Symbol h = both(g,detail.x);
  Theorem member = topology_matched(logic_and_right(logic_assume(h)),set_in(p,region));
  Theorem eq = fol_apply_bounded(fol_all_eliminate(logic_weaken(h,original),p),member,NULL);
  eq = topology_matched(eq,eq_value(term(component,p,oldOutside),region));
  Theorem moved = topology_equal_chain(topology_guarded_argument(component,logic_eq_symmetry(logic_weaken(h,after)),p,true),eq);
  return fol_all_intro(clause,logic_curry(topology_matched(moved,detail.y)));
}

static Theorem transport_unchanged_roots(Symbol clause, Symbol region, Symbol oldOutside, Symbol oldComponent,
                                         Theorem after, Theorem same, Theorem original) {
  Symbol g = get_thm(after)->x, p = fol_witness(clause,false), component = require_path_component(topology_state);
  ThmBody row = topology_application(get_thm(fol_evaluate(p,fol_body(clause,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x);
  Theorem parts = topology_matched(logic_and_right(logic_assume(h)),both(set_in(p,oldOutside),neg(set_in(p,region))));
  Theorem elsewhere = rewrite(logic_and_right(parts),fol_predicate_congruence(logic_eq_symmetry(logic_weaken(h,same)),
                                               neg(set_in(ctx_lift(p),context.Bvar0))));
  Theorem member = fol_rewrite_reverse(conjoin(logic_and_left(parts),elsewhere),set_difference_membership(p,oldOutside,oldComponent));
  Theorem eq = fol_apply_bounded(fol_all_eliminate(logic_weaken(h,original),p),member,NULL);
  Theorem moved = topology_equal_chain(topology_guarded_argument(component,logic_eq_symmetry(logic_weaken(h,after)),p,true),eq);
  return fol_all_intro(clause,logic_curry(topology_matched(moved,row.y)));
}

static Theorem drawn_ear_cut_regions(void) {
  const char *deps[] = {"drawn-ear-selected-face","drawn-ear-trace-extension","drawn-face-crosscut"};
  for (unsigned i = 0; i < sizeof deps / sizeof *deps; ++i)
    require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  const FolOperator extra[] = {{require_drawn_edge_trace_union(topology_state),0,2},
    {require_drawn_dart_trace_union(topology_state),0,2},{require_drawn_path_edges(topology_state),0,1},
    {require_plane_complement(topology_state),0,1},{require_plane_closed(topology_state),0,1},
    {require_simple_closed_curve(topology_state),0,1},{require_drawn_face_walk_state(topology_state),0,2},
    {require_drawn_ear(topology_state),0,2},{require_finite_graph(topology_state),0,1},
    {require_orbit_family(topology_state),0,2},
    {require_plane_closure(topology_state),0,1},{require_plane_open(topology_state),0,1},
    {require_path_component(topology_state),0,2},{require_arc_decomposition(topology_state),0,2},
    {require_two_plane_components(topology_state),0,2},{sets.Union2,0,2},{require_select(topology_state),2,2}};
  FolFold scopesExtra[sizeof extra / sizeof*extra];
  fol_operators_begin(scopesExtra,sizeof extra / sizeof*extra,extra);
  ThmBody statement = law("drawn-ear-cut-regions");
  Symbol g = statement.x, data = fst(X), oldState = snd(X), kept = snd(data), embedding = snd(fst(data));
  Symbol old = term(require_drawn_edge_trace_union(topology_state),embedding,kept), oldOutside = outside(old);
  Theorem facts = topology_implication("drawn-ear-selected-face",X,Y,logic_assume(g));
  Theorem closed = logic_and_left(facts), exists = logic_and_right(facts);
  Symbol witness = fol_witness(get_thm(exists)->y,true), face = fst(witness), mark = fst(snd(witness));
  Symbol arcPair = snd(snd(witness)), f = fst(arcPair), p = snd(arcPair), region = at(snd(oldState),face);
  Symbol boundary = image(f), cut = image(p), comp = require_path_component(topology_state), component = term(comp,mark,oldOutside);
  Theorem found = fol_exists_eliminate(exists), align = logic_and_left(found), rest = logic_and_right(found);
  Theorem faces = logic_and_left(align), root = logic_and_right(logic_and_right(align));
  Theorem markIn = logic_and_left(root), wholeRegion = topology_matched(logic_and_right(root),eq_value(component,region));
  Theorem curves = logic_and_left(rest), cuts = logic_and_right(rest);
  Theorem simple = logic_and_left(curves), geometry = logic_and_right(curves);
  Theorem boundaryEq = logic_and_left(geometry), boundaryIn = logic_and_left(logic_and_right(geometry));
  Theorem definedClosure = logic_and_right(logic_and_right(geometry));
  Symbol var = context.Bvar0;
  Symbol formula = eq_value(closure(var),set_union2(var,ctx_lift(boundary)));
  definedClosure = rewrite(definedClosure,fol_predicate_congruence(logic_eq_symmetry(wholeRegion),formula));
  Theorem arc = logic_and_left(cuts), traceEq = logic_and_left(logic_and_right(cuts));
  Theorem contact = logic_and_right(logic_and_right(cuts)), positions = logic_and_left(contact);
  Theorem ends = logic_and_left(logic_and_right(contact)), interior = logic_and_right(logic_and_right(contact));
  Symbol e[2] = {at(p,boolean.False),at(p,boolean.True)}, openArc = set_difference(cut,set_upair(e[0],e[1]));
  Theorem atPoint[2];
  for (unsigned i = 0; i < 2; ++i) {
    Theorem given = i ? logic_and_right(ends) : logic_and_left(ends);
    Theorem eq = i ? logic_and_right(positions) : logic_and_left(positions);
    atPoint[i] = rewrite(given,topology_guarded_argument(sets.In,logic_eq_symmetry(eq),boundary,false));
  }
  Theorem insideComponent = rewrite(interior,topology_guarded_argument(sets.Subset,logic_eq_symmetry(wholeRegion),openArc,true));
  Theorem premise = conjoin(closed,conjoin(markIn,conjoin(simple,conjoin(boundaryIn,conjoin(definedClosure,
                           conjoin(arc,conjoin(conjoin(atPoint[0],atPoint[1]),insideComponent)))))));
  exists = topology_implication("drawn-face-crosscut",pair(old,pair(f,p)),mark,premise);
  Symbol regions = fol_witness(get_thm(exists)->y,true), ab = fst(regions), children = snd(regions);
  Theorem replacement = fol_exists_eliminate(exists), abFacts = logic_and_left(replacement), tail = logic_and_right(replacement);
  abFacts = rewrite(abFacts,topology_guarded_argument(require_arc_decomposition(topology_state),boundaryEq,ab,false));
  Theorem cutEnds = logic_and_left(tail);
  cutEnds = conjoin(topology_equal_chain(logic_and_left(cutEnds),logic_and_left(positions)),
                    topology_equal_chain(logic_and_right(cutEnds),logic_and_right(positions)));
  tail = logic_and_right(tail);
  Theorem partition = logic_and_left(tail);
  Symbol parameter = set_difference(fst(var),snd(var));
  Theorem innerEq = fol_object_congruence(logic_eq_congruence(boolean.Pair,wholeRegion,traceEq),parameter);
  partition = rewrite(partition,topology_guarded_argument(require_two_plane_components(topology_state),innerEq,children,false));
  tail = logic_and_right(tail);
  Theorem boundaryClosures = logic_and_left(tail), componentFacts = logic_and_right(tail);
  Theorem namedTrace = logic_from_truth(g,topology_truth("drawn-ear-trace-extension",pair(embedding,kept),Y));
  Theorem traceUnion = topology_guarded_argument(sets.Union2,traceEq,old,true);
  Theorem newAmbient = fol_object_congruence(topology_equal_chain(traceUnion,logic_eq_symmetry(namedTrace)),outside(var));
  Theorem pairEnds = fol_object_congruence(logic_eq_congruence(boolean.Pair,logic_and_left(positions),logic_and_right(positions)),
                                         set_upair(fst(var),snd(var)));
  Theorem openEq = fol_object_congruence(logic_eq_congruence(boolean.Pair,traceEq,pairEnds),parameter);
  Theorem earIn = rewrite(interior,topology_guarded_argument(sets.Subset,openEq,region,false));
  Symbol ready = pair(face,regions), has = get_thm(fol_evaluate(ready,fol_body(statement.y,true)))->f;
  for (unsigned i = 0; i < 5; ++i)
    has = topology_application(has,boolean.And).y;
  ThmBody final = topology_application(has,boolean.And), childrenClauses = topology_application(final.x,boolean.And);
  Symbol clauses[] = {childrenClauses.x,childrenClauses.y}, regionsChosen[] = {fst(children),snd(children)};
  Theorem roots = logic_and_left(componentFacts), preserved = logic_and_right(componentFacts);
  Theorem boundaries[2], assignments[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol z = regionsChosen[i], piece = image(i ? snd(ab) : fst(ab));
    Theorem boundaryMove = topology_guarded_argument(sets.Union2,traceEq,piece,true);
    boundaryMove = topology_guarded_argument(sets.Union2,boundaryMove,z,true);
    boundaries[i] = topology_equal_chain(i ? logic_and_right(boundaryClosures) : logic_and_left(boundaryClosures),boundaryMove);
    assignments[i] = transport_region_roots(clauses[i],z,outside(set_union2(old,cut)),newAmbient,
                                            i ? logic_and_right(roots) : logic_and_left(roots));
  }
  Theorem untouched = transport_unchanged_roots(final.y,region,oldOutside,component,newAmbient,wholeRegion,preserved);
  Theorem result = fol_exists_intro(statement.y,ready,conjoin(conjoin(faces,earIn),
      conjoin(abFacts,conjoin(cutEnds,conjoin(partition,conjoin(conjoin(boundaries[0],boundaries[1]),
         conjoin(conjoin(assignments[0],assignments[1]),untouched)))))));
  fol_operators_end(scopesExtra,sizeof extra / sizeof*extra);
  drawn_end(&scopes);
  return result;
}
