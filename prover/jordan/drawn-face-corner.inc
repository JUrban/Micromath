static Theorem orbit_family_origin(Symbol d, Symbol p, Symbol face, Theorem faceMember, Symbol *root) {
  Symbol family = require_orbit_family(topology_state);
  Theorem definition = topology_opened(family,d,p);
  Symbol body = topology_application(get_thm(definition)->f,sets.Image).y;
  Theorem raw = fol_rewrite(faceMember,proof_congruence(sets.In,proof_refl(face),definition));
  Theorem exists = fol_rewrite(raw,set_image_membership(face,d,body));
  *root = fol_witness(get_thm(exists)->y,true);
  Theorem occurrence = fol_exists_eliminate(exists);
  Symbol orbit = term(require_finite_orbit(topology_state),pair(d,p),*root);
  return topology_matched(logic_and_right(occurrence),eq_value(face,orbit));
}

static Theorem face_corner_of_edge(const Drawing *drawing, Symbol kept, Symbol map, Symbol face,
                                   Symbol v, Theorem included, Theorem dartsEq, Theorem valid,
                                   Theorem faceMember, Theorem vertexMember, Theorem onFace,
                                   Theorem mapRows, Symbol goal) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(onFace)->x, d = fst(map), next = snd(snd(snd(map))), p = at(drawing->positions,v);
  Theorem trace = topology_opened(require_drawn_dart_trace_union(s),drawing->embedding,face);
  Theorem raw = fol_rewrite(onFace,proof_congruence(sets.In,proof_refl(p),trace));
  Symbol values = topology_application(get_thm(trace)->f,sets.Iunion).y;
  Theorem exists = fol_rewrite(raw,set_iunion_membership(p,face,values));
  Symbol dart = fol_witness(get_thm(exists)->y,true), u = fst(dart), w = snd(dart), edge = dart_edge(dart);
  Theorem point = fol_exists_eliminate(exists), inFace = topology_matched(logic_and_left(point),set_in(dart,face));
  Theorem origin = logic_and_right(point), onEdge = topology_matched(origin,set_in(p,image(at(drawing->arcs,edge))));
  Theorem allD = orbit_subset_darts(d,next,face,faceMember);
  Theorem inD = sub_at(dart,face,d,allD,inFace);
  Theorem directed = replace_set(dart,inD,dartsEq);
  Theorem pieces = fol_rewrite(directed,drawn_dart_member(dart,drawing->vertices,kept));
  Theorem retained = topology_matched(logic_and_right(pieces),set_in(edge,kept));
  Theorem original = sub_at(edge,kept,drawing->edges,included,retained);
  Theorem theorem = fol_all_eliminate(drawing->vertexContacts,pair(edge,v));
  Theorem local = fol_apply_bounded(theorem,conjoin(original,vertexMember),NULL);
  Theorem on = logic_apply(local,topology_matched(onEdge,topology_application(get_thm(local)->y,boolean.Impl).x));
  Theorem ends = fol_rewrite(on,set_upair_membership(v,u,w));
  Symbol before = both(g,eq_value(v,u)), after = both(g,eq_value(v,w));
  Theorem out = logic_and_right(logic_assume(after));
  Theorem second = fol_exists_intro(goal,dart,conjoin(logic_weaken(after,inFace),logic_eq_symmetry(out)));
  Symbol root;
  Theorem rootEq = orbit_family_origin(d,next,face,logic_weaken(before,faceMember),&root);
  Theorem toRoot = replace_set(dart,logic_weaken(before,inFace),rootEq);
  Theorem mapView = fol_rewrite(logic_weaken(before,valid),topology_opened(require_is_finite_map(s),map,map));
  Theorem finite = logic_and_left(mapView), perms = logic_and_right(logic_and_right(logic_and_right(mapView)));
  Theorem walk = node_named_law("orbit-predecessor",pair(d,next),pair(root,dart),conjoin(finite,conjoin(logic_and_left(perms),toRoot)));
  Symbol previous = fol_witness(get_thm(walk)->y,true);
  Theorem witness = fol_exists_eliminate(walk), oldIn = replace_set(previous,logic_and_left(witness),logic_eq_symmetry(rootEq));
  Theorem live = sub_at(previous,face,d,logic_weaken(before,allD),oldIn);
  Theorem maps = guarded_all_at(mapRows,previous,live);
  Theorem faceStep = logic_and_left(logic_and_right(maps));
  Theorem fValue = fol_object_congruence(logic_and_right(witness),fst(context.Bvar0));
  Theorem value = topology_equal_chain(logic_eq_symmetry(faceStep),fValue);
  Theorem first = fol_exists_intro(goal,previous,conjoin(oldIn,
      topology_equal_chain(value,logic_eq_symmetry(logic_and_right(logic_assume(before))))));
  return logic_or_cases(ends,first,second);
}

static Theorem drawn_face_vertex_corner(void) {
  DefinitionState *s = topology_state;
  require_four_color_finitary_theorem(s,four_color_finitary_challenge("orbit-predecessor"));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator operators[] = {{require_drawn_darts(s),0,2},{require_drawn_face_walk_state(s),0,2},
    {require_drawn_dart_trace_union(s),0,2},{require_permutation_on(s),0,2},{require_is_finite_map(s),0,1},
    {require_finite(s),0,1},{require_finite_orbit(s),0,2},{require_orbit_family(s),0,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-face-vertex-corner");
  Symbol oldData = fst(X), oldState = snd(X), graph = fst(fst(oldData)), embedding = snd(fst(oldData));
  Symbol kept = snd(oldData), face = fst(Y), v = snd(Y), map = fst(oldState);
  Theorem given = logic_assume(statement.x), predicates = logic_and_right(given);
  Drawing drawing = drawing_view(graph,embedding,logic_and_left(given));
  Theorem state = fol_rewrite(logic_and_left(predicates),topology_opened(require_drawn_face_walk_state(s),oldData,oldState));
  Theorem typed = logic_and_right(state), split = logic_and_right(typed);
  Theorem contact = logic_and_right(predicates), conditions = logic_and_right(contact);
  Theorem result = face_corner_of_edge(&drawing,kept,map,face,v,logic_and_left(state),logic_and_left(split),
      logic_and_left(typed),logic_and_left(contact),logic_and_left(conditions),logic_and_right(conditions),
      logic_and_left(logic_and_right(split)),statement.y);
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  drawn_end(&scopes);
  return result;
}
