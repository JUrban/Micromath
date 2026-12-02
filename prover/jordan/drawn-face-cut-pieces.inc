typedef struct {
  Drawing drawing;
  Symbol kept, d, f, face, root;
  Theorem finite, permutation, subset, rootEq, retained, carrier, rows, simpleTails, geometry;
} OldFace;

static Theorem old_face_root(const OldFace *f, Symbol dart, Theorem inFace) {
  Symbol g = get_thm(inFace)->x, data = pair(f->d,f->f);
  Theorem eq = logic_weaken(g,f->rootEq);
  Theorem member = replace_set(dart,inFace,eq);
  Theorem typed = conjoin(logic_weaken(g,f->finite),conjoin(logic_weaken(g,f->permutation),member));
  Theorem same = node_named_law("orbit-equal",data,pair(f->root,dart),typed);
  return topology_equal_chain(eq,same);
}

static Theorem old_face_dart(const OldFace *f, Symbol dart, Theorem member) {
  return sub_at(dart,f->face,f->d,f->subset,member);
}

static Theorem old_face_tail_injective(const OldFace *f, Symbol a, Symbol b, Theorem aIn, Theorem bIn, Theorem equal) {
  Theorem carrier = old_face_dart(f,a,aIn);
  Theorem root = old_face_root(f,a,aIn);
  Theorem actual = replace_set(b,bIn,root);
  Theorem intro = guarded_all_at(f->simpleTails,pair(a,b),conjoin(carrier,actual));
  return logic_apply(intro,topology_matched(equal,topology_application(get_thm(intro)->y,boolean.Impl).x));
}

static Theorem old_face_step(const OldFace *f, Symbol dart, Theorem member) {
  Theorem inD = old_face_dart(f,dart,member);
  return logic_and_left(logic_and_right(guarded_all_at(f->rows,dart,inD)));
}

static Theorem old_face_selected_geometry(const OldFace *f, Theorem faceMember) {
  Theorem info = guarded_all_at(f->geometry,f->face,faceMember);
  return logic_and_right(logic_and_right(logic_and_right(info)));
}

static Theorem cut_piece_subset(Symbol chosen, Symbol opposite, bool second, Theorem coverage) {
  Symbol g = get_thm(coverage)->x, a = second ? opposite : chosen, b = second ? chosen : opposite;
  Theorem inclusion = logic_from_truth(g,proof_equation(set_union_inclusion(a,b,second)));
  return rewrite(inclusion,topology_guarded_argument(sets.Subset,coverage,chosen,true));
}

static Theorem face_original_dart(const OldFace *f, Symbol dart, Theorem member) {
  Symbol g = get_thm(member)->x, verts = f->drawing.vertices, edges = f->drawing.edges;
  Theorem inD = old_face_dart(f,dart,member);
  Theorem retained = replace_set(dart,inD,logic_weaken(g,f->carrier));
  Theorem facts = fol_rewrite(retained,drawn_dart_member(dart,verts,f->kept));
  Theorem oldEdge = sub_at(dart_edge(dart),f->kept,edges,f->retained,logic_and_right(facts));
  Theorem definition = drawn_dart_member(dart,verts,edges);
  return fol_rewrite_reverse(topology_matched(conjoin(logic_and_left(facts),oldEdge),get_thm(definition)->f),definition);
}

typedef struct {
  const OldFace *face;
  Symbol q, first, last, word, range, part, remote;
  bool reversedCuts;
  Theorem firstOnFace, lastOnFace, rangeEq, subset, exclusion, keepsSteps,
          otherCutInRemote, endDepartureInRemote, endDepartureOnFace;
} CuttingWord;

static Theorem face_departure_in_cut_orbit(const OldFace *f, Symbol q, Symbol root, Theorem perm,
                                           Theorem rootInD, Theorem step) {
  DefinitionState *s = topology_state;
  Symbol old = pair(f->d,q), reach = term(require_finite_orbit(s),old,root), close = require_closed_under(s);
  Theorem own = node_named_law("orbit-self",old,root,rootInD);
  Theorem closed = node_named_law("permutation-closed-carrier",f->d,q,perm);
  Theorem stable = node_named_law("orbit-closed",old,root,closed);
  stable = fol_rewrite(stable,topology_opened(close,reach,q));
  Theorem arrives = guarded_all_at(stable,root,own);
  return rewrite(arrives,topology_guarded_argument(sets.In,step,reach,false));
}

static Theorem word_face_member(const CuttingWord *w, Symbol dart, Theorem inWord) {
  Symbol g = get_thm(inWord)->x;
  Theorem local = replace_set(dart,inWord,logic_weaken(g,w->rangeEq));
  return sub_at(dart,w->part,w->face->face,w->subset,local);
}

static Theorem word_original_carrier(const CuttingWord *w) {
  const OldFace *f = w->face;
  Symbol g = get_thm(w->rangeEq)->x, canonical = drawn_dart_set(f->drawing.vertices,f->drawing.edges);
  Symbol d = set_subset_witness(w->range,canonical), h = both(g,set_in(d,w->range));
  Theorem inFace = word_face_member(w,d,logic_and_right(logic_assume(h)));
  return set_subset_intro(w->range,canonical,logic_curry(face_original_dart(f,d,inFace)));
}

static Theorem word_cut_simple(const CuttingWord *w, Symbol all, Symbol g) {
  Symbol x = fol_witness(all,false), a = fst(x), b = snd(x);
  ThmBody local = topology_application(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  ThmBody row = topology_application(local.y,boolean.Impl);
  Symbol h = both(both(g,local.x),row.x);
  Theorem members = logic_extract(h,local.x);
  Theorem onFace[2] = {word_face_member(w,a,logic_and_left(members)),word_face_member(w,b,logic_and_right(members))};
  Theorem result = old_face_tail_injective(w->face,a,b,onFace[0],onFace[1],logic_and_right(logic_assume(h)));
  return fol_all_intro(all,logic_curry(logic_curry(topology_matched(result,row.y))));
}

static Theorem word_omits_terminal(const CuttingWord *w, Symbol dart, Theorem onPiece, Theorem onFace) {
  const OldFace *f = w->face;
  Symbol g = get_thm(onPiece)->x, head = snd(w->last), target = at(f->f,w->last), test = eq_value(fst(dart),head);
  Symbol h = both(g,test);
  Theorem otherTail = old_face_step(f,w->last,logic_weaken(h,w->lastOnFace));
  Theorem equality = topology_equal_chain(logic_and_right(logic_assume(h)),logic_eq_symmetry(otherTail));
  Theorem equalDarts = old_face_tail_injective(f,dart,target,logic_weaken(h,onFace),
                                              logic_weaken(h,w->endDepartureOnFace),equality);
  Theorem forbidden = dir_no_point(w->remote,w->part,target,logic_weaken(h,w->exclusion),
                                   logic_weaken(h,w->endDepartureInRemote));
  Theorem moved = rewrite(logic_weaken(h,onPiece),topology_guarded_argument(sets.In,equalDarts,w->part,false));
  return topology_negate_after_contradiction(refute(moved,forbidden));
}

static Theorem word_matches_original(const CuttingWord *w, Symbol dart, Theorem onPiece, Theorem inFace, Theorem notLast) {
  const OldFace *f = w->face;
  Symbol g = get_thm(notLast)->x, h = both(g,eq_value(dart,w->first));
  Theorem absent = dir_no_point(w->remote,w->part,w->first,logic_weaken(h,w->exclusion),logic_weaken(h,w->otherCutInRemote));
  Theorem equal = logic_and_right(logic_assume(h));
  Theorem inBoth = rewrite(logic_weaken(h,onPiece),topology_guarded_argument(sets.In,equal,w->part,false));
  Theorem notFirst = topology_negate_after_contradiction(refute(inBoth,absent));
  Theorem live = old_face_dart(f,dart,inFace);
  Theorem restrictions = guarded_all_at(w->keepsSteps,dart,live);
  Theorem ordered = w->reversedCuts ? conjoin(notLast,notFirst) : conjoin(notFirst,notLast);
  ThmBody implication = topology_application(get_thm(restrictions)->y,boolean.Impl);
  Theorem step = logic_apply(restrictions,topology_matched(ordered,implication.x));
  Theorem tail = fol_object_congruence(step,fst(context.Bvar0));
  return topology_equal_chain(tail,old_face_step(f,dart,inFace));
}

static Theorem word_cut_heads(const CuttingWord *w, Symbol all, Symbol g) {
  Symbol dart = fol_witness(all,false);
  ThmBody local = topology_application(get_thm(fol_evaluate(dart,fol_body(all,false)))->f,boolean.Impl);
  ThmBody row = topology_application(local.y,boolean.And), cond = topology_application(row.y,boolean.Impl);
  Symbol h = both(g,local.x), k = both(h,cond.x);
  Theorem inside = topology_matched(logic_and_right(logic_assume(h)),set_in(dart,w->range));
  Theorem onPiece = replace_set(dart,inside,logic_weaken(h,w->rangeEq));
  Theorem onFace = word_face_member(w,dart,inside);
  Theorem away = word_omits_terminal(w,dart,onPiece,onFace);
  Theorem steps = word_matches_original(w,dart,logic_weaken(k,onPiece),logic_weaken(k,onFace),
      topology_matched(logic_and_right(logic_assume(k)),neg(eq_value(dart,w->last))));
  Theorem result = conjoin(topology_matched(away,row.x),logic_curry(topology_matched(steps,cond.y)));
  return fol_all_intro(all,logic_curry(result));
}

typedef struct { Symbol curve; Theorem arc, ends, trace; } CutArc;

static CutArc construct_cut_arc(const CuttingWord *w, Theorem word) {
  const OldFace *f = w->face;
  Symbol g = get_thm(word)->x, input = pair(f->drawing.graph,pair(f->d,w->q));
  Symbol args = pair(at(f->f,w->first),pair(w->last,w->word));
  Theorem formula = topology_truth("drawn-dart-word-path",input,args);
  Symbol premise = topology_application(get_thm(formula)->f,boolean.Impl).x;
  ThmBody shape = topology_application(topology_application(premise,boolean.And).y,boolean.And);
  ThmBody extras = topology_application(shape.y,boolean.And);
  Theorem typed = word_original_carrier(w), simple = word_cut_simple(w,extras.x,g), heads = word_cut_heads(w,extras.y,g);
  Theorem pathEx = apply(conjoin(word,conjoin(typed,conjoin(simple,heads))),formula);
  Symbol path = fol_witness(get_thm(pathEx)->y,true);
  Theorem pathData = fol_exists_eliminate(pathEx), right = logic_and_right(pathData);
  Theorem pathEnds = logic_and_left(logic_and_right(right)), rows = logic_and_right(logic_and_right(right));
  Theorem traceEq = topology_implication("drawn-path-dart-word-trace",pair(f->drawing.embedding,path),w->word,
      conjoin(logic_and_left(right),rows));
  Theorem realized = topology_implication("drawn-path-realization",pair(f->drawing.graph,f->drawing.embedding),path,
      conjoin(f->drawing.proof,logic_and_left(pathData)));
  Symbol arc = fol_witness(get_thm(realized)->y,true);
  Theorem choice = fol_exists_eliminate(realized), endsAt = logic_and_right(choice);
  Theorem changed = topology_guarded_argument(require_drawn_dart_trace_union(topology_state),w->rangeEq,f->drawing.embedding,true);
  Theorem trace = topology_equal_chain(logic_and_right(endsAt),topology_equal_chain(logic_eq_symmetry(traceEq),changed));
  Theorem joins = old_face_step(f,w->first,w->firstOnFace);
  Theorem first = topology_equal_chain(logic_and_left(pathEnds),joins), last = logic_and_right(pathEnds);
  Symbol read = require_graph_apply(topology_state), pos = f->drawing.positions;
  Theorem coordinates = logic_and_left(endsAt);
  Theorem a = topology_equal_chain(logic_and_left(coordinates),topology_guarded_argument(read,first,pos,true));
  Theorem b = topology_equal_chain(logic_and_right(coordinates),topology_guarded_argument(read,last,pos,true));
  return (CutArc){arc,logic_and_left(choice),conjoin(a,b),trace};
}

static Theorem cut_arc_missing_tail(const CuttingWord *w, Symbol all, Symbol g) {
  Symbol dart = fol_witness(all,false);
  ThmBody step = topology_application(get_thm(fol_evaluate(dart,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,step.x);
  Theorem inside = topology_matched(logic_and_right(logic_assume(h)),set_in(dart,w->part));
  Theorem old = sub_at(dart,w->part,w->face->face,w->subset,inside);
  Theorem apart = topology_matched(word_omits_terminal(w,dart,inside,old),step.y);
  return fol_all_intro(all,logic_curry(apart));
}

static Theorem cut_arc_decomposition(const OldFace *f, Symbol chosen[2], CutArc arcs[2], Theorem unionEq, Theorem faceMember) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(unionEq)->x, drawing = f->drawing.embedding, trace = require_drawn_dart_trace_union(s);
  Symbol support = drawn_dart_trace(drawing,f->face), xy = pair(arcs[0].curve,arcs[1].curve);
  Theorem unionTrace = logic_from_truth(g,topology_truth("drawn-dart-trace-union",drawing,pair(chosen[0],chosen[1])));
  Theorem together = fol_object_congruence(logic_eq_congruence(boolean.Pair,arcs[0].trace,arcs[1].trace),
      set_union2(fst(context.Bvar0),snd(context.Bvar0)));
  Theorem move = topology_guarded_argument(trace,unionEq,drawing,true);
  Theorem cover = topology_equal_chain(together,topology_equal_chain(logic_eq_symmetry(unionTrace),move));
  Theorem ex = old_face_selected_geometry(f,faceMember);
  Symbol previous = fol_witness(get_thm(ex)->y,true);
  Theorem curve = fol_exists_eliminate(ex), simple = logic_and_left(curve), oldTrace = logic_and_right(curve);
  Theorem equality = topology_equal_chain(cover,logic_eq_symmetry(oldTrace));
  Theorem aStart = logic_and_left(arcs[0].ends), aEnd = logic_and_right(arcs[0].ends);
  Theorem bStart = logic_and_left(arcs[1].ends), bEnd = logic_and_right(arcs[1].ends);
  Theorem oriented = conjoin(topology_equal_chain(bStart,logic_eq_symmetry(aEnd)),topology_equal_chain(bEnd,logic_eq_symmetry(aStart)));
  Theorem result = topology_implication("covering-arcs-decompose-jordan",previous,xy,
      conjoin(simple,conjoin(conjoin(arcs[0].arc,arcs[1].arc),conjoin(oriented,equality))));
  Symbol op = require_arc_decomposition(s);
  Theorem changed = topology_guarded_argument(op,topology_matched(oldTrace,eq_value(image(previous),support)),xy,false);
  return rewrite(result,changed);
}

static OldFace old_face_view(Symbol problem, Symbol chosen, Theorem embedding, Theorem state, Theorem faceMember) {
  DefinitionState *s = topology_state;
  Symbol data = fst(problem), fixed = fst(data), graph = fst(fixed), embeddingData = snd(fixed);
  Symbol kept = snd(data), stored = snd(problem), map = fst(stored), d = fst(map), f = snd(snd(snd(map)));
  Theorem parts = fol_rewrite(state,topology_opened(require_drawn_face_walk_state(s),data,stored));
  Theorem typed = logic_and_right(parts), info = logic_and_right(typed);
  Theorem around = logic_and_right(info), tail = logic_and_right(around);
  Theorem maps = fol_rewrite(logic_and_left(typed),topology_opened(require_is_finite_map(s),map,map));
  Theorem fields = logic_and_right(logic_and_right(logic_and_right(maps)));
  Symbol root;
  Theorem represented = orbit_family_origin(d,f,chosen,faceMember,&root);
  Theorem labels = logic_and_right(tail), properties = logic_and_right(logic_and_right(labels));
  return (OldFace){drawing_view(graph,embeddingData,embedding),kept,d,f,chosen,root,
    logic_and_left(maps),logic_and_left(fields),orbit_subset_darts(d,f,chosen,faceMember),represented,
    logic_and_left(parts),logic_and_left(info),logic_and_left(around),logic_and_left(tail),logic_and_left(properties)};
}

static Theorem drawn_face_ordered_cut_pieces(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"permutation-swap-exists","permutation-cut-segments","drawn-dart-word-path","drawn-path-dart-word-trace",
    "drawn-path-realization","drawn-dart-trace-union","covering-arcs-decompose-jordan"};
  for (unsigned i = 0; i < sizeof names / sizeof *names; ++i)
    require_topology_theorem(s,jordan_challenge(names[i]));
  const char *facts[] = {"orbit-equal","orbit-self","orbit-closed","permutation-closed-carrier"};
  for (unsigned i = 0; i < sizeof facts / sizeof *facts; ++i)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(facts[i]));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator operators[] = {{require_drawn_darts(s),0,2},{require_drawn_dart_trace_union(s),0,2},
    {require_finite(s),0,1},{require_is_finite_map(s),0,1},{require_permutation_on(s),0,2},
    {require_finite_orbit(s),0,2},{require_orbit_family(s),0,2},{require_closed_under(s),0,2},
    {require_permutation_successor_swap(s),0,2},{require_drawn_face_walk_state(s),0,2},{require_arc_decomposition(s),0,2},
    {require_simple_closed_curve(s),0,1},{require_to_list(s),0,1},{require_list_length(s),0,1},{require_finite_orbit_path(s),0,2},
    {sets.Disjoint,0,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-face-ordered-cut-pieces");
  Symbol g = statement.x, face = fst(Y), a = fst(snd(Y)), b = snd(snd(Y)), ends = pair(a,b);
  Theorem given = logic_assume(g), tail = logic_and_right(given), data = logic_and_right(tail);
  Theorem faceMember = logic_and_left(data), corners = logic_and_right(data);
  Theorem aIn = logic_and_left(corners), bIn = logic_and_left(logic_and_right(corners));
  OldFace f = old_face_view(X,face,logic_and_left(given),logic_and_left(tail),faceMember);
  Theorem local = conjoin(old_face_dart(&f,a,aIn),conjoin(old_face_dart(&f,b,bIn),logic_and_right(logic_and_right(corners))));
  Theorem exists = topology_implication("permutation-swap-exists",pair(f.d,f.f),ends,conjoin(f.permutation,local));
  Symbol q = fol_witness(get_thm(exists)->y,true), spec = pair(f.d,pair(f.f,q));
  Theorem pieces = fol_exists_eliminate(exists), newPerm = logic_and_left(pieces), change = logic_and_right(pieces);
  Theorem fromA = old_face_root(&f,a,aIn), fromB = old_face_root(&f,b,bIn);
  Theorem same = topology_equal_chain(logic_eq_symmetry(fromA),fromB);
  Theorem cut = topology_implication("permutation-cut-segments",spec,ends,
      conjoin(conjoin(conjoin(f.finite,conjoin(f.permutation,newPerm)),conjoin(local,change)),same));
  Theorem partition = logic_and_left(cut), endpoints = logic_and_right(cut);
  Theorem changes = logic_and_left(endpoints), stayed = logic_and_left(logic_and_right(endpoints));
  Theorem showWords = logic_and_right(logic_and_right(endpoints));
  Symbol words = fol_witness(get_thm(showWords)->y,true);
  Theorem rows = fol_exists_eliminate(showWords), records[] = {logic_and_left(rows),logic_and_right(rows)};
  Symbol start[] = {a,b}, wordsAt[] = {fst(words),snd(words)}, carrier = pair(f.d,q);
  Symbol wSet[] = {term(require_finite_orbit(s),carrier,b),term(require_finite_orbit(s),carrier,a)};
  Theorem cover = topology_equal_chain(logic_and_right(partition),logic_eq_symmetry(fromA));
  Theorem separation = logic_and_left(partition), onFace[] = {aIn,bIn};
  Theorem av[] = {logic_and_left(changes),logic_and_right(changes)};
  CuttingWord w[2];
  CutArc arcs[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol stop = start[1-i], outgoing = at(f.f,stop), right = wSet[1-i];
    Symbol range = unary(require_function_image(s),unary(require_to_list(s),wordsAt[i]));
    Theorem endRemote = face_departure_in_cut_orbit(&f,q,start[i],newPerm,old_face_dart(&f,start[i],onFace[i]),av[i]);
    Theorem leftSubset = cut_piece_subset(wSet[i],right,i != 0,cover);
    Theorem rightSubset = cut_piece_subset(right,wSet[i],i == 0,cover);
    Theorem endFace = sub_at(outgoing,right,face,rightSubset,endRemote);
    Theorem oldCut = node_named_law("orbit-self",carrier,start[i],old_face_dart(&f,start[i],onFace[i]));
    Theorem apart = i ? separation : fol_rewrite(separation,set_disjoint_symmetric(wSet[0],wSet[1]));
    w[i] = (CuttingWord){&f,q,start[i],stop,wordsAt[i],range,wSet[i],right,i != 0,onFace[i],onFace[1-i],
      logic_and_right(records[i]),leftSubset,apart,stayed,oldCut,endRemote,endFace};
    arcs[i] = construct_cut_arc(w+i,logic_and_left(records[i]));
  }
  Theorem basis = cut_arc_decomposition(&f,wSet,arcs,cover,faceMember);
  Symbol witness = pair(q,pair(arcs[0].curve,arcs[1].curve));
  Symbol goal = get_thm(fol_evaluate(witness,fol_body(statement.y,true)))->f;
  Symbol rest = goal;
  for (unsigned i = 0; i < 4; ++i) rest = topology_application(rest,boolean.And).y;
  ThmBody properties = topology_application(rest,boolean.And);
  Symbol expected[] = {properties.x,properties.y};
  Theorem results[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol all = topology_application(topology_application(expected[i],boolean.And).y,boolean.And).y;
    Theorem avoided = cut_arc_missing_tail(w+i,all,g);
    results[i] = conjoin(arcs[i].trace,conjoin(arcs[i].ends,avoided));
  }
  Theorem output = conjoin(newPerm,conjoin(change,conjoin(conjoin(separation,cover),conjoin(basis,conjoin(results[0],results[1])))));
  Theorem result = fol_exists_intro(statement.y,witness,topology_matched(output,goal));
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  drawn_end(&scopes);
  return result;
}
