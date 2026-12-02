typedef struct {
  EarState ear;
  Symbol edge, curve, boundary, ambient, body, labels;
  Theorem family, curveProof, curveTrace, ambientEq, regionApart, regionOpen;
  Theorem regionCover, nonempty[2], closed[2], open[2], connected[2], trace[2];
} CycleState;

static Theorem cycle_singleton_trace(Symbol op, Symbol embedding, Symbol index, Symbol g) {
  Theorem def = topology_opened(op,embedding,set_singleton(index));
  ThmBody shape = topology_application(get_thm(def)->f,sets.Iunion);
  Theorem singleton = set_iunion_singleton(index,shape.y);
  return topology_exact_under(g,topology_chain(def,topology_chain(singleton,fol_value(index,shape.y))));
}

static Theorem cycle_contact(Symbol closing, Symbol ear, const EarGeometry *cut,
                             Theorem closingTrace, Theorem openOutside) {
  Symbol g = get_thm(openOutside)->x, imClose = image(closing), imEar = image(ear);
  Symbol meet = set_intersect2(imClose,imEar), ends = cut->ends;
  Symbol point = set_subset_witness(meet,ends), h = both(g,set_in(point,meet)), on = set_in(point,ends);
  Theorem member = fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(point,imClose,imEar));
  Symbol yes = both(h,on), no = both(h,neg(on));
  Theorem off = fol_rewrite_reverse(conjoin(logic_weaken(no,logic_and_right(member)),logic_and_right(logic_assume(no))),
      set_difference_membership(point,imEar,ends));
  Symbol ext = outside(cut->oldTrace);
  Theorem outsideOld = sub_at(point,cut->openTrace,ext,logic_weaken(no,openOutside),off);
  Theorem noContact = logic_and_right(fol_rewrite(outsideOld,topology_complement_member(point,cut->oldTrace)));
  Theorem contact = replace_set(point,logic_weaken(no,logic_and_left(member)),logic_weaken(no,closingTrace));
  Theorem impossible = logic_contradiction(contact,noContact,on);
  Theorem cases = logic_from_truth(h,proof_symm(bool_or_complement(on)));
  return set_subset_intro(meet,ends,logic_curry(logic_or_cases(cases,logic_and_right(logic_assume(yes)),impossible)));
}

static void cycle_boundary(CycleState *c, const Drawing *d, Symbol a, Symbol b, const EarGeometry *cut,
                           Theorem edgeEq, Theorem distinct, Theorem original) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(original)->x, p = cut->arc, close = term(require_oriented_drawn_edge(s),d->embedding,pair(b,a));
  Theorem be = topology_equal_chain(edgeEq,topology_exact_under(g,set_upair_commutative(a,b)));
  Theorem present = rewrite(original,topology_guarded_argument(sets.In,be,d->edges,false));
  Theorem vertices = topology_implication("graph-edge-vertices",d->graph,pair(b,a),conjoin(d->simple,present));
  Theorem orient = topology_implication("drawn-edge-orientation",pair(d->graph,d->embedding),pair(b,a),
      conjoin(d->proof,conjoin(present,conjoin(vertices,neg_eq_flip(a,b,distinct)))));
  Theorem edgeData = logic_and_right(orient), ends = logic_and_left(edgeData);
  Symbol x = context.Bvar0;
  Theorem closedTrace = cycle_singleton_trace(require_drawn_edge_trace_union(s),d->embedding,c->edge,g);
  Theorem move = fol_object_congruence(logic_eq_symmetry(be),image(at(ctx_lift(d->arcs),x)));
  Theorem closeToOld = topology_equal_chain(logic_and_right(edgeData),topology_equal_chain(move,logic_eq_symmetry(closedTrace)));
  Theorem outsideOld = ear_open_outside(d,cut);
  Theorem contact = cycle_contact(close,p,cut,closeToOld,outsideOld);
  Theorem left = topology_equal_chain(logic_and_right(ends),logic_eq_symmetry(logic_and_left(cut->positions)));
  Theorem right = topology_equal_chain(logic_and_left(ends),logic_eq_symmetry(logic_and_right(cut->positions)));
  Theorem endpoints = fol_object_congruence(logic_eq_congruence(boolean.Pair,logic_eq_symmetry(left),logic_eq_symmetry(right)),
      set_upair(fst(x),snd(x)));
  Theorem exactContact = rewrite(contact,topology_guarded_argument(sets.Subset,endpoints,
      set_intersect2(image(close),image(p)),true));
  c->curve = term(require_concat_curve(s),close,p);
  c->curveProof = topology_implication("arc-cycle",close,p,
      conjoin(conjoin(logic_and_left(orient),cut->arcProof),conjoin(conjoin(left,right),exactContact)));
  Theorem joined = topology_implication("concat-image",close,p,left);
  Theorem images = fol_object_congruence(logic_eq_congruence(boolean.Pair,closeToOld,cut->imageEq),
      set_union2(fst(x),snd(x)));
  Theorem extension = logic_from_truth(g,topology_truth("drawn-ear-trace-extension",pair(d->embedding,c->ear.retained),cut->path));
  c->curveTrace = topology_equal_chain(joined,topology_equal_chain(images,logic_eq_symmetry(extension)));
  c->boundary = term(require_drawn_edge_trace_union(s),d->embedding,c->ear.enlarged);
  c->ambient = outside(c->boundary);
  c->ambientEq = fol_object_congruence(c->curveTrace,outside(x));
  Theorem directions = logic_and_right(topology_implication("drawn-path-direction-supports",
      pair(d->graph,cut->path),d->embedding,c->ear.splice.path.pathProof));
  Theorem traces[] = {logic_and_right(directions),logic_and_left(directions)};
  Symbol darts[] = {pair(a,b),pair(b,a)};
  for (unsigned j = 0; j < 2; ++j) {
    Theorem first = cycle_singleton_trace(require_drawn_dart_trace_union(s),d->embedding,darts[j],g);
    Theorem alias = logic_eq_symmetry(j ? be : edgeEq);
    Theorem originalTrace = fol_object_congruence(alias,image(at(ctx_lift(d->arcs),x)));
    Theorem edgeTrace = topology_equal_chain(first,topology_equal_chain(originalTrace,logic_eq_symmetry(closedTrace)));
    Theorem unionTrace = logic_from_truth(g,topology_truth("drawn-dart-trace-union",d->embedding,
        pair(c->ear.piece[j],c->ear.dir[j])));
    Theorem change = fol_object_congruence(logic_eq_congruence(boolean.Pair,edgeTrace,traces[j]),set_union2(fst(x),snd(x)));
    c->trace[j] = topology_equal_chain(unionTrace,topology_equal_chain(change,logic_eq_symmetry(extension)));
  }
}

static Theorem cycle_region_subset(const CycleState *c, unsigned j, Symbol g) {
  Symbol u = c->ear.region[0], v = c->ear.region[1];
  Theorem inclusion = logic_from_truth(g,proof_equation(set_union_inclusion(u,v,j != 0)));
  return rewrite(inclusion,topology_guarded_argument(sets.Subset,logic_weaken(g,c->regionCover),c->ear.region[j],true));
}

static Theorem cycle_region_cap(const CycleState *c, unsigned j) {
  Symbol g = get_thm(c->closed[j])->x, side = c->ear.region[j], meet = set_intersect2(closure(side),c->ambient);
  Symbol point = set_subset_witness(meet,side), h = both(g,set_in(point,meet));
  Theorem member = fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(point,closure(side),c->ambient));
  Theorem offTrace = logic_and_right(fol_rewrite(logic_and_right(member),topology_complement_member(point,c->boundary)));
  Theorem inUnion = replace_set(point,logic_and_left(member),logic_weaken(h,c->closed[j]));
  Theorem options = fol_rewrite(inUnion,set_union2_membership(point,side,c->boundary));
  Symbol yes = both(h,set_in(point,side)), no = both(h,set_in(point,c->boundary));
  Theorem first = logic_and_right(logic_assume(yes));
  Theorem second = logic_contradiction(logic_and_right(logic_assume(no)),logic_weaken(no,offTrace),set_in(point,side));
  return set_subset_intro(meet,side,logic_curry(logic_or_cases(options,first,second)));
}

static Theorem cycle_region_roots(const CycleState *c, unsigned j) {
  Symbol g = get_thm(c->regionCover)->x, side = c->ear.region[j], x = context.Bvar0, ambient = c->ambient;
  Symbol all = quant_all_implies(set_in(x,ctx_lift(side)),both(set_in(x,ctx_lift(ambient)),
      eq_value(path_component_at(x,ctx_lift(ambient)),ctx_lift(side))));
  Symbol point = fol_witness(all,false), h = both(g,set_in(point,side));
  Theorem member = logic_and_right(logic_assume(h)), bound = cycle_region_subset(c,j,h);
  Theorem inAmbient = sub_at(point,side,ambient,bound,member);
  Theorem last = conjoin(bound,conjoin(member,logic_weaken(h,cycle_region_cap(c,j))));
  Theorem region = conjoin(logic_weaken(h,c->open[j]),conjoin(logic_weaken(h,c->connected[j]),last));
  Theorem actual = topology_implication("open-region-path-component",pair(side,point),ambient,
      conjoin(logic_weaken(h,c->regionOpen),region));
  return fol_all_intro(all,logic_curry(conjoin(inAmbient,actual)));
}

static void cycle_regions(CycleState *c) {
  DefinitionState *s = topology_state;
  Symbol x = context.Bvar0, exterior = outside(image(c->curve));
  Theorem exists = topology_implication("jordan-curve",c->curve,c->curve,c->curveProof);
  Symbol sides = fol_witness(get_thm(exists)->y,true);
  Theorem regionData = fol_exists_eliminate(exists);
  Theorem exact = topology_implication("jordan-common-boundary",c->curve,sides,conjoin(c->curveProof,regionData));
  Theorem details = fol_rewrite(regionData,topology_opened(require_two_plane_components(s),exterior,sides));
  Theorem opens = logic_and_left(details), more = logic_and_right(details);
  Theorem connected = logic_and_left(more), rest = logic_and_right(more);
  Theorem nonempty = logic_and_left(rest), last = logic_and_right(rest);
  c->ear.region[0] = fst(sides);
  c->ear.region[1] = snd(sides);
  c->regionCover = topology_equal_chain(logic_and_right(last),c->ambientEq);
  c->regionApart = logic_and_left(last);
  c->regionOpen = topology_implication("open-union",c->ear.region[0],c->ear.region[1],opens);
  c->regionOpen = rewrite(c->regionOpen,fol_predicate_congruence(c->regionCover,unary(require_plane_open(s),x)));
  for (unsigned j = 0; j < 2; ++j) {
    c->open[j] = j ? logic_and_right(opens) : logic_and_left(opens);
    c->connected[j] = j ? logic_and_right(connected) : logic_and_left(connected);
    c->nonempty[j] = j ? logic_and_right(nonempty) : logic_and_left(nonempty);
    Theorem cl = j ? logic_and_right(exact) : logic_and_left(exact);
    c->closed[j] = topology_equal_chain(cl,topology_guarded_argument(sets.Union2,c->curveTrace,c->ear.region[j],true));
  }
}

static Theorem cycle_face_cases(const CycleState *c, Symbol face, Theorem live) {
  const Symbol *child = c->ear.child;
  Theorem inPair = replace_set(face,live,logic_weaken(get_thm(live)->x,c->family));
  return fol_rewrite(inPair,set_upair_membership(face,child[0],child[1]));
}

static Theorem cycle_region_value(const CycleState *c, Symbol face, unsigned j, Theorem faceEq) {
  const EarState *s = &c->ear;
  Symbol tag = eq_value(face,s->child[0]);
  Theorem test = ear_label_needle(s,face,j,faceEq);
  return bool_implication_transitive(test,topology_paste_selection(tag,s->region[0],s->region[1],j == 0));
}

static Theorem cycle_apart_regions(const CycleState *c) {
  Symbol g = get_thm(c->regionApart)->x, a = c->ear.region[0], b = c->ear.region[1];
  Symbol p = set_nonempty_witness(a), h = both(g,eq_value(a,b));
  Theorem member = apply(logic_weaken(h,c->nonempty[0]),set_nonempty_member(a));
  Theorem off = dir_no_point(a,b,p,logic_weaken(h,c->regionApart),member);
  Theorem inside = replace_set(p,member,logic_and_right(logic_assume(h)));
  return topology_negate_after_contradiction(refute(inside,off));
}

static Theorem cycle_labels_injective(const CycleState *c) {
  DefinitionState *st = topology_state;
  const EarState *s = &c->ear;
  Symbol g = get_thm(s->input)->x;
  Symbol all = fun_graph_injectivity_predicate(s->faces,c->body);
  Symbol q = fol_witness(all,false), face[] = {fst(q),snd(q)};
  ThmBody detail = topology_application(get_thm(fol_evaluate(q,fol_body(all,false)))->f,boolean.Impl);
  ThmBody row = topology_application(detail.y,boolean.Impl);
  Symbol h = both(both(g,detail.x),row.x);
  Theorem members = topology_matched(logic_extract(h,detail.x),both(set_in(face[0],s->faces),set_in(face[1],s->faces)));
  Theorem xCases = cycle_face_cases(c,face[0],logic_and_left(members)), branches[2];
  Theorem regionApart = cycle_apart_regions(c);
  for (unsigned i = 0; i < 2; ++i) {
    Symbol k = both(h,eq_value(face[0],s->child[i]));
    Theorem first = logic_and_right(logic_assume(k));
    Theorem valX = cycle_region_value(c,face[0],i,first);
    Theorem yCases = cycle_face_cases(c,face[1],logic_weaken(k,logic_and_right(members))), results[2];
    for (unsigned j = 0; j < 2; ++j) {
      Symbol l = both(k,eq_value(face[1],s->child[j]));
      Theorem second = logic_and_right(logic_assume(l));
      if (i == j) {
        results[j] = topology_equal_chain(logic_weaken(l,first),logic_eq_symmetry(second));
      } else {
        Theorem valY = cycle_region_value(c,face[1],j,second);
        Theorem agree = topology_equal_chain(logic_eq_symmetry(logic_weaken(l,valX)),
            topology_equal_chain(logic_extract(l,row.x),valY));
        if (i)
          agree = logic_eq_symmetry(agree);
        results[j] = logic_contradiction(agree,logic_weaken(l,regionApart),eq_value(face[0],face[1]));
      }
    }
    branches[i] = logic_or_cases(yCases,results[0],results[1]);
  }
  Theorem pointwise = logic_or_cases(xCases,branches[0],branches[1]);
  Theorem universal = fol_all_intro(all,logic_curry(logic_curry(topology_matched(pointwise,row.y))));
  FolFold scopes[2];
  fol_unfold_begin(scopes,require_function(st));
  fol_unfold_begin(scopes+1,require_injective_function(st));
  Theorem result = bool_implication_transitive(universal,fun_graph_injective(st,s->faces,c->body));
  result = topology_matched(result,unary(require_injective_function(st),c->labels));
  fol_fold_end(scopes+1);
  fol_fold_end(scopes);
  return result;
}

static Theorem cycle_labels_geometry(const CycleState *c, Symbol all) {
  DefinitionState *st = topology_state;
  const EarState *s = &c->ear;
  Symbol g = get_thm(s->input)->x, face = fol_witness(all,false), drawing = s->splice.face.drawing.embedding;
  ThmBody row = topology_application(get_thm(fol_evaluate(face,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x), x = context.Bvar0;
  Theorem live = topology_matched(logic_and_right(logic_assume(h)),set_in(face,s->faces));
  Theorem cases = cycle_face_cases(c,face,live), options[2];
  ThmBody local = topology_application(row.y,boolean.And), tail = topology_application(local.y,boolean.And);
  ThmBody last = topology_application(tail.y,boolean.And);
  for (unsigned j = 0; j < 2; ++j) {
    Symbol k = both(h,eq_value(face,s->child[j]));
    Theorem same = logic_and_right(logic_assume(k));
    Theorem evaluation = topology_finite_label_value(s->faces,c->body,face,logic_weaken(k,live));
    Theorem value = topology_equal_chain(evaluation,cycle_region_value(c,face,j,same));
    Theorem trace = topology_equal_chain(topology_guarded_argument(require_drawn_dart_trace_union(st),same,drawing,true),
        logic_weaken(k,c->trace[j]));
    Theorem realization = topology_equal_chain(logic_weaken(k,c->curveTrace),logic_eq_symmetry(trace));
    Symbol inner = get_thm(fol_evaluate(c->curve,fol_body(last.y,true)))->f;
    Theorem curve = fol_exists_intro(last.y,c->curve,topology_matched(conjoin(logic_weaken(k,c->curveProof),realization),inner));
    Theorem coordinates = logic_eq_congruence(boolean.Pair,logic_eq_symmetry(value),logic_eq_symmetry(trace));
    Symbol closed = eq_value(closure(fst(x)),set_union2(fst(x),snd(x)));
    Theorem cl = rewrite(logic_weaken(k,c->closed[j]),fol_predicate_congruence(coordinates,closed));
    Theorem nonempty = rewrite(logic_weaken(k,c->nonempty[j]),
        fol_predicate_congruence(logic_eq_symmetry(value),neg(eq_value(x,boolean.False))));
    Symbol ambient = ctx_lift(ctx_lift(c->ambient));
    Symbol rooted = quant_all_implies(set_in(x,ctx_lift(x)),both(set_in(x,ambient),
        eq_value(path_component_at(x,ambient),ctx_lift(x))));
    Theorem roots = rewrite(logic_weaken(k,cycle_region_roots(c,j)),fol_predicate_congruence(logic_eq_symmetry(value),rooted));
    options[j] = topology_matched(conjoin(nonempty,conjoin(roots,conjoin(cl,curve))),row.y);
  }
  return fol_all_intro(all,logic_curry(logic_or_cases(cases,options[0],options[1])));
}

static Theorem cycle_labels_cover(const CycleState *c, Symbol all) {
  const EarState *s = &c->ear;
  Symbol g = get_thm(s->input)->x, point = fol_witness(all,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(point,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x);
  Theorem live = topology_matched(logic_and_right(logic_assume(h)),set_in(point,c->ambient));
  Theorem inPart = replace_set(point,live,logic_eq_symmetry(logic_weaken(h,c->regionCover)));
  Theorem options = fol_rewrite(inPart,set_union2_membership(point,s->region[0],s->region[1])), choices[2];
  for (unsigned j = 0; j < 2; ++j) {
    Symbol k = both(h,set_in(point,s->region[j])), face = s->child[j];
    Theorem member = logic_weaken(k,s->childMembers[j]);
    Theorem read = topology_finite_label_value(s->faces,c->body,face,member);
    Theorem value = topology_equal_chain(read,cycle_region_value(c,face,j,eq_under(k,face)));
    choices[j] = ear_label_cover_entry(row.y,point,face,member,logic_and_right(logic_assume(k)),value);
  }
  return fol_all_intro(all,logic_curry(logic_or_cases(options,choices[0],choices[1])));
}

static Theorem cycle_singleton_count(Symbol object, Symbol g) {
  Symbol single = set_singleton(object);
  Theorem finite = logic_from_truth(g,topology_cardinal_truth("finite-singleton",object,object));
  Theorem count = ear_cardinal("finite-cardinality",single,single,finite);
  return topology_equal_chain(count,logic_from_truth(g,topology_cardinal_truth("cardinality-singleton",object,object)));
}

static Theorem cycle_pair_count(Symbol a, Symbol b, Theorem apart) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(apart)->x, first = set_singleton(a), second = set_singleton(b), join = set_union2(first,second);
  Theorem finite = logic_from_truth(g,topology_cardinal_truth("finite-singleton",a,a));
  Theorem absent = fol_rewrite_reverse(neg_eq_flip(a,b,apart),proof_diagonal_congruence(boolean.Not,set_singleton_membership(b,a)));
  Theorem insert = ear_cardinal("finite-insert",first,b,conjoin(finite,absent));
  Theorem count = ear_cardinal("finite-cardinality",join,join,logic_and_left(insert));
  Symbol succ = require_successor(s), nc = require_nat_cardinality(s);
  Theorem alias = fol_object_congruence(topology_exact_under(g,proof_symm(set_union_singletons(a,b))),unary(nc,context.Bvar0));
  Theorem one = logic_from_truth(g,topology_cardinal_truth("cardinality-singleton",a,a));
  Theorem next = fol_object_congruence(one,unary(succ,context.Bvar0));
  return topology_equal_chain(alias,topology_equal_chain(count,topology_equal_chain(logic_and_right(insert),
      topology_equal_chain(next,topology_exact_under(g,arithmetic_successor_one(s))))));
}

static Theorem cycle_add_fact(const char *name, Symbol left, Symbol right, Symbol g) {
  const DefinitionChallenge *law = arithmetic_challenge(name);
  Symbol op = definition_require(topology_state,&law->recipe);
  Theorem t = require_arithmetic_theorem(topology_state,law);
  Theorem exact = topology_chain(proof_equation(t),topology_opened(op,X,Y));
  return logic_from_truth(g,proof_template_instantiate(exact,left,right));
}

static Theorem cycle_euler_count(const CycleState *c, Symbol a, Symbol b, Theorem edgeEq, Theorem apart) {
  DefinitionState *s = topology_state;
  const EarState *e = &c->ear;
  const DrawnPath *p = &e->splice.path.path;
  Symbol g = get_thm(apart)->x, graph = e->splice.face.drawing.graph, path = snd(e->splice.path.input);
  Symbol n = p->n, last = step_index(n), one = boolean.True, two = sets.Two;
  Symbol nc = require_nat_cardinality(s), add = require_integer_add(s), addNat = require_integer_nat_add(s);
  Theorem pre = logic_and_right(logic_and_right(logic_and_right(e->input)));
  Theorem increments = topology_implication("drawn-ear-size-increments",pair(graph,e->retained),path,
      conjoin(logic_and_left(e->input),conjoin(e->retainedSubset,pre)));
  Theorem oldSupport = topology_equal_chain(logic_from_truth(g,topology_walk_set_truth("singleton-union",c->edge,c->edge)),edgeEq);
  Theorem oldV = topology_equal_chain(fol_object_congruence(oldSupport,unary(nc,context.Bvar0)),cycle_pair_count(a,b,apart));
  Theorem oldE = cycle_singleton_count(c->edge,g);
  Theorem lastIndex = topology_walk_next_as_successor(n,p->natural);
  Theorem lastNatural = rewrite(p->indexNatural,fol_predicate_congruence(logic_eq_symmetry(lastIndex),
      unary(require_natural(s),context.Bvar0)));
  Theorem vertices = topology_equal_chain(logic_and_left(increments),topology_guarded_argument(addNat,oldV,n,false));
  vertices = topology_equal_chain(vertices,logic_eq_symmetry(ear_int_add_natural(two,n,p->natural)));
  Theorem edges = topology_equal_chain(logic_and_right(increments),topology_guarded_argument(addNat,oldE,last,false));
  edges = topology_equal_chain(edges,logic_eq_symmetry(ear_int_add_natural(one,last,lastNatural)));
  Theorem next = topology_equal_chain(lastIndex,arithmetic_natural_successor_add(s,p->natural));
  Theorem edgeForm = topology_equal_chain(edges,topology_guarded_argument(add,next,one,true));
  Symbol zero = boolean.False;
  Theorem zeroNatural = logic_from_truth(g,topology_walk_set_truth("nat-zero",zero,zero));
  Theorem succNatural = topology_walk_set_apply("nat-successor",zero,zero,zeroNatural);
  Theorem oneNatural = fol_rewrite(succNatural,proof_diagonal_congruence(require_natural(s),arithmetic_successor_zero(s)));
  Theorem expandedTwo = topology_equal_chain(logic_eq_symmetry(topology_exact_under(g,arithmetic_successor_one(s))),
      arithmetic_natural_successor_add(s,oneNatural));
  Theorem commute = cycle_add_fact("int-add-comm",two,n,g);
  Theorem expanded = topology_guarded_argument(add,expandedTwo,n,true);
  Theorem regroup = logic_eq_symmetry(cycle_add_fact("int-add-assoc",pair(n,one),one,g));
  Theorem swapped = cycle_add_fact("int-add-comm",term(add,n,one),one,g);
  Theorem vertexForm = topology_equal_chain(vertices,topology_equal_chain(commute,topology_equal_chain(expanded,
      topology_equal_chain(regroup,swapped))));
  Theorem same = topology_equal_chain(vertexForm,logic_eq_symmetry(edgeForm));
  Theorem faceCount = topology_equal_chain(fol_object_congruence(c->family,unary(nc,context.Bvar0)),
      cycle_pair_count(e->child[0],e->child[1],e->apartFaces));
  Symbol w = context.Bvar0;
  return fol_object_congruence(logic_eq_congruence(boolean.Pair,same,faceCount),term(add,fst(w),snd(w)));
}

static Theorem drawn_cycle_face_state(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"drawn-cycle-dart-map","drawn-path-realization","drawn-ear-trace-extension",
    "drawn-dart-trace-union","drawn-path-direction-supports","drawn-edge-orientation","graph-edge-vertices",
    "arc-compact","arc-cycle","concat-image","jordan-curve","jordan-common-boundary","open-union",
    "open-region-path-component","drawn-ear-size-increments"};
  const char *setsNeeded[] = {"nat-member","nat-successor","ordinal-successor-comparison","successor-membership","nat-zero"};
  const char *cardinals[] = {"finite-singleton","finite-insert","finite-cardinality","cardinality-singleton"};
  const char *arithmetic[] = {"int-add-natural","int-add-assoc","int-add-comm"};
  for (unsigned j = 0; j < sizeof names / sizeof *names; ++j)
    require_topology_theorem(s,jordan_challenge(names[j]));
  for (unsigned j = 0; j < sizeof setsNeeded / sizeof *setsNeeded; ++j)
    require_set_theory_theorem(s,set_theory_challenge(setsNeeded[j]));
  for (unsigned j = 0; j < sizeof cardinals / sizeof *cardinals; ++j)
    require_cardinal_theorem(s,cardinal_challenge(cardinals[j]));
  for (unsigned j = 0; j < sizeof arithmetic / sizeof *arithmetic; ++j)
    require_arithmetic_theorem(s,arithmetic_challenge(arithmetic[j]));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator operators[] = {{require_finite_graph(s),0,1},{require_simple_graph(s),0,1},{require_graph_edge_on(s),0,2},
    {require_finite(s),0,1},{require_drawn_ear(s),0,2},{require_drawn_path_edges(s),0,1},{require_drawn_darts(s),0,2},
    {require_is_finite_map(s),0,1},{require_drawn_face_walk_state(s),0,2},{require_orbit_family(s),0,2},
    {require_finite_orbit(s),0,2},{require_drawn_edge_trace_union(s),0,2},{require_drawn_dart_trace_union(s),0,2},
    {require_plane_compact(s),0,1},{require_plane_open(s),0,1},{require_plane_connected(s),0,1},
    {require_plane_complement(s),0,1},{require_plane_closure(s),0,1},{require_path_component(s),0,2},
    {require_simple_closed_curve(s),0,1},{require_two_plane_components(s),0,2},{require_concat_curve(s),0,2},
    {require_intersection(s),0,2},{require_select(s),2,2},{require_nat_cardinality(s),0,1},
    {require_cardinality(s),0,1},{require_integer_add(s),0,2},{require_integer_nat_add(s),0,2},
    {sets.Union2,0,2},{sets.Disjoint,0,2},{sets.Image,2,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-cycle-face-state");
  Symbol g = statement.x, graph = fst(X), embedding = snd(X), edge = fst(Y), path = snd(Y), n = fst(path), seq = snd(path);
  Theorem given = logic_assume(g), tail = logic_and_right(given), data = logic_and_right(tail);
  Theorem embed = logic_and_left(tail), original = logic_and_left(data);
  Drawing drawing = drawing_view(graph,embedding,embed);
  CycleState c = {.edge=edge,.ear={.input=given,.retained=set_singleton(edge),.added=unary(require_drawn_path_edges(s),path)}};
  EarState *e = &c.ear;
  e->enlarged = set_union2(e->retained,e->added);
  e->retainedSubset = apply(original,set_singleton_subset_member(edge,drawing.edges));
  e->splice.face.drawing = drawing;
  Theorem ear = fol_rewrite(logic_and_right(data),topology_opened(require_drawn_ear(s),pair(graph,e->retained),path));
  Theorem pathProof = logic_and_left(ear), parts = logic_and_right(ear);
  e->splice.path.input = pair(graph,path);
  e->splice.path.path = path_index_view(e->splice.path.input,pathProof);
  e->splice.path.pathProof = pathProof;
  Theorem mapExists = topology_implication("drawn-cycle-dart-map",X,Y,given);
  Symbol map = fol_witness(get_thm(mapExists)->y,true);
  Theorem traits = fol_exists_eliminate(mapExists), rest = logic_and_right(traits);
  Theorem rows = logic_and_right(rest), simple = logic_and_right(rows), ends = logic_and_right(simple);
  Theorem edgeData = logic_and_left(ends), faceData = logic_and_right(ends);
  Theorem edgeEq = logic_and_left(edgeData), distinct = logic_and_right(edgeData);
  c.family = logic_and_left(faceData);
  e->apartFaces = logic_and_right(faceData);
  e->faces = term(require_orbit_family(s),fst(map),snd(snd(snd(map))));
  Theorem realization = topology_implication("drawn-path-realization",X,path,conjoin(embed,pathProof));
  Symbol p = fol_witness(get_thm(realization)->y,true), oldTrace = term(require_drawn_edge_trace_union(s),embedding,e->retained);
  Theorem realized = fol_exists_eliminate(realization), placed = logic_and_right(realized);
  Symbol endpoints = set_upair(at(p,boolean.False),at(p,boolean.True));
  const DrawnPath *word = &e->splice.path.path;
  EarGeometry cut = {e->retained,path,n,seq,p,oldTrace,set_difference(image(p),endpoints),endpoints,
      e->retainedSubset,word->natural,word->edgeFacts,logic_and_right(logic_and_right(parts)),logic_and_left(parts),
      logic_and_left(realized),logic_and_right(placed),logic_and_left(placed)};
  Symbol a = at(seq,boolean.False), b = at(seq,step_index(n)), darts[] = {pair(a,b),pair(b,a)};
  for (unsigned j = 0; j < 2; ++j) {
    e->piece[j] = set_singleton(darts[j]);
    e->dir[j] = path_direction_set(word,j == 0);
    e->child[j] = set_union2(e->piece[j],e->dir[j]);
  }
  for (unsigned j = 0; j < 2; ++j) {
    Theorem inPair = subarc_pair_member(e->child[j],e->child[0],e->child[1],eq_under(g,e->child[j]),j != 0);
    e->childMembers[j] = replace_set(e->child[j],inPair,logic_eq_symmetry(c.family));
  }
  cycle_boundary(&c,&drawing,a,b,&cut,edgeEq,distinct,original);
  cycle_regions(&c);
  Symbol x = context.Bvar0;
  c.body = ite(eq_value(x,ctx_lift(e->child[0])),ctx_lift(e->region[0]),ctx_lift(e->region[1]));
  c.labels = fun_graph(s,e->faces,c.body);
  Symbol witness = pair(map,c.labels);
  Theorem open = topology_opened(require_drawn_face_walk_state(s),pair(X,e->enlarged),witness);
  Symbol duties = get_thm(open)->f;
  for (unsigned j = 0; j < 5; ++j)
    duties = topology_application(duties,boolean.And).y;
  ThmBody labels = topology_application(duties,boolean.And), more = topology_application(labels.y,boolean.And);
  ThmBody geometry = topology_application(more.y,boolean.And);
  Theorem dom = logic_from_truth(g,proof_equation(fun_graph_domain(s,e->faces,c.body)));
  Theorem domainOp = topology_opened(require_function_domain(s),c.labels,c.labels);
  dom = fol_rewrite_reverse(dom,proof_congruence(equality_axioms.Eq,domainOp,proof_refl(e->faces)));
  Theorem injected = cycle_labels_injective(&c);
  Theorem labelGeo = cycle_labels_geometry(&c,geometry.x), cover = cycle_labels_cover(&c,geometry.y);
  Theorem labelsReady = conjoin(injected,conjoin(dom,conjoin(labelGeo,cover)));
  Theorem retained = ear_edges_retained(e);
  Theorem packing = conjoin(retained,conjoin(logic_and_left(traits),conjoin(logic_and_left(rest),
      conjoin(logic_and_left(rows),conjoin(logic_and_left(simple),labelsReady)))));
  Theorem ready = fol_rewrite_reverse(topology_matched(packing,get_thm(open)->f),open);
  Theorem count = cycle_euler_count(&c,a,b,edgeEq,distinct);
  Symbol goal = get_thm(fol_evaluate(witness,fol_body(statement.y,true)))->f;
  Theorem result = fol_exists_intro(statement.y,witness,topology_matched(conjoin(ready,count),goal));
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  drawn_end(&scopes);
  return result;
}
