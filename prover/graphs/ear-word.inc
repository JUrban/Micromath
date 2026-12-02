static Theorem index_last_view(const VertexWord *w, Symbol g) {
  Theorem natural = word_list_fact("list-length-natural",w->word,w->word,g);
  return topology_walk_set_apply("nat-predecessor",w->length,w->length,
      together(natural,logic_weaken(g,w->nonempty)));
}

static Theorem word_end_value(const VertexWord *w, Symbol g, Theorem predecessor) {
  Symbol i = set_bigunion(w->length);
  Theorem last = word_list_law("list-last-at-index",pair(w->word,i),boolean.False,
      together(logic_and_left(predecessor),logic_eq_symmetry(logic_and_right(predecessor))));
  Theorem raw = topology_guarded_argument(require_graph_apply(topology_state),logic_weaken(g,w->normal),i,false);
  return topology_equal_chain(last,raw);
}

static Theorem word_index_cases(const VertexWord *w, Symbol j, Theorem member, Theorem predecessor) {
  Symbol last = set_bigunion(w->length), g = get_thm(member)->x;
  Theorem view = logic_eq_symmetry(logic_weaken(g,logic_and_right(predecessor)));
  Theorem typed = word_rewrite_member(j,member,view);
  return fol_rewrite(typed,topology_exact_truth(topology_walk_set_truth("successor-membership",last,j)));
}

static Theorem word_contact_intersection(const VertexWord *w, Symbol set, Theorem lastIn, Theorem before) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(lastIn)->x, common = set_intersect2(w->image,set), one = set_singleton(w->last);
  Symbol x = set_subset_witness(common,one), h = both(g,set_in(x,common)), i;
  Theorem bothSets = fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(x,w->image,set));
  Theorem original = word_rewrite_member(x,logic_and_left(bothSets),logic_eq_symmetry(word_normal_image(w,h)));
  Theorem witness = list_range_witness(s,w->word,x,original,&i), first = logic_and_left(witness);
  Theorem read = topology_equal_chain(logic_and_right(witness),
      topology_guarded_argument(require_graph_apply(s),logic_weaken(h,w->normal),i,false));
  Theorem pred = index_last_view(w,h), tag = word_index_cases(w,i,first,pred);
  ThmBody shape = topology_application(get_thm(tag)->y,boolean.Or);
  Symbol early = both(h,shape.x), late = both(h,shape.y);
  Theorem noContact = every_at(before,i,logic_and_right(logic_assume(early)));
  Theorem here = change(logic_weaken(early,logic_and_right(bothSets)),
      topology_guarded_argument(sets.In,logic_weaken(early,read),set,false));
  Theorem impossible = logic_contradiction(here,topology_matched(noContact,neg(get_thm(here)->y)),set_in(x,one));
  Theorem end = word_end_value(w,late,logic_weaken(late,pred));
  Theorem requested = topology_guarded_argument(require_graph_apply(s),logic_and_right(logic_assume(late)),w->word,true);
  Theorem eq = topology_equal_chain(logic_weaken(late,read),topology_equal_chain(requested,logic_eq_symmetry(end)));
  Theorem atEnd = fol_rewrite_reverse(eq,set_singleton_membership(x,w->last));
  Theorem forward = set_subset_intro(common,one,logic_curry(logic_or_cases(tag,impossible,atEnd)));

  Symbol y = set_subset_witness(one,common), k = both(g,set_in(y,one));
  Theorem member = fol_rewrite(logic_and_right(logic_assume(k)),set_singleton_membership(y,w->last));
  Theorem lastRange = word_last_member(w,k);
  Theorem value = logic_eq_symmetry(member);
  Theorem inWord = change(lastRange,topology_guarded_argument(sets.In,value,w->image,false));
  Theorem inTarget = change(logic_weaken(k,lastIn),topology_guarded_argument(sets.In,value,set,false));
  Theorem meeting = fol_rewrite_reverse(together(inWord,inTarget),set_intersection_membership(y,w->image,set));
  Theorem reverse = set_subset_intro(one,common,logic_curry(meeting));
  return fol_rewrite(together(forward,reverse),set_extensionality(common,one));
}

static Theorem avoid_retained_link(Symbol kept, Symbol atTail, Symbol atHead, Theorem outside) {
  Symbol g = get_thm(outside)->x, edge = set_upair(atTail,atHead), h = both(g,set_in(edge,kept));
  Theorem old = edge_gives_old_vertex(kept,edge,atTail,atHead,0,logic_and_right(logic_assume(h)),topology_exact_under(h,proof_refl(edge)));
  Theorem contradicted = logic_contradiction(old,topology_matched(logic_weaken(h,outside),neg(get_thm(old)->y)),boolean.False);
  return topology_negate_after_contradiction(contradicted);
}

static Theorem word_fresh_path(const VertexWord *w, Symbol kept, Symbol rel, Theorem before) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(before)->x, len = w->length, succ = require_successor(s);
  Theorem definition = topology_opened(require_list_path(s),w->word,rel);
  Symbol all = get_thm(definition)->f, i = fol_witness(all,false), next = unary(succ,i);
  ThmBody row = topology_application(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x);
  Theorem bounds = topology_matched(logic_and_right(logic_assume(h)),both(set_in(i,len),set_in(next,len)));
  Theorem pred = index_last_view(w,h), cases = word_index_cases(w,i,logic_and_left(bounds),pred);
  ThmBody option = topology_application(get_thm(cases)->y,boolean.Or);
  Symbol early = both(h,option.x), late = both(h,option.y), active = set_bigunion(kept);
  Theorem lastEq = logic_and_right(logic_assume(late));
  Theorem impossibleNext = topology_equal_chain(fol_object_congruence(lastEq,unary(succ,context.Bvar0)),
      logic_weaken(late,logic_and_right(pred)));
  Theorem impossible = change(logic_weaken(late,logic_and_right(bounds)),
      topology_guarded_argument(sets.In,impossibleNext,len,false));
  Theorem noSelf = logic_from_truth(late,topology_walk_set_truth("membership-irreflexive",len,len));
  Symbol off = neg(set_in(value(w->word,i),active));
  Theorem fail = logic_contradiction(impossible,topology_matched(noSelf,neg(get_thm(impossible)->y)),off);
  Theorem outside = every_at(before,i,logic_and_right(logic_assume(early)));
  outside = logic_or_cases(cases,topology_matched(outside,off),fail);
  Symbol graph = unary(require_to_list(s),w->word), a = value(graph,i), b = value(graph,next);
  Theorem raw = topology_guarded_argument(require_graph_apply(s),logic_eq_symmetry(logic_weaken(h,w->normal)),i,false);
  outside = change(outside,fol_object_congruence(raw,neg(set_in(context.Bvar0,ctx_lift(active)))));
  Theorem missing = avoid_retained_link(kept,a,b,outside);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(topology_matched(missing,row.y))),definition);
}

static Theorem word_meets_active(const VertexWord *tail, Symbol active, Symbol a,
                                 Theorem aOld, Theorem contact) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(contact)->x, singleton = set_singleton(a), x = context.Bvar0;
  Theorem consImage = topology_exact_under(g,list_cons_image(s,a,tail->word));
  Theorem move = topology_guarded_argument(sets.Union2,word_normal_image(tail,g),singleton,true);
  Theorem image = topology_equal_chain(consImage,move);
  Theorem withOld = topology_guarded_argument(require_intersection(s),image,active,false);
  Theorem distribute = topology_exact_under(g,set_lattice_distributive(false,singleton,tail->image,active));
  Theorem first = apply_law(set_singleton_subset_member(a,active),aOld);
  Theorem cap = fol_rewrite(first,set_subset_intersection(singleton,active));
  Theorem pieces = fol_object_congruence(logic_eq_congruence(boolean.Pair,cap,contact),set_union2(fst(x),snd(x)));
  Theorem eq = topology_equal_chain(withOld,topology_equal_chain(distribute,pieces));
  return topology_equal_chain(eq,topology_exact_under(g,set_union_singletons(a,tail->last)));
}

typedef struct {
  Symbol graph, vertices, edges, kept, active, rel, outcome;
  Symbol old[2];
  Theorem simple, two, activeSubset, oldAt[2], oldApart;
} GraphEar;

static Theorem ear_word_out(const GraphEar *e, const VertexWord *w, Theorem aIn, Theorem bIn, Theorem apart,
                            Theorem meets, Theorem fresh, Theorem ends) {
  Theorem pairEnds = word_ends_parts(w,ends);
  Theorem first = logic_eq_symmetry(logic_and_left(pairEnds)), last = logic_eq_symmetry(logic_and_right(pairEnds));
  aIn = change(aIn,topology_guarded_argument(sets.In,first,e->active,false));
  bIn = change(bIn,topology_guarded_argument(sets.In,last,e->active,false));
  Symbol p = context.Bvar0;
  Theorem update = fol_object_congruence(logic_eq_congruence(boolean.Pair,first,last),neg(eq_value(fst(p),snd(p))));
  apart = change(apart,update);
  Theorem endpointSet = fol_object_congruence(logic_eq_congruence(boolean.Pair,first,last),set_upair(fst(p),snd(p)));
  meets = topology_equal_chain(meets,endpointSet);
  Symbol property = get_thm(fol_evaluate(w->word,fol_body(e->outcome,true)))->f;
  Theorem facts = together(word_as_predicate(w),together(aIn,together(bIn,together(apart,together(meets,fresh)))));
  return fol_exists_intro(e->outcome,w->word,topology_matched(facts,property));
}

static Theorem singleton_word_image(Symbol v, Symbol g) {
  DefinitionState *s = topology_state;
  Symbol one = set_singleton(v), z = boolean.False;
  Theorem raw = topology_exact_under(g,list_cons_image(s,v,z));
  Theorem alias = topology_guarded_argument(sets.Union2,four_color_empty_list_image(s,g),one,true);
  return topology_equal_chain(raw,topology_equal_chain(alias,topology_exact_under(g,set_union_empty_right(one))));
}

static Theorem graph_chord_ear(const GraphEar *e, Symbol a, Symbol b, Theorem aOld, Theorem bOld,
                               Theorem distinct, Theorem missing, Theorem edge) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(edge)->x, active = e->active;
  Theorem given = together(logic_weaken(g,e->simple),edge);
  Theorem typed = topology_implication("graph-edge-vertices",e->graph,pair(a,b),given);
  Theorem baseEnds, ends;
  VertexWord seed = word_singleton(e->graph,b,logic_and_right(typed),&baseEnds);
  Theorem seedParts = word_ends_parts(&seed,baseEnds);
  Theorem image = singleton_word_image(b,g);
  Symbol test = set_in(a,seed.image), bad = both(g,test);
  Theorem member = word_rewrite_member(a,logic_and_right(logic_assume(bad)),logic_weaken(bad,image));
  Theorem same = fol_rewrite(member,set_singleton_membership(a,b));
  Theorem impossible = logic_contradiction(same,topology_matched(logic_weaken(bad,distinct),neg(get_thm(same)->y)),boolean.False);
  Theorem distinctWord = topology_negate_after_contradiction(impossible);
  Theorem front = topology_guarded_argument(sets.In,fol_object_congruence(logic_eq_symmetry(logic_and_left(seedParts)),
      set_upair(ctx_lift(a),context.Bvar0)),e->edges,false);
  VertexWord path = word_prepend(&seed,a,logic_and_left(typed),distinctWord,change(edge,front),&ends);
  Theorem noOld = fol_object_congruence(logic_eq_symmetry(logic_and_left(seedParts)),
      neg(set_in(set_upair(ctx_lift(a),context.Bvar0),ctx_lift(e->kept))));
  Theorem fresh = word_cons_path(&seed,a,e->rel,four_color_single_list_path(s,e->rel,b,g),change(missing,noOld));
  Theorem selected = apply_law(set_singleton_subset_member(b,active),bOld);
  Theorem cap = fol_rewrite(selected,set_subset_intersection(set_singleton(b),active));
  Theorem atTail = topology_guarded_argument(require_intersection(s),image,active,false);
  Theorem root = topology_equal_chain(atTail,cap);
  root = topology_equal_chain(root,fol_object_congruence(logic_eq_symmetry(logic_and_right(seedParts)),
      set_singleton(context.Bvar0)));
  Theorem meets = word_meets_active(&seed,active,a,aOld,root);
  Theorem endpoint = logic_eq_congruence(boolean.Pair,topology_exact_under(g,proof_refl(a)),logic_and_right(seedParts));
  meets = topology_equal_chain(meets,fol_object_congruence(endpoint,set_upair(fst(context.Bvar0),snd(context.Bvar0))));
  Theorem exactEnds = topology_equal_chain(ends,endpoint);
  return ear_word_out(e,&path,aOld,bOld,distinct,meets,fresh,exactEnds);
}

static Theorem other_old_vertex(const GraphEar *e, Symbol a, Symbol g) {
  Symbol u = e->old[0], v = e->old[1], b = context.Bvar0;
  Symbol out = quant_exists_and(set_in(b,ctx_lift(e->active)),neg(eq_value(ctx_lift(a),b)));
  Symbol test = eq_value(a,u), yes = both(g,test), no = both(g,neg(test));
  Theorem diff = change(logic_weaken(yes,e->oldApart),
      fol_object_congruence(logic_eq_symmetry(logic_and_right(logic_assume(yes))),neg(eq_value(context.Bvar0,ctx_lift(v)))));
  Theorem one = fol_exists_intro(out,v,together(logic_weaken(yes,e->oldAt[1]),diff));
  Theorem two = fol_exists_intro(out,u,together(logic_weaken(no,e->oldAt[0]),logic_and_right(logic_assume(no))));
  return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(test))),one,two);
}

static Theorem deleted_vertex(Symbol vertices, Symbol removed, Symbol z, Theorem typed, Theorem apart) {
  Theorem notThere = fol_rewrite_reverse(apart,proof_diagonal_congruence(boolean.Not,set_singleton_membership(z,removed)));
  return fol_rewrite_reverse(together(typed,notThere),set_difference_membership(z,vertices,set_singleton(removed)));
}

static Theorem proved_not_same(Theorem left, Theorem right, Symbol a, Symbol b, Symbol set) {
  Symbol g = get_thm(left)->x, h = both(g,eq_value(a,b));
  Theorem here = change(logic_weaken(h,left),
      topology_guarded_argument(sets.In,logic_and_right(logic_assume(h)),set,false));
  return topology_negate_after_contradiction(logic_contradiction(here,topology_matched(logic_weaken(h,right),
      neg(get_thm(here)->y)),boolean.False));
}

static Theorem graph_ear_through_exterior(const GraphEar *e, Symbol b, Theorem bTyped, Theorem bOutside) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(bOutside)->x, g2 = require_graph_two_connected(s), induced = require_graph_induced_edges(s);
  Symbol active = e->active, vertices = e->vertices, edges = e->edges, graph = e->graph;
  Theorem connections = fol_rewrite(logic_weaken(g,e->two),topology_opened(g2,graph,graph));
  Theorem connectivity = logic_and_left(logic_and_right(connections)), deletions = logic_and_right(logic_and_right(connections));
  Theorem marks = together(logic_weaken(g,e->oldAt[0]),together(bTyped,bOutside));
  Theorem premise = together(connectivity,together(logic_weaken(g,e->activeSubset),marks));
  Theorem cross = topology_implication("graph-connected-crossing-edge",graph,pair(active,pair(e->old[0],b)),premise);
  Symbol w = fol_witness(get_thm(cross)->y,true), a = fst(w), u = snd(w);
  Theorem candidate = fol_exists_eliminate(cross), incident = logic_and_left(candidate), fields = logic_and_right(candidate);
  Theorem aOld = logic_and_left(fields), uOutside = logic_and_right(fields);
  Theorem endpoints = topology_implication("graph-edge-vertices",graph,w,together(logic_weaken(g,e->simple),incident));
  Theorem aTyped = logic_and_left(endpoints);
  Symbol subset = set_difference(vertices,set_singleton(a)), smallEdges = term(induced,edges,subset), small = pair(subset,smallEdges);
  Theorem smallerConnected = every_at(deletions,a,aTyped);
  Theorem smallerSimple = topology_implication("graph-induced-simple",graph,subset,logic_weaken(g,e->simple));

  Theorem another = other_old_vertex(e,a,g);
  Symbol v = fol_witness(get_thm(another)->y,true);
  Theorem property = fol_exists_eliminate(another), vOld = logic_and_left(property), avApart = logic_and_right(property);
  Theorem isVertex = topology_subset_member(v,active,vertices,logic_weaken(g,e->activeSubset),vOld);
  Theorem vu = fol_rewrite(avApart,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(a,v)));
  Theorem uNe = proved_not_same(aOld,uOutside,a,u,active);
  uNe = fol_rewrite(uNe,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(a,u)));
  Theorem uIn = deleted_vertex(vertices,a,u,logic_and_right(endpoints),uNe);
  Theorem vIn = deleted_vertex(vertices,a,v,isVertex,vu);
  Symbol connected = require_graph_connected(s);
  Theorem paths = fol_rewrite(smallerConnected,topology_opened(connected,small,small));
  Theorem rooted = every_at(paths,pair(u,v),together(uIn,vIn));
  Theorem pathEx = topology_implication("graph-component-path",small,pair(u,v),together(smallerSimple,together(uIn,rooted)));
  Symbol word = fol_witness(get_thm(pathEx)->y,true);
  Theorem wordFields = fol_exists_eliminate(pathEx), wordProof = logic_and_left(wordFields);
  VertexWord original = vertex_word(small,word,wordProof);
  Theorem wordEnds = word_ends_parts(&original,logic_and_right(wordFields));
  Theorem begin = fol_object_congruence(logic_eq_symmetry(logic_and_left(wordEnds)),neg(set_in(context.Bvar0,ctx_lift(active))));
  Theorem outside = change(uOutside,begin);
  Theorem inside = change(vOld,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(wordEnds)),active,false));
  Theorem meets = topology_implication("graph-word-first-contact",pair(small,word),active,together(wordProof,together(outside,inside)));
  Symbol trimmed = fol_witness(get_thm(meets)->y,true);
  Theorem contents = fol_exists_eliminate(meets), tail = logic_and_right(contents), cut = logic_and_right(tail), end = logic_and_right(cut);
  VertexWord prefix = vertex_word(small,trimmed,logic_and_left(contents));
  Theorem contacts = word_contact_intersection(&prefix,active,logic_and_left(end),logic_and_right(end));
  Theorem prefixStart = topology_equal_chain(logic_and_left(cut),logic_and_left(wordEnds));

  Theorem inducedDef = topology_opened(induced,edges,subset);
  ThmBody def = topology_application(get_thm(inducedDef)->f,require_select(s));
  Theorem inclusion = logic_from_truth(g,proof_equation(set_select_subset(def.x,def.y)));
  inclusion = word_rewrite_subset(edges,inclusion,topology_exact_under(g,proof_symm(inducedDef)));
  Theorem vertexBound = logic_from_truth(g,proof_equation(set_difference_subset(vertices,set_singleton(a))));
  VertexWord transported = word_lift_graph(&prefix,graph,vertexBound,inclusion);

  Symbol test = set_in(a,prefix.image), h = both(g,test);
  Theorem aIn = topology_subset_member(a,prefix.image,subset,logic_weaken(h,prefix.cover),logic_and_right(logic_assume(h)));
  Theorem noInside = logic_and_right(fol_rewrite(aIn,set_difference_membership(a,vertices,set_singleton(a))));
  Theorem self = fol_rewrite_reverse(topology_exact_under(h,proof_refl(a)),set_singleton_membership(a,a));
  Theorem noA = topology_negate_after_contradiction(logic_contradiction(self,noInside,boolean.False));
  Theorem linkEq = fol_object_congruence(logic_eq_symmetry(prefixStart),set_upair(ctx_lift(a),context.Bvar0));
  Theorem actual = change(incident,topology_guarded_argument(sets.In,linkEq,edges,false));
  Theorem earEnds;
  VertexWord ear = word_prepend(&transported,a,aTyped,noA,actual,&earEnds);
  Theorem tailNotOld = change(uOutside,fol_object_congruence(logic_eq_symmetry(prefixStart),
      neg(set_in(context.Bvar0,ctx_lift(active)))));
  Theorem local = avoid_retained_link(e->kept,transported.first,a,tailNotOld);
  Theorem comm = set_upair_commutative(transported.first,a);
  local = fol_rewrite(local,proof_diagonal_congruence(boolean.Not,proof_congruence(sets.In,comm,proof_refl(e->kept))));
  Theorem tailFresh = word_fresh_path(&transported,e->kept,e->rel,logic_and_right(end));
  Theorem fresh = word_cons_path(&transported,a,e->rel,tailFresh,local);
  Theorem exact = word_meets_active(&transported,active,a,aOld,contacts);
  Theorem lastIn = word_last_member(&prefix,g);
  Theorem finalTyped = topology_subset_member(prefix.last,prefix.image,subset,prefix.cover,lastIn);
  Theorem offA = logic_and_right(fol_rewrite(finalTyped,set_difference_membership(prefix.last,vertices,set_singleton(a))));
  Theorem distinct = fol_rewrite(offA,proof_diagonal_congruence(boolean.Not,set_singleton_membership(prefix.last,a)));
  distinct = fol_rewrite(distinct,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(prefix.last,a)));
  return ear_word_out(e,&ear,aOld,logic_and_left(end),distinct,exact,fresh,earEnds);
}

static Theorem graph_external_ear_word(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"graph-edge-vertices","graph-connected-crossing-edge","graph-component-path",
    "graph-induced-simple","graph-word-first-contact"};
  for (unsigned j = 0; j < sizeof names / sizeof *names; ++j)
    require_topology_theorem(s,jordan_challenge(names[j]));
  const char *listNames[] = {"list-length-natural","list-last-at-index","list-last-or-member","list-cons-length",
    "list-cons-valid","list-path-cons","list-cons-injective","list-cons-head","list-last-or-cons","list-last-or-fallback"};
  for (unsigned j = 0; j < sizeof listNames / sizeof *listNames; ++j)
    require_list_theorem(s,list_challenge(listNames[j]));
  WordScopes scopes;
  word_scopes(&scopes);
  FolOperator operators[] = {{require_graph_two_connected(s),0,1},{require_graph_edge_on(s),0,2},
    {require_intersection(s),0,2}};
  FolFold extra[3];
  fol_operators_begin(extra,3,operators);
  ThmBody theorem = goal("graph-external-ear-word");
  Symbol g = theorem.x, bvar = context.Bvar0, edges = snd(X), kept = Y, active = set_bigunion(kept);
  Theorem given = logic_assume(g), tail = logic_and_right(given), specs = logic_and_right(tail);
  Theorem simple = logic_and_left(given), retained = logic_and_left(specs), conditions = logic_and_right(specs);
  GraphEar e = {.graph=X,.vertices=fst(X),.edges=edges,.kept=kept,.active=active,.outcome=theorem.y,
    .rel=neg(set_in(set_upair(fst(bvar),snd(bvar)),ctx_lift(kept))),
    .simple=simple,.two=logic_and_left(tail)};
  e.activeSubset = graph_active_vertices(X,kept,simple,retained);
  Symbol seed = set_nonempty_witness(kept), points;
  Theorem present = apply_law(set_nonempty_member(kept),logic_and_left(conditions));
  Theorem oldEdge = topology_subset_member(seed,kept,edges,retained,present);
  Theorem old = graph_edge_endpoints(X,seed,simple,oldEdge,&points);
  e.old[0] = fst(points);
  e.old[1] = snd(points);
  Theorem oldTail = logic_and_right(old), oldEq = logic_and_right(oldTail);
  e.oldApart = logic_and_left(oldTail);
  for (unsigned k = 0; k < 2; ++k)
    e.oldAt[k] = edge_gives_old_vertex(kept,seed,e.old[0],e.old[1],k,present,oldEq);

  Symbol extraEdge = set_subset_witness(edges,kept), values;
  Theorem added = graph_proper_subset_example(kept,edges,retained,logic_and_right(conditions));
  Theorem endpoints = graph_edge_endpoints(X,extraEdge,simple,logic_and_left(added),&values);
  Symbol a = fst(values), b = snd(values), tests[] = {set_in(a,active),set_in(b,active)};
  Theorem row = logic_and_right(endpoints), eq = logic_and_right(row);
  Theorem incidence = change(logic_and_left(added),topology_guarded_argument(sets.In,eq,edges,false));
  Theorem off = change(logic_and_right(added),fol_object_congruence(eq,neg(set_in(context.Bvar0,ctx_lift(kept)))));
  Symbol aOld = both(g,tests[0]), nothingA = both(g,neg(tests[0])), bOld = both(aOld,tests[1]), nothingB = both(aOld,neg(tests[1]));
  Theorem roots = logic_and_left(endpoints);
  Symbol exterior = quant_exists_and(set_in(bvar,ctx_lift(e.vertices)),neg(set_in(bvar,ctx_lift(active))));
  Symbol chord = both(tests[0],tests[1]);
  Theorem outsideA = fol_exists_intro(exterior,a,together(logic_weaken(nothingA,logic_and_left(roots)),
      logic_and_right(logic_assume(nothingA))));
  Theorem outsideB = fol_exists_intro(exterior,b,together(logic_weaken(nothingB,logic_and_right(roots)),
      logic_and_right(logic_assume(nothingB))));
  Theorem bothOld = together(logic_extract(bOld,tests[0]),logic_and_right(logic_assume(bOld)));
  Theorem right = logic_or_cases(logic_from_truth(aOld,proof_symm(bool_or_complement(tests[1]))),
      logic_or_intro(bothOld,exterior,false),logic_or_intro(outsideB,chord,true));
  Theorem options = logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(tests[0]))),
      right,logic_or_intro(outsideA,chord,true));
  Symbol within = both(g,chord), beyond = both(g,exterior);
  Theorem selected = logic_and_right(logic_assume(within));
  Theorem shortEar = graph_chord_ear(&e,a,b,logic_and_left(selected),logic_and_right(selected),
      logic_weaken(within,logic_and_left(row)),logic_weaken(within,off),logic_weaken(within,incidence));
  Symbol vertex = fol_witness(exterior,true);
  Theorem exit = fol_exists_eliminate(logic_and_right(logic_assume(beyond)));
  Theorem longEar = graph_ear_through_exterior(&e,vertex,logic_and_left(exit),logic_and_right(exit));
  Theorem result = logic_or_cases(options,shortEar,longEar);
  fol_operators_end(extra,3);
  word_end(&scopes);
  return result;
}
