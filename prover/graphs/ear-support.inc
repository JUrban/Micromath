static Theorem word_cons_path(const VertexWord *tail, Symbol head, Symbol relation, Theorem old, Theorem link) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(link)->x, zero = boolean.False;
  Theorem law = word_list_fact("list-path-cons",pair(head,tail->word),relation,g);
  ThmBody shape = topology_application(get_thm(law)->y,equality_axioms.Eq);
  ThmBody row = topology_application(topology_application(shape.y,boolean.And).y,boolean.Impl);
  Symbol h = both(g,row.x), graph = unary(require_to_list(s),tail->word);
  Theorem normal = topology_guarded_argument(require_graph_apply(s),logic_weaken(h,tail->normal),zero,false);
  Symbol args = pair(head,value(graph,zero)), original = pair(head,tail->first);
  Theorem pairEq = topology_guarded_argument(boolean.Pair,normal,head,true);
  Theorem move = fol_object_congruence(logic_eq_symmetry(pairEq),relation);
  Theorem opened = fol_evaluate(original,relation);
  Theorem input = topology_matched(logic_weaken(h,link),get_thm(opened)->f);
  Theorem actual = change(input,move);
  Theorem evaluate = topology_chain(ite_round_definition(ctx_let(args,relation)),fol_evaluate(args,relation));
  Theorem step = fol_rewrite_reverse(topology_matched(actual,get_thm(evaluate)->f),evaluate);
  Theorem requires = logic_curry(topology_matched(step,row.y));
  return change(together(logic_weaken(g,old),requires),logic_eq_symmetry(law));
}

static VertexWord word_prepend(const VertexWord *rest, Symbol head, Theorem typed, Theorem absent, Theorem edge,
                                Theorem *ends) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(absent)->x, z = boolean.False, cons = require_list_cons(s), w = term(cons,head,rest->word);
  Symbol inj = require_injective_function(s), vertex = context.Bvar0;
  VertexWord out = word_data(rest->graph,w);
  out.typed = word_list_fact("list-cons-valid",head,rest->word,g);
  out.normal = word_normal(w,out.typed);
  Theorem length = word_list_fact("list-cons-length",head,rest->word,g);
  Theorem natural = word_list_fact("list-length-natural",rest->word,rest->word,g);
  Theorem ordinal = topology_walk_next_as_successor(rest->length,natural);
  Theorem zeroIn = topology_natural_zero_successor(rest->length,natural);
  zeroIn = word_rewrite_member(z,zeroIn,logic_eq_symmetry(topology_equal_chain(length,ordinal)));
  out.nonempty = word_nonempty_at_zero(out.length,zeroIn);
  Theorem normal = logic_eq_symmetry(logic_weaken(g,rest->normal));
  Theorem tailInj = change(logic_weaken(g,rest->injective),fol_object_congruence(normal,unary(inj,vertex)));
  Theorem notThere = change(absent,fol_object_congruence(logic_eq_symmetry(word_normal_image(rest,g)),
      neg(set_in(ctx_lift(head),vertex))));
  Theorem formula = word_list_fact("list-cons-injective",head,rest->word,g);
  out.injective = change(together(tailInj,notThere),logic_eq_symmetry(formula));
  Theorem single = apply_law(set_singleton_subset_member(head,rest->vertices),logic_weaken(g,typed));
  Theorem tail = word_rewrite_subset(rest->vertices,logic_weaken(g,rest->cover),logic_eq_symmetry(word_normal_image(rest,g)));
  Symbol oldImage = word_normal_range(rest->word), singleton = set_singleton(head);
  Theorem unionSubset = apply_law(set_union_subset(singleton,oldImage,rest->vertices),together(single,tail));
  Theorem img = topology_exact_under(g,list_cons_image(s,head,rest->word));
  out.cover = word_rewrite_subset(rest->vertices,unionSubset,logic_eq_symmetry(img));
  out.path = word_cons_path(rest,head,rest->relation,rest->path,edge);
  Theorem first = word_list_fact("list-cons-head",head,rest->word,g);
  Theorem last = word_list_fact("list-last-or-cons",pair(head,rest->word),z,g);
  /* listLastOr uses the fallback only at the empty word. */
  Theorem same = word_list_law("list-last-or-fallback",rest->word,pair(head,z),logic_weaken(g,rest->nonempty));
  Theorem selected = topology_equal_chain(last,same);
  *ends = word_pair_ends(&out,first,selected);
  return out;
}

static Theorem word_step_at(const VertexWord *word, Symbol predicate, Theorem path,
                             Symbol index, Theorem here, Theorem next) {
  Theorem open = topology_opened(require_list_path(topology_state),word->word,predicate);
  return every_at(fol_rewrite(path,open),index,together(here,next));
}

static VertexWord word_lift_graph(const VertexWord *source, Symbol graph, Theorem vertices, Theorem edges) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(edges)->x, op = require_list_path(s), next = require_successor(s);
  VertexWord out = word_data(graph,source->word);
  out.typed = logic_weaken(g,source->typed);
  out.nonempty = logic_weaken(g,source->nonempty);
  out.injective = logic_weaken(g,source->injective);
  out.normal = logic_weaken(g,source->normal);
  out.cover = apply_law(set_subset_transitive(source->image,source->vertices,out.vertices),
      together(logic_weaken(g,source->cover),vertices));
  Theorem definition = topology_opened(op,source->word,out.relation);
  Symbol all = get_thm(definition)->f, i = fol_witness(all,false), j = unary(next,i);
  ThmBody row = topology_application(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x), w = unary(require_to_list(s),source->word);
  Theorem bothIndices = topology_matched(logic_and_right(logic_assume(h)),both(set_in(i,source->length),set_in(j,source->length)));
  Theorem original = word_step_at(source,source->relation,logic_weaken(h,source->path),i,
      logic_and_left(bothIndices),logic_and_right(bothIndices));
  Symbol edge = set_upair(value(w,i),value(w,j));
  original = topology_matched(original,set_in(edge,source->edges));
  Theorem carried = topology_subset_member(edge,source->edges,out.edges,logic_weaken(h,edges),original);
  out.path = fol_rewrite_reverse(fol_all_intro(all,logic_curry(topology_matched(carried,row.y))),definition);
  return out;
}

static Theorem graph_edge_endpoints(Symbol graph, Symbol namedEdge, Theorem simple, Theorem member, Symbol *args) {
  DefinitionState *s = topology_state;
  Theorem open = fol_rewrite(simple,topology_opened(require_simple_graph(s),graph,graph));
  Theorem oriented = every_at(open,namedEdge,member);
  Theorem def = topology_opened(require_graph_edge_on(s),namedEdge,fst(graph));
  Theorem witnesses = fol_rewrite(oriented,def);
  *args = fol_witness(get_thm(witnesses)->y,true);
  return fol_exists_eliminate(witnesses);
}

static Theorem edge_gives_old_vertex(Symbol kept, Symbol edge, Symbol a, Symbol b, unsigned index,
                                      Theorem exists, Theorem oriented) {
  Symbol z = index ? b : a, other = index ? a : b, g = get_thm(exists)->x;
  Theorem choice = logic_or_intro(topology_exact_under(g,proof_refl(z)),eq_value(z,other),index != 0);
  Theorem inside = fol_rewrite_reverse(choice,set_upair_membership(z,a,b));
  inside = word_rewrite_member(z,inside,logic_eq_symmetry(oriented));
  Theorem law = set_bigunion_membership(z,kept);
  Theorem added = fol_exists_intro(get_thm(law)->f,edge,together(exists,inside));
  return fol_rewrite_reverse(added,law);
}

static Theorem graph_active_vertices(Symbol graph, Symbol kept, Theorem simple, Theorem retained) {
  Symbol g = get_thm(retained)->x, vertices = fst(graph), edges = snd(graph), active = set_bigunion(kept);
  Symbol x = set_subset_witness(active,vertices), h = both(g,set_in(x,active));
  Theorem witnessed = fol_rewrite(logic_and_right(logic_assume(h)),set_bigunion_membership(x,kept));
  Symbol e = fol_witness(get_thm(witnessed)->y,true), uv;
  Theorem data = fol_exists_eliminate(witnessed), edge = topology_subset_member(e,kept,edges,
      logic_weaken(h,retained),logic_and_left(data));
  Theorem endpoint = graph_edge_endpoints(graph,e,logic_weaken(h,simple),edge,&uv);
  Symbol a = fst(uv), b = snd(uv), pair = set_upair(a,b);
  Theorem on = word_rewrite_member(x,logic_and_right(data),logic_and_right(logic_and_right(endpoint)));
  Theorem inclusion = apply_law(set_upair_subset(a,b,vertices),logic_and_left(endpoint));
  Theorem result = topology_subset_member(x,pair,vertices,inclusion,on);
  return set_subset_intro(active,vertices,logic_curry(result));
}

static Theorem graph_proper_subset_example(Symbol kept, Symbol edges, Theorem subset, Theorem different) {
  Symbol g = get_thm(different)->x, h = both(g,set_subset(edges,kept));
  Theorem equal = fol_rewrite(together(logic_weaken(h,subset),logic_and_right(logic_assume(h))),set_extensionality(kept,edges));
  Theorem contradiction = logic_contradiction(equal,topology_matched(logic_weaken(h,different),neg(get_thm(equal)->y)),boolean.False);
  Theorem proper = topology_negate_after_contradiction(contradiction);
  Theorem definition = proof_diagonal_congruence(boolean.Not,set_subset_counterexample(edges,kept));
  Theorem denied = fol_rewrite(proper,definition);
  Symbol w = set_subset_witness(edges,kept), a = set_in(w,edges), b = set_in(w,kept);
  Symbol tests[] = {a,b};
  Theorem compare = boolean_equation(neg(term(boolean.Impl,a,b)),both(a,neg(b)),2,tests);
  return fol_rewrite(denied,compare);
}
