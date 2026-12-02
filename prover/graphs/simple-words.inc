typedef struct {
  Symbol graph, word, vertices, edges, length, image, relation, first, last;
  Theorem typed, nonempty, injective, cover, path, normal;
} VertexWord;

static VertexWord word_data(Symbol graph, Symbol word) {
  DefinitionState *s = topology_state;
  Symbol b = context.Bvar0, e = snd(graph), first = boolean.False;
  return (VertexWord){.graph=graph,.word=word,.vertices=fst(graph),.edges=e,
    .length=unary(require_list_length(s),word),.image=unary(require_function_image(s),word),
    .relation=set_in(set_upair(fst(b),snd(b)),ctx_lift(e)),
    .first=value(word,first),.last=term(require_list_last_or(s),word,first)};
}

static Theorem word_list_law(const char *name, Symbol a, Symbol b, Theorem premise) {
  return apply_law(list_truth(topology_state,name,a,b),premise);
}

static Theorem word_list_fact(const char *name, Symbol a, Symbol b, Symbol guard) {
  return logic_from_truth(guard,list_truth(topology_state,name,a,b));
}

static Theorem word_normal(Symbol w, Theorem typed) {
  return word_list_law("to-list-identity",w,w,typed);
}

static VertexWord vertex_word(Symbol graph, Symbol word, Theorem proof) {
  VertexWord w = word_data(graph,word);
  Theorem form = topology_opened(require_graph_simple_vertex_word(topology_state),graph,word);
  Theorem data = fol_rewrite(proof,form), tail = logic_and_right(data);
  w.typed = logic_and_left(data);
  w.nonempty = logic_and_left(tail);
  tail = logic_and_right(tail);
  w.injective = logic_and_left(tail);
  w.cover = logic_and_left(logic_and_right(tail));
  w.path = logic_and_right(logic_and_right(tail));
  w.normal = word_normal(word,w.typed);
  return w;
}

static Theorem word_as_predicate(const VertexWord *w) {
  Symbol op = require_graph_simple_vertex_word(topology_state);
  Theorem all = together(w->typed,together(w->nonempty,together(w->injective,together(w->cover,w->path))));
  Theorem open = topology_opened(op,w->graph,w->word);
  return fol_rewrite_reverse(topology_matched(all,get_thm(open)->f),open);
}

static Theorem word_pair_ends(const VertexWord *w, Theorem first, Theorem last) {
  Symbol op = require_graph_vertex_word_ends(topology_state), g = get_thm(first)->x;
  Theorem opened = topology_exact_under(g,topology_opened(op,w->word,w->word));
  return topology_equal_chain(opened,logic_eq_congruence(boolean.Pair,first,last));
}

static Theorem word_ends_parts(const VertexWord *w, Theorem ends) {
  Symbol op = require_graph_vertex_word_ends(topology_state), g = get_thm(ends)->x;
  Theorem opened = topology_exact_under(g,proof_symm(topology_opened(op,w->word,w->word)));
  Theorem eq = topology_equal_chain(opened,ends);
  return together(fol_object_congruence(eq,fst(context.Bvar0)),fol_object_congruence(eq,snd(context.Bvar0)));
}

static Theorem word_normal_image(const VertexWord *w, Symbol g) {
  return fol_object_congruence(logic_weaken(g,w->normal),unary(require_function_image(topology_state),context.Bvar0));
}

static Theorem word_rewrite_member(Symbol point, Theorem member, Theorem equals) {
  return change(member,topology_guarded_argument(sets.In,equals,point,true));
}

static Theorem word_rewrite_subset(Symbol target, Theorem contained, Theorem equals) {
  return change(contained,topology_guarded_argument(sets.Subset,equals,target,false));
}

static Theorem word_last_member(const VertexWord *w, Symbol g) {
  Theorem last = word_list_law("list-last-or-member",w->word,boolean.False,logic_weaken(g,w->nonempty));
  return word_rewrite_member(w->last,last,word_normal_image(w,g));
}

static Symbol word_normal_range(Symbol w) {
  DefinitionState *s = topology_state;
  return unary(require_function_image(s),unary(require_to_list(s),w));
}

static Theorem word_enclosed(const VertexWord *w, Symbol set, Theorem atHead, Theorem closure) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(atHead)->x, op = require_graph_apply(s), first = boolean.False;
  Theorem law = list_truth(s,"list-path-closed-range",pair(w->word,set),w->relation);
  ThmBody implication = topology_application(get_thm(law)->f,boolean.Impl);
  ThmBody required = topology_application(topology_application(implication.x,boolean.And).y,boolean.And);
  Symbol all = required.y, z = fol_witness(all,false), a = fst(z), b = snd(z), edge = set_upair(a,b);
  ThmBody row = topology_application(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  ThmBody step = topology_application(row.y,boolean.Impl);
  Symbol h = both(both(g,row.x),step.x);
  Theorem data = logic_extract(h,row.x);
  Theorem inSet = logic_and_right(logic_and_right(data));
  Theorem adjacent = topology_matched(logic_and_right(logic_assume(h)),set_in(edge,w->edges));
  Theorem enters = closed_step(w->edges,set,z,closure,together(adjacent,inSet));
  Theorem every = fol_all_intro(all,logic_curry(logic_curry(topology_matched(enters,step.y))));
  Theorem normalHead = topology_guarded_argument(op,logic_eq_symmetry(logic_weaken(g,w->normal)),first,false);
  Theorem built = apply_law(law,together(logic_weaken(g,w->path),together(change(atHead,
      topology_guarded_argument(sets.In,normalHead,set,false)),every)));
  return word_rewrite_subset(set,built,word_normal_image(w,g));
}

typedef struct {
  ComponentScopes component;
  FolFold extra[14];
} WordScopes;

static void word_scopes(WordScopes *scopes) {
  DefinitionState *s = topology_state;
  component_scopes(&scopes->component);
  FolOperator operators[] = {{require_graph_simple_vertex_word(s),0,2},{require_graph_vertex_word_ends(s),0,1},
    {require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_length(s),0,1},{require_list_path(s),2,2},
    {require_list_last_or(s),0,2},{require_list_cons(s),0,2},{require_list_snoc(s),0,2},
    {require_list_prefix(s),0,2},{require_list_prefix_of(s),0,2},{require_function_image(s),0,1},
    {require_graph_apply(s),0,2},{require_injective_function(s),0,1}};
  fol_operators_begin(scopes->extra,sizeof operators/sizeof *operators,operators);
}

static void word_end(WordScopes *scopes) {
  fol_operators_end(scopes->extra,sizeof scopes->extra/sizeof *scopes->extra);
  component_end(&scopes->component);
}

static Theorem graph_word_in_component(void) {
  require_list_theorem(topology_state,list_challenge("list-path-closed-range"));
  require_list_theorem(topology_state,list_challenge("to-list-identity"));
  WordScopes scopes;
  word_scopes(&scopes);
  ThmBody claim = goal("graph-word-in-component");
  Symbol g = claim.x;
  VertexWord w = vertex_word(X,Y,logic_assume(g));
  Symbol set = component(X,w.first), z = set_subset_witness(w.image,set), h = both(g,set_in(z,w.image));
  Theorem belongs = logic_and_right(logic_assume(h));
  Theorem typed = topology_subset_member(z,w.image,w.vertices,logic_weaken(h,w.cover),belongs);
  Theorem open = component_member(X,w.first,z);
  Symbol survey = topology_application(get_thm(open)->f,boolean.And).y, candidate = fol_witness(survey,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(candidate,fol_body(survey,false)))->f,boolean.Impl);
  Symbol atCandidate = both(h,row.x);
  Theorem eligible = logic_and_right(logic_assume(atCandidate));
  Theorem enclosed = word_enclosed(&w,candidate,logic_and_right(logic_and_left(eligible)),logic_and_right(eligible));
  Theorem member = topology_subset_member(z,w.image,candidate,enclosed,logic_weaken(atCandidate,belongs));
  Theorem every = fol_all_intro(survey,logic_curry(topology_matched(member,row.y)));
  Theorem selected = fol_rewrite_reverse(together(typed,every),open);
  Theorem result = topology_matched(set_subset_intro(w.image,set,logic_curry(selected)),claim.y);
  word_end(&scopes);
  return result;
}

static Theorem word_empty_prefix(Symbol word, Symbol g) {
  DefinitionState *s = topology_state;
  Symbol zero = boolean.False, prefix = require_list_prefix_of(s), n = unary(require_list_length(s),word);
  Theorem natural = logic_from_truth(g,topology_walk_set_truth("nat-zero",zero,zero));
  Theorem bound = logic_from_truth(g,proof_equation(set_empty_subset(n)));
  Theorem data = word_list_law("list-prefix-take",word,zero,together(natural,bound));
  Theorem info = logic_and_right(data);
  Symbol chosen = term(require_list_prefix(s),word,zero);
  Theorem normalized = word_normal(chosen,logic_and_left(data));
  Theorem same = topology_equal_chain(logic_eq_symmetry(normalized),list_empty_from_length(s,chosen,logic_and_left(info)));
  return change(logic_and_right(info),topology_guarded_argument(prefix,same,word,false));
}

static Theorem word_not_in_empty(Symbol point, Symbol g) {
  DefinitionState *s = topology_state;
  Symbol z = boolean.False, image = require_function_image(s), b = context.Bvar0;
  Theorem nothing = logic_from_truth(g,proof_symm(proof_diagonal_congruence(boolean.Not,set_empty(point))));
  Theorem normalized = word_normal(z,word_list_fact("list-empty",z,z,g));
  Theorem open = topology_opened(image,z,z);
  ThmBody form = topology_application(get_thm(open)->f,sets.Image);
  Theorem empty = topology_chain(open,set_image_empty(form.y));
  Theorem alias = topology_equal_chain(fol_object_congruence(normalized,unary(image,b)),topology_exact_under(g,empty));
  return change(nothing,fol_object_congruence(logic_eq_symmetry(alias),neg(set_in(ctx_lift(point),b))));
}

static Theorem word_nonempty_at_zero(Symbol length, Theorem inside) {
  return set_member_nonempty(length,boolean.False,inside);
}

static Theorem word_zero_in(Symbol word, Theorem nonempty) {
  DefinitionState *s = topology_state;
  Symbol len = unary(require_list_length(s),word);
  Symbol g = get_thm(nonempty)->x, previous = set_bigunion(len), zero = boolean.False;
  Theorem natural = word_list_fact("list-length-natural",word,word,g);
  Theorem predecessor = topology_walk_set_apply("nat-predecessor",len,len,together(natural,nonempty));
  Theorem inside = topology_natural_zero_successor(previous,logic_and_left(predecessor));
  return word_rewrite_member(zero,inside,logic_and_right(predecessor));
}

static VertexWord word_prefix_at(const VertexWord *w, Symbol point, Symbol i, Theorem inList,
                                 Theorem atIndex, Theorem *order, Theorem *ends) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(inList)->x, zero = boolean.False;
  Theorem empty = word_not_in_empty(point,g);
  empty = change(empty,fol_object_congruence(atIndex,neg(set_in(context.Bvar0,ctx_lift(word_normal_range(zero))))));
  Symbol cut = term(require_list_prefix(s),w->word,unary(require_successor(s),i));
  Theorem taking = word_list_law("list-prefix-cut",pair(zero,w->word),pair(i,zero),
      together(word_empty_prefix(w->word,g),together(inList,empty)));
  Theorem tail = logic_and_right(logic_and_right(taking)), details = logic_and_right(tail), end = logic_and_right(details);
  Theorem prefix = logic_and_left(tail);
  VertexWord out = word_data(w->graph,cut);
  out.typed = logic_and_left(taking);
  out.normal = word_normal(cut,out.typed);
  out.nonempty = word_nonempty_at_zero(out.length,logic_and_left(details));
  Symbol inject = require_injective_function(s);
  Theorem injective = change(logic_weaken(g,w->injective),fol_object_congruence(logic_eq_symmetry(logic_weaken(g,w->normal)),
      unary(inject,context.Bvar0)));
  injective = word_list_law("list-prefix-injective",cut,w->word,together(prefix,injective));
  out.injective = change(injective,fol_object_congruence(out.normal,unary(inject,context.Bvar0)));
  Theorem raw = word_list_law("list-prefix-range",cut,w->word,prefix);
  raw = word_rewrite_subset(word_normal_range(w->word),raw,word_normal_image(&out,g));
  raw = change(raw,topology_guarded_argument(sets.Subset,word_normal_image(w,g),out.image,true));
  out.cover = apply_law(set_subset_transitive(out.image,w->image,w->vertices),together(raw,logic_weaken(g,w->cover)));
  out.path = word_list_law("list-prefix-path",pair(cut,w->word),w->relation,together(prefix,logic_weaken(g,w->path)));
  Symbol at = require_graph_apply(s);
  Theorem left = topology_guarded_argument(at,logic_eq_symmetry(out.normal),zero,false);
  Theorem right = topology_guarded_argument(at,logic_weaken(g,w->normal),zero,false);
  Theorem first = topology_equal_chain(left,topology_equal_chain(logic_and_left(end),right));
  Theorem last = topology_equal_chain(logic_and_right(end),logic_eq_symmetry(atIndex));
  *order = prefix;
  *ends = word_pair_ends(&out,first,last);
  return out;
}

static VertexWord word_prefix_to(const VertexWord *w, Symbol point, Theorem member, Theorem *ends) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(member)->x, i;
  Theorem normalized = word_rewrite_member(point,member,logic_eq_symmetry(word_normal_image(w,g)));
  Theorem data = list_range_witness(s,w->word,point,normalized,&i);
  Theorem order;
  return word_prefix_at(w,point,i,logic_and_left(data),logic_and_right(data),&order,ends);
}

static VertexWord word_append(const VertexWord *w, Symbol point, Theorem fresh, Theorem vertex, Theorem edge, Theorem *ends) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(fresh)->x, z = boolean.False, one = set_singleton(point);
  Symbol next = term(require_list_snoc(s),w->word,point), at = require_graph_apply(s);
  VertexWord out = word_data(w->graph,next);
  out.typed = word_list_fact("list-snoc-valid",w->word,point,g);
  out.normal = word_normal(next,out.typed);
  Theorem structure = word_list_fact("list-snoc-prefix",w->word,pair(point,z),g);
  Theorem order = fol_rewrite(logic_and_left(structure),topology_opened(require_list_prefix_of(s),w->word,next));
  Theorem starts = word_zero_in(w->word,logic_weaken(g,w->nonempty));
  Theorem live = topology_subset_member(z,w->length,out.length,logic_and_left(order),starts);
  out.nonempty = word_nonempty_at_zero(out.length,live);
  Theorem newHead = word_list_law("list-snoc-old-value",w->word,pair(point,z),starts);
  Theorem exactHead = topology_equal_chain(newHead,topology_guarded_argument(at,logic_weaken(g,w->normal),z,false));
  Symbol inject = require_injective_function(s), b = context.Bvar0;
  Theorem oldInject = change(logic_weaken(g,w->injective),fol_object_congruence(logic_eq_symmetry(logic_weaken(g,w->normal)),unary(inject,b)));
  Theorem absent = change(fresh,fol_object_congruence(logic_eq_symmetry(word_normal_image(w,g)),neg(set_in(ctx_lift(point),b))));
  Theorem unique = word_list_law("list-snoc-injective",w->word,point,together(oldInject,absent));
  out.injective = change(unique,fol_object_congruence(out.normal,unary(inject,b)));
  Theorem single = apply_law(set_singleton_subset_member(point,w->vertices),logic_weaken(g,vertex));
  Theorem covered = apply_law(set_union_subset(word_normal_range(w->word),one,w->vertices),
      together(word_rewrite_subset(w->vertices,logic_weaken(g,w->cover),logic_eq_symmetry(word_normal_image(w,g))),single));
  Theorem image = word_list_fact("list-snoc-image",w->word,point,g);
  out.cover = word_rewrite_subset(w->vertices,covered,logic_eq_symmetry(image));
  Theorem rule = list_truth(s,"list-path-snoc",pair(w->word,point),w->relation);
  ThmBody implication = topology_application(get_thm(rule)->f,boolean.Impl);
  ThmBody link = topology_application(topology_application(implication.x,boolean.And).y,boolean.Impl);
  Symbol k = both(g,link.x);
  Symbol args = pair(w->last,point);
  Theorem evaluation = topology_chain(ite_round_definition(ctx_let(args,w->relation)),fol_evaluate(args,w->relation));
  Theorem joins = fol_rewrite_reverse(topology_matched(logic_weaken(k,edge),get_thm(evaluation)->f),evaluation);
  joins = topology_matched(joins,link.y);
  out.path = apply_law(rule,together(logic_weaken(g,w->path),logic_curry(joins)));
  *ends = word_pair_ends(&out,exactHead,logic_and_right(structure));
  return out;
}

static VertexWord word_singleton(Symbol graph, Symbol point, Theorem live, Theorem *ends) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(live)->x, z = boolean.False, b = context.Bvar0;
  Symbol word = term(require_list_cons(s),point,z), inj = require_injective_function(s);
  VertexWord w = word_data(graph,word);
  w.typed = word_list_fact("list-cons-valid",point,z,g);
  w.normal = word_normal(word,w.typed);
  Theorem length = word_list_fact("list-cons-length",point,z,g);
  Theorem empty = word_list_fact("list-length-empty",z,z,g);
  Symbol next = require_natural_successor(s);
  length = topology_equal_chain(length,fol_object_congruence(empty,unary(next,b)));
  Theorem ordinal = topology_walk_next_as_successor(z,logic_from_truth(g,topology_walk_set_truth("nat-zero",z,z)));
  Theorem in = topology_natural_zero_successor(z,logic_from_truth(g,topology_walk_set_truth("nat-zero",z,z)));
  in = word_rewrite_member(z,in,logic_eq_symmetry(topology_equal_chain(length,ordinal)));
  w.nonempty = word_nonempty_at_zero(w.length,in);
  Theorem trivial = logic_and_left(logic_from_truth(g,fun_empty_properties()));
  Symbol unroll[] = {inj,require_function(s),require_relation(s),require_inverse(s)};
  FolFold scopes[4];
  for (unsigned j = 0; j < 4; ++j)
    fol_unfold_begin(scopes+j,unroll[j]);
  trivial = topology_matched(trivial,unary(inj,z));
  for (unsigned j = 4; j > 0; --j)
    fol_fold_end(scopes+j-1);
  Theorem zero = word_normal(z,word_list_fact("list-empty",z,z,g));
  trivial = change(trivial,fol_object_congruence(logic_eq_symmetry(zero),unary(inj,b)));
  Theorem distinct = together(trivial,word_not_in_empty(point,g));
  w.injective = change(distinct,logic_eq_symmetry(word_list_fact("list-cons-injective",point,z,g)));
  Symbol single = set_singleton(point);
  Theorem imageEq = topology_exact_under(g,list_cons_image(s,point,z));
  Theorem none = four_color_empty_list_image(s,g);
  Theorem interpretation = fol_object_congruence(none,set_union2(ctx_lift(single),b));
  imageEq = topology_equal_chain(imageEq,topology_equal_chain(interpretation,topology_exact_under(g,set_union_empty_right(single))));
  Theorem cover = apply_law(set_singleton_subset_member(point,w.vertices),live);
  w.cover = word_rewrite_subset(w.vertices,cover,logic_eq_symmetry(imageEq));
  w.path = four_color_single_list_path(s,w.relation,point,g);
  Theorem head = word_list_fact("list-cons-head",point,z,g);
  Theorem last = topology_equal_chain(word_list_fact("list-last-or-cons",pair(point,z),z,g),word_list_fact("list-last-or-empty",point,z,g));
  *ends = word_pair_ends(&w,head,last);
  return w;
}

static Symbol vertex_words_from(Symbol graph, Symbol root) {
  DefinitionState *s = topology_state;
  Symbol predicate = require_graph_simple_vertex_word(s), ends = require_graph_vertex_word_ends(s), b = context.Bvar0;
  return quant_exists_and(term(predicate,ctx_lift(ctx_lift(graph)),b),
      eq_value(unary(ends,b),pair(ctx_lift(ctx_lift(root)),ctx_lift(b))));
}

static Theorem reached_vertex(Symbol graph, Symbol root, Symbol x, const VertexWord *w,
                              Theorem typed, Theorem ends) {
  DefinitionState *s = topology_state;
  Symbol body = vertex_words_from(graph,root), select = require_select(s), v = fst(graph);
  Theorem probe = set_select_membership(x,v,body);
  Theorem value = fol_evaluate(x,body);
  Theorem opened = topology_chain(probe,proof_congruence(boolean.And,proof_refl(set_in(x,v)),value));
  ThmBody witness = topology_application(get_thm(opened)->f,boolean.And);
  Theorem assembled = fol_exists_intro(witness.y,w->word,together(word_as_predicate(w),ends));
  return topology_matched(fol_rewrite_reverse(together(typed,assembled),opened),set_in(x,term(select,v,body)));
}

static Theorem graph_reached_closed(Symbol graph, Symbol root, Symbol reached, Theorem simple, Symbol body) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(simple)->x, e = snd(graph), v = fst(graph), op = require_graph_closed_vertices(s);
  Theorem open = topology_opened(op,e,reached);
  Symbol all = get_thm(open)->f, w = fol_witness(all,false), a = fst(w), b = snd(w), edge = set_upair(a,b);
  ThmBody row = topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x);
  Theorem guard = topology_matched(logic_and_right(logic_assume(h)),both(set_in(edge,e),set_in(a,reached)));
  Theorem adjacent = logic_and_left(guard);
  Theorem full = topology_implication("graph-edge-vertices",graph,w,together(logic_weaken(h,simple),adjacent));
  Theorem live = logic_and_right(full);
  Theorem form = set_select_membership(a,v,body);
  form = topology_chain(form,proof_congruence(boolean.And,proof_refl(set_in(a,v)),fol_evaluate(a,body)));
  Theorem witnessed = logic_and_right(fol_rewrite(logic_and_right(guard),form));
  Symbol listed = fol_witness(get_thm(witnessed)->y,true);
  Theorem data = fol_exists_eliminate(witnessed);
  VertexWord original = vertex_word(graph,listed,logic_and_left(data));
  Theorem oldEnds = word_ends_parts(&original,logic_and_right(data));
  Theorem port = fol_object_congruence(logic_eq_symmetry(logic_and_right(oldEnds)),set_upair(context.Bvar0,ctx_lift(b)));
  Theorem step = change(adjacent,topology_guarded_argument(sets.In,port,e,false));
  Symbol seen = set_in(b,original.image), local[] = {both(h,seen),both(h,neg(seen))};
  Theorem branches[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol k = local[i];
    Theorem membership = logic_and_right(logic_assume(k)), atB = logic_weaken(k,live), ends;
    VertexWord out = i ? word_append(&original,b,membership,atB,logic_weaken(k,step),&ends)
                       : word_prefix_to(&original,b,membership,&ends);
    Theorem mapped = logic_eq_congruence(boolean.Pair,logic_weaken(k,logic_and_left(oldEnds)),
        topology_exact_under(k,proof_refl(b)));
    branches[i] = reached_vertex(graph,root,b,&out,atB,topology_equal_chain(ends,mapped));
  }
  Theorem cases = logic_from_truth(h,proof_symm(bool_or_complement(seen)));
  Theorem checked = logic_or_cases(cases,branches[0],branches[1]);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(topology_matched(checked,row.y))),open);
}

static Theorem graph_component_path(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"graph-edge-vertices","graph-component-least"};
  for (unsigned i = 0; i < sizeof names / sizeof *names; ++i)
    require_topology_theorem(s,jordan_challenge(names[i]));
  const char *lists[] = {"list-empty","list-length-empty","to-list-identity","list-cons-valid","list-cons-head",
    "list-cons-length","list-cons-injective","list-last-or-cons","list-last-or-empty","list-path-cons",
    "list-snoc-valid","list-snoc-prefix","list-snoc-old-value","list-snoc-injective","list-snoc-image","list-path-snoc",
    "list-prefix-take","list-prefix-cut","list-prefix-range","list-prefix-injective","list-prefix-path","list-length-natural"};
  for (unsigned i = 0; i < sizeof lists / sizeof *lists; ++i)
    require_list_theorem(s,list_challenge(lists[i]));
  require_set_theory_theorem(s,set_theory_challenge("nat-zero"));
  require_set_theory_theorem(s,set_theory_challenge("nat-predecessor"));
  (void)fun_empty_properties();
  WordScopes scopes;
  word_scopes(&scopes);
  ThmBody state = goal("graph-component-path");
  Symbol g = state.x, a = fst(Y), b = snd(Y), v = fst(X), body = vertex_words_from(X,a);
  Symbol reachable = set_select(v,body), before = component(X,a);
  Theorem given = logic_assume(g), simple = logic_and_left(given), data = logic_and_right(given);
  Theorem here = logic_and_left(data), there = logic_and_right(data), ends;
  VertexWord seed = word_singleton(X,a,here,&ends);
  Theorem root = reached_vertex(X,a,a,&seed,here,ends);
  Theorem subset = logic_from_truth(g,set_select_subset(v,body));
  Theorem closed = graph_reached_closed(X,a,reachable,simple,body);
  Theorem least = topology_implication("graph-component-least",X,pair(a,reachable),together(together(subset,root),closed));
  Theorem rests = topology_subset_member(b,before,reachable,least,there);
  Theorem test = set_select_membership(b,v,body);
  test = topology_chain(test,proof_congruence(boolean.And,proof_refl(set_in(b,v)),fol_evaluate(b,body)));
  Theorem result = topology_matched(logic_and_right(fol_rewrite(rests,test)),state.y);
  word_end(&scopes);
  return result;
}
