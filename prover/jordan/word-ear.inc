typedef struct {
  Symbol graph, word, length, index, vertices, n, last, packed, adjacency, range;
  Theorem typed, injection, cover, links, normal, lastNatural, natural, indexNatural,
          lengthShape, ordinalIndex, lastShape, terminal;
} WordEarPath;

static Theorem word_ear_list(const char *name, Symbol a, Symbol b, Theorem input) {
  return apply(input,list_truth(topology_state,name,a,b));
}

static Theorem word_ear_length_natural(Symbol word, Symbol g) {
  return logic_from_truth(g,list_truth(topology_state,"list-length-natural",word,word));
}

static WordEarPath word_ear_indices(Symbol graph, Symbol word, Theorem wordProof, Theorem distinct) {
  DefinitionState *s = topology_state;
  Symbol len = unary(require_list_length(s),word), last = set_bigunion(len), n = set_bigunion(last), index = succ_index(n);
  Symbol g = get_thm(wordProof)->x, zero = boolean.False;
  Symbol wordOp = require_graph_simple_vertex_word(s), atOp = require_graph_apply(s);
  WordEarPath p = {.graph=graph,.word=word,.length=len,.n=n,.index=index,.vertices=succ_index(index),
    .last=last,.packed=unary(require_drawn_word_path(s),word),.range=unary(require_function_image(s),word)};
  Symbol b = context.Bvar0;
  p.adjacency = set_in(set_upair(fst(b),snd(b)),ctx_lift(snd(graph)));
  Theorem base = fol_rewrite(wordProof,topology_opened(wordOp,graph,word)), tail = logic_and_right(base);
  p.typed = logic_and_left(base);
  p.normal = word_ear_list("to-list-identity",word,word,p.typed);
  Theorem nonempty = logic_and_left(tail), details = logic_and_right(tail);
  p.injection = logic_and_left(details);
  p.cover = logic_and_left(logic_and_right(details));
  p.links = logic_and_right(logic_and_right(details));
  Theorem first = topology_walk_set_apply("nat-predecessor",len,len,conjoin(word_ear_length_natural(word,g),nonempty));
  p.lastNatural = logic_and_left(first);
  Theorem lastIndex = logic_and_right(first), lastValue = word_ear_list("list-last-at-index",pair(word,last),zero,
      conjoin(p.lastNatural,logic_eq_symmetry(lastIndex)));
  Theorem normalValue = topology_guarded_argument(atOp,p.normal,last,false);
  p.terminal = topology_equal_chain(lastValue,normalValue);

  Symbol h = both(g,eq_value(last,zero)), endpoint = at(word,zero);
  Theorem same = topology_guarded_argument(atOp,logic_and_right(logic_assume(h)),word,true);
  Theorem equal = topology_equal_chain(logic_weaken(h,p.terminal),same);
  Theorem reverse = topology_matched(logic_eq_symmetry(equal),eq_value(endpoint,term(require_list_last_or(s),word,zero)));
  Theorem neq = topology_negate_after_contradiction(refute(reverse,logic_weaken(h,distinct)));
  Theorem prior = topology_walk_set_apply("nat-predecessor",last,last,conjoin(p.lastNatural,neq));
  p.natural = logic_and_left(prior);
  Theorem asOrdinal = logic_and_right(prior);
  p.ordinalIndex = asOrdinal;
  p.lastShape = topology_equal_chain(topology_walk_next_as_successor(n,p.natural),asOrdinal);
  p.indexNatural = topology_walk_set_apply("nat-successor",n,n,p.natural);
  p.lengthShape = topology_equal_chain(fol_object_congruence(asOrdinal,succ_index(context.Bvar0)),lastIndex);
  return p;
}

static Theorem word_ear_in_length(const WordEarPath *p, Symbol i, Theorem index) {
  return replace_set(i,index,logic_weaken(get_thm(index)->x,p->lengthShape));
}

static Theorem word_ear_range_at(const WordEarPath *p, Symbol i, Theorem index) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(index)->x;
  Symbol raw[] = {require_function(s),require_function_domain(s),require_function_image(s),require_graph_apply(s)};
  FolFold scopes[4];
  for (unsigned j = 0; j < 4; ++j)
    fol_unfold_begin(scopes+j,raw[j]);
  Theorem result = list_index_range(s,p->word,i,logic_weaken(g,p->typed),word_ear_in_length(p,i,index));
  for (unsigned j = 4; j > 0; --j)
    fol_fold_end(scopes+j-1);
  return result;
}

static Theorem word_ear_injective(const WordEarPath *p, Symbol all, Symbol g) {
  DefinitionState *s = topology_state;
  Symbol witness = fol_witness(all,false), i = fst(witness), j = snd(witness);
  ThmBody row = topology_application(get_thm(fol_evaluate(witness,fol_body(all,false)))->f,boolean.Impl);
  ThmBody arrow = topology_application(row.y,boolean.Impl);
  Symbol h = both(both(g,row.x),arrow.x);
  Theorem indices = logic_extract(h,row.x), iIn = word_ear_in_length(p,i,logic_and_left(indices));
  Theorem jIn = word_ear_in_length(p,j,logic_and_right(indices));
  Theorem dom = word_ear_list("list-length-valid",p->word,p->word,logic_weaken(h,p->typed));
  iIn = replace_set(i,iIn,dom);
  jIn = replace_set(j,jIn,dom);
  Symbol unroll[] = {require_function(s),require_injective_function(s),require_function_domain(s),require_graph_apply(s)};
  FolFold scopes[4];
  for (unsigned k = 0; k < 4; ++k)
    fol_unfold_begin(scopes+k,unroll[k]);
  Theorem same = apply(conjoin(logic_weaken(h,p->injection),conjoin(conjoin(iIn,jIn),
      logic_and_right(logic_assume(h)))),fun_injective_values(p->word,i,j));
  for (unsigned k = 4; k > 0; --k)
    fol_fold_end(scopes+k-1);
  return fol_all_intro(all,logic_curry(logic_curry(topology_matched(same,arrow.y))));
}

static Theorem word_ear_adjacent(const WordEarPath *p, Symbol i, Symbol index, Theorem indexMember,
                                 Symbol predicate, Theorem links, Symbol edge, Symbol edges, bool missing) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(indexMember)->x, next = step_index(i), j = succ_index(i);
  Symbol atOp = require_graph_apply(s), listPath = require_list_path(s), w = p->word;
  Theorem inIndex = topology_matched(indexMember,set_in(i,index)), where[2];
  topology_finite_index_bounds(index,i,logic_weaken(g,p->indexNatural),inIndex,&where[0],&where[1]);
  Theorem iNatural = topology_walk_set_apply("nat-member",index,i,conjoin(logic_weaken(g,p->indexNatural),inIndex));
  Theorem same = topology_walk_next_as_successor(i,iNatural);
  Theorem first = word_ear_in_length(p,i,where[0]), second = word_ear_in_length(p,next,where[1]);
  second = rewrite(second,topology_guarded_argument(sets.In,same,p->length,false));
  Theorem path = fol_rewrite(logic_weaken(g,links),topology_opened(listPath,w,predicate));
  Theorem link = guarded_all_at(path,i,conjoin(first,second));

  Symbol norm = unary(require_to_list(s),w), a = at(norm,i), b = at(norm,j), bvar = context.Bvar0;
  Symbol shape = set_in(set_upair(a,b),edges);
  Theorem follows = topology_matched(link,missing ? neg(shape) : shape);
  Theorem source = topology_guarded_argument(atOp,logic_weaken(g,p->normal),i,false);
  Theorem normalized = topology_guarded_argument(atOp,logic_weaken(g,p->normal),j,false);
  Theorem target = topology_equal_chain(normalized,topology_guarded_argument(atOp,logic_eq_symmetry(same),w,true));
  Theorem joined = fol_object_congruence(logic_eq_congruence(boolean.Pair,source,target),set_upair(fst(bvar),snd(bvar)));
  Symbol body = set_in(bvar,ctx_lift(edges));
  follows = rewrite(follows,fol_object_congruence(joined,missing ? neg(body) : body));
  return topology_matched(follows,missing ? neg(set_in(edge,edges)) : set_in(edge,edges));
}

static Theorem word_ear_reads(const WordEarPath *p, Symbol index, bool link, Symbol all, Symbol g) {
  Symbol i = fol_witness(all,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x);
  Theorem member = logic_and_right(logic_assume(h)), result;
  if (link) {
    Symbol q = snd(p->graph), a = at(p->word,i), b = at(p->word,step_index(i)), edge = set_upair(a,b);
    result = word_ear_adjacent(p,i,index,member,p->adjacency,p->links,edge,q,false);
  } else {
    Theorem inRange = word_ear_range_at(p,i,member);
    result = sub_at(at(p->word,i),p->range,fst(p->graph),p->cover,inRange);
  }
  return fol_all_intro(all,logic_curry(topology_matched(result,row.y)));
}

static void word_ear_ops(FolFold *extra) {
  DefinitionState *s = topology_state;
  FolOperator operators[] = {{require_graph_simple_vertex_word(s),0,2},{require_is_list(s),0,1},{require_to_list(s),0,1},
    {require_list_length(s),0,1},{require_list_last_or(s),0,2},{require_list_path(s),2,2},
    {require_drawn_word_path(s),0,1},{require_drawn_ear(s),0,2},{require_drawn_path_edges(s),0,1},
    {require_intersection(s),0,2},{sets.Image,2,2},{sets.Disjoint,0,2}};
  fol_operators_begin(extra,sizeof operators/sizeof *operators,operators);
}

static Theorem graph_word_drawn_path(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"list-length-natural","list-length-valid","list-last-at-index","to-list-identity"};
  for (unsigned i = 0; i < sizeof names / sizeof *names; ++i)
    require_list_theorem(s,list_challenge(names[i]));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolFold extra[12];
  word_ear_ops(extra);
  ThmBody statement = law("graph-word-drawn-path");
  Symbol g = statement.x;
  Theorem input = logic_assume(g);
  WordEarPath p = word_ear_indices(X,Y,logic_and_left(input),logic_and_right(input));
  Symbol pack = require_drawn_word_path(s), path = require_drawn_vertex_path(s), injOn = require_graph_injective_on(s);
  Theorem pAlias = topology_opened(pack,Y,Y);
  Symbol record = pair(p.n,p.word);
  Theorem pathDef = topology_opened(path,X,record);
  ThmBody clauses = topology_application(get_thm(pathDef)->f,boolean.And), rest = topology_application(clauses.y,boolean.And);
  ThmBody memberships = topology_application(rest.y,boolean.And);
  Theorem injDef = topology_opened(injOn,Y,p.vertices);
  Theorem inject = word_ear_injective(&p,get_thm(injDef)->f,g);
  inject = fol_rewrite_reverse(inject,injDef);
  Theorem allVertices = word_ear_reads(&p,p.index,false,memberships.x,g);
  Theorem allEdges = word_ear_reads(&p,p.index,true,memberships.y,g);
  Theorem result = conjoin(p.natural,conjoin(inject,conjoin(allVertices,allEdges)));
  result = fol_rewrite_reverse(topology_matched(result,get_thm(pathDef)->f),pathDef);
  result = fol_rewrite_reverse(result,proof_congruence(path,proof_refl(X),pAlias));
  Theorem aligned = topology_guarded_argument(require_graph_apply(s),p.lastShape,Y,true);
  Theorem ends = topology_equal_chain(aligned,logic_eq_symmetry(p.terminal));
  Theorem recordEq = topology_exact_under(g,pAlias);
  Symbol b = context.Bvar0;
  Theorem index = fol_object_congruence(recordEq,step_index(fst(b)));
  Theorem last = fol_object_congruence(recordEq,at(snd(b),step_index(fst(b))));
  result = topology_matched(conjoin(result,conjoin(topology_equal_chain(index,p.lastShape),
      topology_equal_chain(last,ends))),statement.y);
  fol_operators_end(extra,12);
  drawn_end(&scopes);
  return result;
}

static Theorem word_ear_edges_apart(const WordEarPath *p, Symbol kept, Theorem fresh, Symbol concrete) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(fresh)->x, op = require_drawn_path_edges(s), nextEdges = unary(op,concrete);
  Symbol bvar = context.Bvar0, rel = neg(set_in(set_upair(fst(bvar),snd(bvar)),ctx_lift(kept)));
  Theorem definition = set_disjoint_definition(kept,nextEdges);
  Symbol all = get_thm(definition)->f, edge = fol_witness(all,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(edge,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x), inEar = set_in(edge,nextEdges), k = both(h,inEar);
  Theorem open = topology_opened(op,concrete,concrete);
  ThmBody image = topology_application(get_thm(open)->f,sets.Image);
  Theorem chosen = fol_rewrite(logic_and_right(logic_assume(k)),proof_congruence(sets.In,proof_refl(edge),open));
  Theorem indices = fol_rewrite(chosen,set_image_membership(edge,image.x,image.y));
  Symbol i = fol_witness(get_thm(indices)->y,true), a = at(p->word,i), b = at(p->word,step_index(i)), represented = set_upair(a,b);
  Theorem data = fol_exists_eliminate(indices), bound = topology_matched(logic_and_left(data),set_in(i,p->index));
  Theorem missing = word_ear_adjacent(p,i,p->index,bound,rel,fresh,represented,kept,true);
  Theorem old = logic_extract(k,row.x);
  old = rewrite(old,topology_guarded_argument(sets.In,logic_and_right(data),kept,false));
  Theorem no = topology_negate_after_contradiction(refute(old,missing));
  Theorem result = fol_all_intro(all,logic_curry(topology_matched(no,row.y)));
  return fol_rewrite_reverse(result,definition);
}

static Theorem word_ear_internal(const WordEarPath *p, const DrawnPath *path, Symbol active, Symbol all, Theorem contacts) {
  DefinitionState *s = topology_state;
  Symbol i = fol_witness(all,false), z = boolean.False, g = get_thm(contacts)->x;
  Symbol first = at(p->word,z), end = term(require_list_last_or(s),p->word,z), x = at(p->word,i);
  ThmBody row = topology_application(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x), k = both(h,set_in(x,active));
  Theorem position = logic_extract(k,row.x), on = logic_and_right(logic_assume(k));
  Theorem inLast = replace_set(i,logic_and_left(position),logic_weaken(k,p->lastShape));
  Theorem index = replace_set(i,inLast,logic_eq_symmetry(logic_weaken(k,p->ordinalIndex)));
  Theorem valid[2];
  topology_finite_index_bounds(path->indices,i,logic_weaken(k,path->indexNatural),index,&valid[0],&valid[1]);
  Theorem start = topology_natural_zero_successor(path->indices,logic_weaken(k,path->indexNatural));
  Theorem endIndex = topology_ordinal_self_successor_member(path->indices,k);
  endIndex = rewrite(endIndex,topology_guarded_argument(sets.In,logic_weaken(k,p->ordinalIndex),path->vertices,false));
  Theorem notFirst = different_vertices(path,i,z,valid[0],start,logic_and_right(position));
  Theorem notEndIndex = member_not_equal(i,p->last,inLast);
  Theorem notEnd = different_vertices(path,i,p->last,valid[0],endIndex,notEndIndex);
  notEnd = rewrite(notEnd,fol_object_congruence(logic_eq_symmetry(logic_weaken(k,p->terminal)),
      neg(eq_value(ctx_lift(x),context.Bvar0))));
  Theorem member = word_ear_range_at(p,i,valid[0]);
  Theorem intersection = fol_rewrite_reverse(conjoin(member,on),set_intersection_membership(x,p->range,active));
  Theorem possible = fol_rewrite(replace_set(x,intersection,logic_weaken(k,contacts)),set_upair_membership(x,first,end));
  Symbol goals[] = {eq_value(x,first),eq_value(x,end)};
  Theorem exclusions[] = {notFirst,notEnd}, failure[2];
  for (unsigned j = 0; j < 2; ++j) {
    Symbol q = both(k,goals[j]);
    failure[j] = refute(logic_and_right(logic_assume(q)),logic_weaken(q,exclusions[j]));
  }
  Theorem absent = topology_negate_after_contradiction(logic_or_cases(possible,failure[0],failure[1]));
  return fol_all_intro(all,logic_curry(topology_matched(absent,row.y)));
}

static Theorem graph_word_drawn_ear(void) {
  DefinitionState *s = topology_state;
  require_topology_theorem(s,jordan_challenge("graph-word-drawn-path"));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolFold extra[12];
  word_ear_ops(extra);
  ThmBody statement = law("graph-word-drawn-ear");
  Symbol graph = fst(X), kept = snd(X), g = statement.x, active = set_bigunion(kept);
  Theorem given = logic_assume(g), word = logic_and_left(given), tail = logic_and_right(given);
  Theorem first = logic_and_left(tail), rest = logic_and_right(tail), end = logic_and_left(rest);
  Theorem facts = logic_and_right(rest), distinct = logic_and_left(facts), geometry = logic_and_right(facts);
  Theorem proof = topology_implication("graph-word-drawn-path",graph,Y,conjoin(word,distinct));
  WordEarPath p = word_ear_indices(graph,Y,word,distinct);
  Symbol record = pair(p.n,Y), pack = require_drawn_word_path(s), ear = require_drawn_ear(s), path = require_drawn_vertex_path(s);
  Theorem pAlias = topology_opened(pack,Y,Y);
  Theorem typed = fol_rewrite(logic_and_left(proof),proof_congruence(path,proof_refl(graph),pAlias));
  DrawnPath pView = path_index_view(pair(graph,record),typed);
  Theorem definition = topology_opened(ear,X,record);
  ThmBody shape = topology_application(get_thm(definition)->f,boolean.And);
  ThmBody suffix = topology_application(topology_application(shape.y,boolean.And).y,boolean.And);
  Theorem fresh = word_ear_edges_apart(&p,kept,logic_and_right(geometry),record);
  Theorem allNew = word_ear_internal(&p,&pView,active,suffix.y,logic_and_left(geometry));
  Theorem converted = topology_equal_chain(topology_guarded_argument(require_graph_apply(s),p.lastShape,Y,true),
      logic_eq_symmetry(p.terminal));
  end = rewrite(end,topology_guarded_argument(sets.In,logic_eq_symmetry(converted),active,false));
  Theorem output = conjoin(typed,conjoin(fresh,conjoin(conjoin(first,end),allNew)));
  output = fol_rewrite_reverse(topology_matched(output,get_thm(definition)->f),definition);
  output = fol_rewrite_reverse(output,proof_congruence(ear,proof_refl(X),pAlias));
  Theorem result = topology_matched(output,statement.y);
  fol_operators_end(extra,12);
  drawn_end(&scopes);
  return result;
}

static Theorem drawn_ear_exists(void) {
  DefinitionState *s = topology_state;
  require_topology_theorem(s,jordan_challenge("graph-external-ear-word"));
  require_topology_theorem(s,jordan_challenge("graph-word-drawn-ear"));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolFold extra[12];
  word_ear_ops(extra);
  ThmBody statement = law("drawn-ear-exists");
  Theorem ear = topology_implication("graph-external-ear-word",X,Y,logic_assume(statement.x));
  Symbol word = fol_witness(get_thm(ear)->y,true), path = unary(require_drawn_word_path(s),word);
  Theorem exact = topology_implication("graph-word-drawn-ear",pair(X,Y),word,fol_exists_eliminate(ear));
  Theorem result = fol_exists_intro(statement.y,path,exact);
  fol_operators_end(extra,12);
  drawn_end(&scopes);
  return result;
}
