typedef struct {
  DrawnPath path;
  Drawing graph;
  Symbol data, kept, added, oldVertices, middle, middleBody, newVertices, edgeBody;
  Theorem retained, apartEdges, endVertices, fresh, typedPath;
} EarSize;

static Theorem ear_cardinal(const char *name, Symbol a, Symbol b, Theorem premise) {
  return apply(premise,topology_cardinal_truth(name,a,b));
}

static Theorem ear_index_finite(Symbol index, Theorem natural, Theorem *value) {
  DefinitionState *s = topology_state;
  *value = apply(natural,cardinal_natural_value(s,index));
  Symbol op = require_finite(s), nat = require_natural(s);
  Theorem known = fol_predicate_congruence(logic_eq_symmetry(*value),unary(nat,context.Bvar0));
  Theorem expanded = rewrite(natural,known);
  Theorem result = fol_rewrite_reverse(expanded,topology_opened(op,index,index));
  return topology_matched(result,unary(op,index));
}

static Theorem ear_middle_count(const EarSize *s, Theorem finite, Theorem size, Theorem *middleFinite) {
  const DrawnPath *p = &s->path;
  Symbol d = p->indices, m = s->middle, z = boolean.False, one = set_singleton(z), g = get_thm(finite)->x;
  Theorem subset = logic_from_truth(g,proof_equation(set_difference_subset(d,one)));
  *middleFinite = ear_cardinal("finite-subset",m,d,conjoin(finite,subset));
  Symbol h = both(g,set_in(z,m));
  Theorem test = fol_rewrite(logic_and_right(logic_assume(h)),set_difference_membership(z,d,one));
  Theorem own = fol_rewrite_reverse(eq_under(h,z),set_singleton_membership(z,z));
  Theorem no = topology_negate_after_contradiction(refute(own,logic_and_right(test)));
  Theorem insert = ear_cardinal("finite-insert",m,z,conjoin(*middleFinite,no));
  Theorem zero = topology_natural_zero_successor(p->n,p->natural);
  Theorem absorb = apply(zero,set_insert_absorb(d,z));
  Theorem first = topology_exact_under(g,set_lattice_commutative(true,m,one));
  Theorem rest = topology_exact_under(g,topology_chain(set_union_difference(one,d),set_lattice_commutative(true,one,d)));
  Theorem all = topology_equal_chain(first,topology_equal_chain(rest,absorb));
  Symbol cap = require_cardinality(topology_state);
  Theorem count = topology_equal_chain(logic_eq_symmetry(logic_and_right(insert)),fol_object_congruence(all,unary(cap,context.Bvar0)));
  Theorem result = topology_equal_chain(count,size);
  return topology_walk_set_apply("successor-injective",unary(cap,m),p->n,result);
}

static Theorem ear_indexed_image_injective(const EarSize *s, bool vertices, Symbol domain, Symbol body, Symbol g) {
  const DrawnPath *p = &s->path;
  Symbol all = fun_graph_injectivity_predicate(domain,body), w = fol_witness(all,false), a = fst(w), b = snd(w);
  ThmBody detail = topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  ThmBody arrow = topology_application(detail.y,boolean.Impl);
  Symbol h = both(both(g,detail.x),arrow.x);
  Theorem given = topology_matched(logic_extract(h,detail.x),both(set_in(a,domain),set_in(b,domain)));
  Theorem equal = logic_and_right(logic_assume(h)), result;
  if (vertices) {
    Symbol one = set_singleton(boolean.False), index[] = {a,b};
    Theorem from[] = {logic_and_left(given),logic_and_right(given)}, valid[2];
    for (unsigned k = 0; k < 2; ++k) {
      Symbol i = index[k];
      Theorem actual = logic_and_left(fol_rewrite(from[k],set_difference_membership(i,p->indices,one)));
      Theorem either = logic_or_intro(actual,eq_value(i,p->indices),false);
      valid[k] = fol_rewrite_reverse(either,topology_exact_truth(topology_walk_set_truth("successor-membership",p->indices,i)));
    }
    Theorem proof = guarded_all_at(p->injective,w,conjoin(valid[0],valid[1]));
    result = logic_apply(proof,topology_matched(equal,topology_application(get_thm(proof)->y,boolean.Impl).x));
  } else {
    result = topology_implication("drawn-path-edge-index",s->data,pair(a,b),
        conjoin(logic_weaken(h,s->typedPath),conjoin(given,equal)));
  }
  return fol_all_intro(all,logic_curry(logic_curry(topology_matched(result,arrow.y))));
}

static Theorem ear_image_size(const EarSize *s, bool vertices, Symbol dom, Symbol body, Symbol valueSet,
                              Theorem indexFinite, Theorem count, Theorem alias, Theorem *finiteOut) {
  DefinitionState *st = topology_state;
  Symbol g = get_thm(indexFinite)->x, graph = fun_graph(st,dom,body), target = set_image(dom,body);
  Theorem universal = ear_indexed_image_injective(s,vertices,dom,body,g);
  Symbol unfold[] = {require_function(st),require_injective_function(st),require_function_domain(st),require_function_image(st)};
  FolFold scopes[4];
  for (unsigned i = 0; i < 4; ++i)
    fol_unfold_begin(scopes+i,unfold[i]);
  Theorem inj = bool_implication_transitive(universal,fun_graph_injective(st,dom,body));
  Theorem domain = logic_from_truth(g,proof_equation(fun_graph_domain(st,dom,body)));
  Theorem extent = logic_from_truth(g,proof_equation(fun_graph_range(st,dom,body)));
  Theorem bijection = apply(conjoin(inj,conjoin(domain,extent)),cardinal_bijection_cardinality(st,dom,target,graph));
  for (unsigned i = 4; i > 0; --i)
    fol_fold_end(scopes+i-1);
  Theorem finite = ear_cardinal("finite-image",dom,body,indexFinite);
  *finiteOut = rewrite(finite,fol_predicate_congruence(logic_eq_symmetry(alias),unary(require_finite(st),context.Bvar0)));
  Symbol card = require_cardinality(st);
  Theorem view = fol_object_congruence(alias,unary(card,context.Bvar0));
  return topology_equal_chain(topology_matched(view,eq_value(unary(card,valueSet),unary(card,target))),
      topology_equal_chain(logic_eq_symmetry(bijection),count));
}

static Theorem ear_vertex_on_new_edge(const EarSize *s, Symbol v, Symbol edge, Theorem survives, Theorem member) {
  Symbol g = get_thm(member)->x;
  Theorem equation = set_bigunion_membership(v,s->added);
  Theorem inside = fol_exists_intro(get_thm(equation)->f,edge,conjoin(logic_weaken(g,survives),member));
  return fol_rewrite_reverse(inside,equation);
}

static Theorem ear_new_vertex_image(const EarSize *s, Symbol v, Symbol i, Theorem vertex, Theorem bounds) {
  const DrawnPath *p = &s->path;
  Symbol g = get_thm(vertex)->x, z = boolean.False, end = step_index(p->n), small = s->oldVertices;
  Symbol images = s->newVertices, at0 = eq_value(i,z), atEnd = eq_value(i,end);
  Symbol h = both(g,at0), rest = both(g,neg(at0)), k = both(rest,atEnd), inside = both(rest,neg(atEnd));
  const Symbol tags[] = {h,k};
  Theorem cases[2];
  for (unsigned j = 0; j < 2; ++j) {
    Theorem key = logic_and_right(logic_assume(tags[j]));
    Theorem mapped = topology_guarded_argument(require_graph_apply(topology_state),key,p->seq,true);
    Theorem value = topology_equal_chain(logic_weaken(tags[j],vertex),mapped);
    Theorem old = logic_weaken(tags[j],j ? logic_and_right(s->endVertices) : logic_and_left(s->endVertices));
    Theorem member = rewrite(old,topology_guarded_argument(sets.In,logic_eq_symmetry(value),small,false));
    cases[j] = logic_or_intro(member,set_in(v,images),false);
  }
  Theorem tested = fol_rewrite(logic_weaken(inside,bounds),topology_exact_truth(topology_walk_set_truth("successor-membership",p->indices,i)));
  Theorem required = logic_eq_symmetry(logic_weaken(inside,topology_walk_next_as_successor(p->n,p->natural)));
  Symbol likeEnd = eq_value(i,p->indices), pertains = set_in(i,p->indices);
  Symbol tooLate = both(inside,likeEnd), inTime = both(inside,pertains);
  Theorem endEq = topology_equal_chain(logic_and_right(logic_assume(tooLate)),logic_weaken(tooLate,required));
  Theorem contradiction = logic_contradiction(endEq,logic_extract(tooLate,neg(atEnd)),pertains);
  Theorem index = logic_or_cases(tested,logic_and_right(logic_assume(inTime)),contradiction);
  Theorem unused = fol_rewrite_reverse(logic_extract(inside,neg(at0)),proof_diagonal_congruence(boolean.Not,set_singleton_membership(i,z)));
  Theorem membership = fol_rewrite_reverse(conjoin(index,unused),set_difference_membership(i,p->indices,set_singleton(z)));
  Theorem form = set_image_membership(v,s->middle,s->middleBody);
  Theorem appended = fol_exists_intro(get_thm(form)->f,i,conjoin(membership,logic_weaken(inside,vertex)));
  appended = fol_rewrite_reverse(appended,form);
  Theorem selected = logic_or_intro(appended,set_in(v,small),true);
  Theorem noEnd = logic_or_cases(logic_from_truth(rest,proof_symm(bool_or_complement(atEnd))),cases[1],selected);
  Theorem completed = logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(at0))),cases[0],noEnd);
  return fol_rewrite_reverse(completed,set_union2_membership(v,small,images));
}

static Theorem ear_original_vertex_image(const EarSize *s, Symbol v, Theorem membership, Theorem openedEdges) {
  const DrawnPath *p = &s->path;
  Symbol g = get_thm(membership)->x;
  Theorem edgeExists = fol_rewrite(membership,set_bigunion_membership(v,s->added));
  Symbol e = fol_witness(get_thm(edgeExists)->y,true);
  Theorem data = fol_exists_eliminate(edgeExists);
  Theorem inImage = replace_set(e,logic_and_left(data),logic_weaken(g,openedEdges));
  Theorem origin = fol_rewrite(inImage,set_image_membership(e,p->indices,s->edgeBody));
  Symbol i = fol_witness(get_thm(origin)->y,true), j = step_index(i), a = at(p->seq,i), b = at(p->seq,j);
  Theorem record = fol_exists_eliminate(origin), inList = topology_matched(logic_and_left(record),set_in(i,p->indices));
  Theorem inEdge = replace_set(v,logic_and_right(data),topology_matched(logic_and_right(record),eq_value(e,set_upair(a,b))));
  Theorem endpoints = fol_rewrite(inEdge,set_upair_membership(v,a,b));
  Theorem valid[2], options[2];
  topology_finite_index_bounds(p->indices,i,logic_weaken(g,p->indexNatural),inList,&valid[0],&valid[1]);
  Symbol indexes[] = {i,j}, positions[] = {a,b};
  for (unsigned k = 0; k < 2; ++k) {
    Symbol h = both(g,eq_value(v,positions[k]));
    options[k] = ear_new_vertex_image(s,v,indexes[k],logic_and_right(logic_assume(h)),logic_weaken(h,valid[k]));
  }
  return logic_or_cases(endpoints,options[0],options[1]);
}

static Theorem ear_inside_image(const EarSize *s, Symbol v, Theorem inImage, Theorem openedEdges) {
  const DrawnPath *p = &s->path;
  Symbol g = get_thm(inImage)->x;
  Theorem ex = fol_rewrite(inImage,set_image_membership(v,s->middle,s->middleBody));
  Symbol i = fol_witness(get_thm(ex)->y,true), u = at(p->seq,i), w = at(p->seq,step_index(i)), edge = set_upair(u,w);
  Theorem data = fol_exists_eliminate(ex);
  Theorem typed = fol_rewrite(logic_and_left(data),set_difference_membership(i,p->indices,set_singleton(boolean.False)));
  Theorem formula = set_image_membership(edge,p->indices,s->edgeBody);
  Theorem atPoint = fol_exists_intro(get_thm(formula)->f,i,conjoin(logic_and_left(typed),eq_under(g,edge)));
  Theorem newEdge = fol_rewrite_reverse(atPoint,formula);
  newEdge = replace_set(edge,newEdge,logic_eq_symmetry(logic_weaken(g,openedEdges)));
  Theorem member = subarc_pair_member(v,u,w,logic_and_right(data),false);
  return ear_vertex_on_new_edge(s,v,edge,newEdge,member);
}

static Theorem ear_vertices_exact(const EarSize *s, Theorem openedEdges) {
  Symbol g = get_thm(openedEdges)->x, old = s->oldVertices, added = set_bigunion(s->added), new = s->newVertices;
  Symbol sets[] = {set_union2(old,added),set_union2(old,new)};
  Theorem proofs[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol a = sets[k], b = sets[1-k], v = set_subset_witness(a,b), h = both(g,set_in(v,a));
    Symbol source = k ? new : added, other = k ? added : new;
    Theorem or = fol_rewrite(logic_and_right(logic_assume(h)),set_union2_membership(v,old,source));
    Theorem stay = logic_and_right(logic_assume(both(h,set_in(v,old))));
    stay = fol_rewrite_reverse(logic_or_intro(stay,set_in(v,other),false),set_union2_membership(v,old,other));
    Theorem inNew = logic_and_right(logic_assume(both(h,set_in(v,source))));
    Theorem enters = k ? ear_inside_image(s,v,inNew,openedEdges) : ear_original_vertex_image(s,v,inNew,openedEdges);
    if (k)
      enters = fol_rewrite_reverse(logic_or_intro(enters,set_in(v,old),true),set_union2_membership(v,old,other));
    proofs[k] = set_subset_intro(a,b,logic_curry(logic_or_cases(or,stay,enters)));
  }
  Theorem exact = fol_rewrite(conjoin(proofs[0],proofs[1]),set_extensionality(sets[0],sets[1]));
  return topology_equal_chain(topology_exact_under(g,set_bigunion_union(s->kept,s->added)),exact);
}

static Theorem ear_vertices_disjoint(const EarSize *s, Symbol g) {
  const DrawnPath *p = &s->path;
  Symbol old = s->oldVertices, new = s->newVertices, z = boolean.False;
  Theorem definition = set_disjoint_definition(old,new);
  Symbol all = get_thm(definition)->f, v = fol_witness(all,false), h = both(g,set_in(v,old)), k = both(h,set_in(v,new));
  Theorem ex = fol_rewrite(logic_and_right(logic_assume(k)),set_image_membership(v,s->middle,s->middleBody));
  Symbol i = fol_witness(get_thm(ex)->y,true), atIndex = at(p->seq,i);
  Theorem origin = fol_exists_eliminate(ex);
  Theorem member = fol_rewrite(logic_and_left(origin),set_difference_membership(i,p->indices,set_singleton(z)));
  Theorem last = logic_eq_symmetry(logic_weaken(k,topology_walk_next_as_successor(p->n,p->natural)));
  Theorem bound = replace_set(i,logic_and_left(member),last);
  Theorem positive = fol_rewrite(logic_and_right(member),proof_diagonal_congruence(boolean.Not,set_singleton_membership(i,z)));
  Theorem no = guarded_all_at(s->fresh,i,conjoin(bound,positive));
  Theorem seen = rewrite(logic_extract(k,set_in(v,old)),topology_guarded_argument(sets.In,logic_and_right(origin),old,false));
  Theorem failure = refute(topology_matched(seen,set_in(atIndex,old)),no);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(topology_negate_after_contradiction(failure))),definition);
}

static void ear_old_finite(const EarSize *s, Theorem verticesFinite, Theorem *edges, Theorem *vertices) {
  Symbol g = get_thm(verticesFinite)->x, kept = s->kept, d = s->graph.vertices, p = set_powerset(d);
  Symbol edge = set_subset_witness(kept,p), h = both(g,set_in(edge,kept));
  Theorem inG = sub_at(edge,kept,s->graph.edges,s->retained,logic_and_right(logic_assume(h)));
  Theorem bound = edge_subset_vertices(&s->graph,edge,inG);
  Theorem all = set_subset_intro(kept,p,logic_curry(fol_rewrite(bound,set_powerset_membership(edge,d))));
  Theorem powerset = ear_cardinal("finite-powerset",d,d,verticesFinite);
  *edges = ear_cardinal("finite-subset",kept,p,conjoin(powerset,all));
  Symbol z = set_subset_witness(s->oldVertices,d), j = both(g,set_in(z,s->oldVertices));
  Theorem exists = fol_rewrite(logic_and_right(logic_assume(j)),set_bigunion_membership(z,kept));
  Symbol original = fol_witness(get_thm(exists)->y,true);
  Theorem known = fol_exists_eliminate(exists), base = sub_at(original,kept,s->graph.edges,s->retained,logic_and_left(known));
  Theorem limit = edge_subset_vertices(&s->graph,original,base);
  Theorem actual = sub_at(z,original,d,limit,logic_and_right(known));
  Theorem subset = set_subset_intro(s->oldVertices,d,logic_curry(actual));
  *vertices = ear_cardinal("finite-subset",s->oldVertices,d,conjoin(verticesFinite,subset));
}

static Theorem ear_int_add_natural(Symbol left, Symbol right, Theorem natural) {
  DefinitionState *s = topology_state;
  const DefinitionChallenge *law = arithmetic_challenge("int-add-natural");
  Symbol op = definition_require(s,&law->recipe);
  Theorem proof = require_arithmetic_theorem(s,law);
  Theorem open = topology_chain(proof_equation(proof),topology_opened(op,X,Y));
  Theorem exact = proof_template_instantiate(open,left,right);
  return apply(natural,exact);
}

static Theorem ear_count_added(Symbol a, Symbol b, Theorem first, Theorem second, Theorem disjoint,
                              Theorem increment, Symbol n, Theorem natural, Theorem alias) {
  DefinitionState *s = topology_state;
  Symbol na = require_nat_cardinality(s), joined = set_union2(a,b), add = require_integer_add(s);
  Theorem unionData = ear_cardinal("finite-disjoint-union",a,b,conjoin(first,conjoin(second,disjoint)));
  Theorem whole = ear_cardinal("finite-cardinality",joined,joined,logic_and_left(unionData));
  Theorem base = ear_cardinal("finite-cardinality",a,a,first);
  Theorem values = logic_eq_congruence(boolean.Pair,logic_eq_symmetry(base),increment);
  Theorem sum = fol_object_congruence(values,term(add,fst(context.Bvar0),snd(context.Bvar0)));
  Theorem change = fol_object_congruence(alias,unary(na,context.Bvar0));
  Theorem before = topology_equal_chain(change,topology_equal_chain(whole,logic_and_right(unionData)));
  Theorem addNat = ear_int_add_natural(unary(na,a),n,natural);
  return topology_equal_chain(before,topology_equal_chain(sum,addNat));
}

static Theorem drawn_ear_size_increments(void) {
  DefinitionState *s = topology_state;
  require_topology_theorem(s,jordan_challenge("drawn-path-edge-index"));
  (void)require_arithmetic_theorem(s,arithmetic_challenge("int-add-natural"));
  const char *card[] = {"finite-subset","finite-insert","finite-image","finite-powerset","finite-cardinality","finite-disjoint-union"};
  for (unsigned i = 0; i < sizeof card / sizeof *card; ++i)
    require_cardinal_theorem(s,cardinal_challenge(card[i]));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator operators[] = {{require_finite_graph(s),0,1},{require_finite(s),0,1},{require_simple_graph(s),0,1},
    {require_graph_edge_on(s),0,2},{require_drawn_ear(s),0,2},{require_drawn_path_edges(s),0,1},
    {require_cardinality(s),0,1},{require_nat_cardinality(s),0,1},{require_integer_nat_add(s),0,2},
    {require_integer_add(s),0,2},{sets.Disjoint,0,2},{sets.Image,2,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-ear-size-increments");
  Symbol g = statement.x, graph = fst(X), kept = snd(X), path = Y, input = pair(graph,path);
  Theorem given = logic_assume(g), finite = logic_and_left(given), state = logic_and_right(given);
  Theorem typed = fol_rewrite(finite,topology_opened(require_finite_graph(s),graph,graph));
  Theorem raw = fol_rewrite(logic_and_right(state),topology_opened(require_drawn_ear(s),X,path));
  Theorem pathProof = logic_and_left(raw), points = logic_and_right(raw), endpoints = logic_and_right(points);
  DrawnPath p = path_index_view(input,pathProof);
  Symbol edgesOp = require_drawn_path_edges(s), added = unary(edgesOp,path), mid = set_difference(p.indices,set_singleton(boolean.False));
  Symbol body = at(ctx_lift(p.seq),context.Bvar0), newV = set_image(mid,body);
  Theorem openedEdges = topology_opened(edgesOp,path,path);
  ThmBody edges = topology_application(get_thm(openedEdges)->f,sets.Image);
  EarSize e = {p,{.graph=graph,.vertices=fst(graph),.edges=snd(graph),.simple=logic_and_left(typed)},
    input,kept,added,set_bigunion(kept),mid,body,newV,edges.y,logic_and_left(state),logic_and_left(points),
    logic_and_left(endpoints),logic_and_right(endpoints),pathProof};
  Theorem size, midFinite, oldEdges, oldVertices, newEdges, newVertices;
  Theorem indexFinite = ear_index_finite(p.indices,p.indexNatural,&size);
  Theorem midCount = ear_middle_count(&e,indexFinite,size,&midFinite);
  ear_old_finite(&e,logic_and_right(typed),&oldEdges,&oldVertices);
  Theorem edgeRange = topology_exact_under(g,openedEdges);
  Theorem edgeCount = ear_image_size(&e,false,p.indices,e.edgeBody,added,indexFinite,size,edgeRange,&newEdges);
  Theorem newCount = ear_image_size(&e,true,mid,body,newV,midFinite,midCount,eq_under(g,newV),&newVertices);
  Theorem vertexUnion = ear_vertices_exact(&e,edgeRange), disparate = ear_vertices_disjoint(&e,g);
  Theorem increases = ear_count_added(e.oldVertices,newV,oldVertices,newVertices,disparate,newCount,p.n,p.natural,vertexUnion);
  Symbol last = step_index(p.n);
  Theorem byStep = logic_eq_symmetry(topology_walk_next_as_successor(p.n,p.natural));
  Theorem inRange = fol_predicate_congruence(byStep,unary(require_natural(s),context.Bvar0));
  Theorem lastNat = rewrite(p.indexNatural,inRange);
  Theorem moreEdges = ear_count_added(kept,added,oldEdges,newEdges,e.apartEdges,topology_equal_chain(edgeCount,byStep),
      last,lastNat,eq_under(g,set_union2(kept,added)));
  Theorem result = topology_matched(conjoin(increases,moreEdges),statement.y);
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  drawn_end(&scopes);
  return result;
}
