typedef struct {
  DrawnPath path;
  Symbol vertices, edges, darts, edgeBody;
  Theorem edgeImage;
} PathDarts;

static void path_dart_vertices(const PathDarts *p, Symbol i, Theorem inIndex, Theorem members[2], Theorem *apart) {
  Symbol g = get_thm(inIndex)->x, next = step_index(i), edges = p->path.indices;
  topology_finite_index_bounds(edges,i,logic_weaken(g,p->path.indexNatural),inIndex,&members[0],&members[1]);
  if (!apart)
    return;
  Theorem iNat = topology_walk_set_apply("nat-member",edges,i,conjoin(logic_weaken(g,p->path.indexNatural),inIndex));
  Theorem different = member_not_equal(i,next,index_inside_after(i,iNat));
  *apart = different_vertices(&p->path,i,next,members[0],members[1],different);
}

static Theorem path_dart_order(Symbol dart, Symbol a, Symbol b, Theorem shape, Theorem edge, Theorem apart) {
  Symbol g = get_thm(edge)->x, u = fst(dart), v = snd(dart);
  Theorem left = subarc_pair_member(u,u,v,eq_under(g,u),false);
  left = replace_set(u,left,edge);
  Theorem cases = fol_rewrite(left,set_upair_membership(u,a,b));
  Symbol end[2] = {a,b};
  Theorem branches[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol first = end[i], second = end[1-i], h = both(g,eq_value(u,first));
    Theorem firstEq = logic_and_right(logic_assume(h));
    Theorem opposite = subarc_pair_member(second,a,b,eq_under(h,second),i == 0);
    opposite = replace_set(second,opposite,logic_eq_symmetry(logic_weaken(h,edge)));
    Symbol k = both(h,eq_value(second,u));
    Theorem clash = topology_equal_chain(logic_and_right(logic_assume(k)),logic_weaken(k,firstEq));
    Theorem distinct = logic_weaken(k,i ? apart : neg_eq_flip(a,b,apart));
    Theorem off = topology_negate_after_contradiction(refute(clash,distinct));
    Theorem secondEq = logic_eq_symmetry(resolve_second(second,u,v,opposite,off));
    Theorem endpoints = logic_eq_congruence(boolean.Pair,firstEq,secondEq);
    Theorem order = topology_equal_chain(logic_weaken(h,shape),endpoints);
    branches[i] = logic_or_intro(order,eq_value(dart,pair(second,first)),i == 1);
  }
  return logic_or_cases(cases,branches[0],branches[1]);
}

static Theorem path_dart_to_index(const PathDarts *p, Symbol dart, Symbol present, Theorem member) {
  Theorem fields = fol_rewrite(member,drawn_dart_member(dart,p->vertices,p->edges));
  Theorem shape = logic_and_left(fol_rewrite(logic_and_left(fields),set_product_membership(dart,p->vertices,p->vertices)));
  Symbol unordered = dart_edge(dart);
  Theorem inImage = fol_rewrite(logic_and_right(fields),proof_congruence(sets.In,proof_refl(unordered),p->edgeImage));
  Theorem exists = fol_rewrite(inImage,set_image_membership(unordered,p->path.indices,p->edgeBody));
  Symbol i = fol_witness(get_thm(exists)->y,true), a = at(p->path.seq,i), b = at(p->path.seq,step_index(i));
  Theorem located = fol_exists_eliminate(exists), inIndex = topology_matched(logic_and_left(located),set_in(i,p->path.indices));
  Theorem edge = topology_matched(logic_and_right(located),eq_value(unordered,set_upair(a,b)));
  Theorem bounds[2], apart;
  path_dart_vertices(p,i,inIndex,bounds,&apart);
  Theorem alternatives = path_dart_order(dart,a,b,shape,edge,apart);
  return fol_exists_intro(present,i,conjoin(inIndex,alternatives));
}

static Theorem path_dart_from_index(const PathDarts *p, Symbol dart, Theorem present) {
  Symbol g = get_thm(present)->x, i = fol_witness(get_thm(present)->y,true);
  Symbol a = at(p->path.seq,i), b = at(p->path.seq,step_index(i)), actual = set_upair(a,b);
  Theorem row = fol_exists_eliminate(present), inIndex = topology_matched(logic_and_left(row),set_in(i,p->path.indices));
  Theorem inPrefix[2];
  path_dart_vertices(p,i,inIndex,inPrefix,NULL);
  Theorem inV[2];
  inV[0] = fol_apply_bounded(fol_all_eliminate(logic_weaken(g,p->path.vertexFacts),i),inPrefix[0],NULL);
  inV[1] = fol_apply_bounded(fol_all_eliminate(logic_weaken(g,p->path.vertexFacts),step_index(i)),inPrefix[1],NULL);
  Theorem edgeImage = set_image_membership(actual,p->path.indices,p->edgeBody);
  Theorem witness = fol_exists_intro(get_thm(edgeImage)->f,i,conjoin(inIndex,eq_under(g,actual)));
  Theorem edgeIn = fol_rewrite_reverse(fol_rewrite_reverse(witness,edgeImage),
                                        proof_congruence(sets.In,proof_refl(actual),p->edgeImage));
  Symbol ends[] = {a,b};
  Symbol directions = term(boolean.Or,eq_value(dart,pair(a,b)),eq_value(dart,pair(b,a)));
  Theorem alternatives = topology_matched(logic_and_right(row),directions), branches[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol oriented = pair(ends[k],ends[1-k]), h = both(g,eq_value(dart,oriented));
    Theorem pairLaw = set_product_membership(oriented,p->vertices,p->vertices);
    Theorem coordinates = conjoin(eq_under(h,oriented),conjoin(logic_weaken(h,inV[k]),logic_weaken(h,inV[1-k])));
    Theorem isPair = fol_rewrite_reverse(topology_matched(coordinates,get_thm(pairLaw)->f),pairLaw);
    Theorem edgeFact = logic_weaken(h,edgeIn);
    if (k)
      edgeFact = fol_rewrite(edgeFact,proof_congruence(sets.In,set_upair_commutative(a,b),proof_refl(p->edges)));
    Theorem normal = drawn_dart_member(oriented,p->vertices,p->edges);
    Theorem inD = fol_rewrite_reverse(topology_matched(conjoin(isPair,edgeFact),get_thm(normal)->f),normal);
    Theorem equal = logic_eq_symmetry(logic_and_right(logic_assume(h)));
    branches[k] = rewrite(inD,topology_guarded_argument(sets.In,equal,p->darts,false));
  }
  return logic_or_cases(alternatives,branches[0],branches[1]);
}

static Theorem drawn_path_darts(void) {
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator operators[] = {{require_drawn_darts(topology_state),0,2},{require_drawn_path_edges(topology_state),0,1}};
  FolFold extra[2];
  fol_operators_begin(extra,2,operators);
  ThmBody statement = law("drawn-path-darts"), membership = topology_application(statement.y,equality_axioms.Eq);
  Symbol g = statement.x, graph = fst(X), path = snd(X), verts = fst(graph), edgesOp = require_drawn_path_edges(topology_state);
  Symbol edges = unary(edgesOp,path), d = drawn_dart_set(verts,edges);
  Theorem edgeImage = topology_opened(edgesOp,path,path);
  ThmBody image = topology_application(get_thm(edgeImage)->f,sets.Image);
  PathDarts p = {path_index_view(X,logic_assume(g)),verts,edges,d,image.y,edgeImage};
  Symbol yes = both(g,membership.x), present = both(g,membership.y);
  Theorem forward = path_dart_to_index(&p,Y,membership.y,logic_and_right(logic_assume(yes)));
  Theorem backward = path_dart_from_index(&p,Y,logic_and_right(logic_assume(present)));
  Theorem result = logic_equivalence(logic_curry(forward),logic_curry(topology_matched(backward,membership.x)));
  fol_operators_end(extra,2);
  drawn_end(&scopes);
  return result;
}
