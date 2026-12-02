typedef struct {
  Symbol carrier, edge, node, face;
  Theorem finite, edgePerm, nodePerm, facePerm, composition;
} FiniteMapView;

static FiniteMapView finite_map_view(Symbol map, Theorem valid) {
  Symbol op = require_is_finite_map(topology_state);
  Theorem facts = fol_rewrite(valid,topology_opened(op,map,map));
  Theorem fields = logic_and_right(facts), rest = logic_and_right(fields);
  Theorem tail = logic_and_right(rest);
  Symbol permutations = snd(map), successors = snd(permutations);
  return (FiniteMapView){fst(map),fst(permutations),fst(successors),snd(successors),
      logic_and_left(facts),logic_and_left(fields),logic_and_left(rest),
      logic_and_left(tail),logic_and_right(tail)};
}

static Theorem use_map_law(Theorem law, Theorem premise) {
  Symbol guard = get_thm(premise)->x;
  ThmBody shape = topology_application(get_thm(law)->f,boolean.Impl);
  return logic_apply(logic_from_truth(guard,law),topology_matched(premise,shape.x));
}

static Theorem union_permutation(const FiniteMapView maps[2], Symbol first, Symbol second,
                                 Theorem firstPerm, Theorem secondPerm, Theorem disjoint) {
  Symbol input = pair(pair(maps[0].carrier,first),pair(maps[1].carrier,second));
  Theorem law = four_color_finitary_fact(topology_state,"permutation-disjoint-union",input,Y);
  return use_map_law(law,conjoin(disjoint,conjoin(firstPerm,secondPerm)));
}

static Theorem union_map_row(Theorem values, unsigned block, Symbol dart, Theorem member) {
  Theorem rows = logic_and_right(logic_weaken(get_thm(member)->x,values));
  Theorem side = block ? logic_and_right(rows) : logic_and_left(rows);
  return fol_apply_bounded(fol_all_eliminate(side,dart),member,NULL);
}

static Theorem union_composition_at(const FiniteMapView *map, const Theorem steps[3],
                                    unsigned block, Symbol dart, Symbol unionFace, Symbol unionNode,
                                    Theorem member) {
  Symbol h = get_thm(member)->x, apply = require_graph_apply(topology_state);
  Symbol edge = at(map->edge,dart), face = at(map->face,edge);
  Splice E = permutation_data(map->carrier,map->edge,0,0,logic_weaken(h,map->edgePerm));
  Splice F = permutation_data(map->carrier,map->face,0,0,logic_weaken(h,map->facePerm));
  Theorem edgeIn = permutation_at(&E,dart,member);
  Theorem faceIn = permutation_at(&F,edge,edgeIn);
  Theorem edgeValue = union_map_row(steps[0],block,dart,member);
  Theorem faceValue = union_map_row(steps[1],block,edge,edgeIn);
  Theorem nodeValue = union_map_row(steps[2],block,face,faceIn);
  Theorem faceOnEdge = topology_equal_chain(topology_guarded_argument(apply,edgeValue,unionFace,true),faceValue);
  Theorem nodeOnFace = topology_equal_chain(topology_guarded_argument(apply,faceOnEdge,unionNode,true),nodeValue);
  Theorem old = fol_apply_bounded(fol_all_eliminate(logic_weaken(h,map->composition),dart),member,NULL);
  return topology_equal_chain(nodeOnFace,old);
}

static Theorem union_composition(const FiniteMapView maps[2], const Theorem steps[3],
                                 Symbol statement, Symbol guard) {
  Symbol dart = fol_witness(statement,false), a = maps[0].carrier, b = maps[1].carrier;
  Symbol face = set_union2(maps[0].face,maps[1].face), node = set_union2(maps[0].node,maps[1].node);
  ThmBody row = topology_application(get_thm(fol_evaluate(dart,fol_body(statement,false)))->f,boolean.Impl);
  Symbol h = both(guard,row.x);
  Theorem inUnion = topology_matched(logic_and_right(logic_assume(h)),set_in(dart,set_union2(a,b)));
  Theorem cases = fol_rewrite(inUnion,set_union2_membership(dart,a,b));
  Symbol left = both(h,set_in(dart,a)), right = both(h,set_in(dart,b));
  Theorem p = union_composition_at(&maps[0],steps,0,dart,face,node,logic_and_right(logic_assume(left)));
  Theorem q = union_composition_at(&maps[1],steps,1,dart,face,node,logic_and_right(logic_assume(right)));
  Theorem value = logic_or_cases(cases,p,q);
  return fol_all_intro(statement,logic_curry(topology_matched(value,row.y)));
}

static Theorem union_row_contract(const Theorem steps[3], unsigned block, Symbol all, Symbol guard) {
  Symbol dart = fol_witness(all,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(dart,fol_body(all,false)))->f,boolean.Impl);
  Theorem member = logic_and_right(logic_assume(both(guard,row.x)));
  Theorem edge = union_map_row(steps[0],block,dart,member);
  Theorem face = union_map_row(steps[1],block,dart,member);
  Theorem node = union_map_row(steps[2],block,dart,member);
  return fol_all_intro(all,logic_curry(topology_matched(conjoin(edge,conjoin(node,face)),row.y)));
}

static Theorem disjoint_finite_map_union(void) {
  DefinitionState *s = topology_state;
  require_four_color_finitary_theorem(s,four_color_finitary_challenge("permutation-disjoint-union"));
  (void)topology_cardinal_truth("finite-union",X,Y);
  FolFold uniform[12];
  topology_uniform_scopes(uniform);
  FolOperator operators[] = {{require_permutation_on(s),0,2},{require_graph_apply(s),0,2},
                             {require_is_finite_map(s),0,1},{require_finite(s),0,1}};
  FolFold folds[sizeof operators / sizeof *operators];
  fol_operators_begin(folds,sizeof operators / sizeof *operators,operators);
  Symbol challenge = definition_require(s,&jordan_challenge("disjoint-finite-map-union")->recipe);
  ThmBody law = topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Symbol g = law.x;
  Theorem given = logic_assume(g), right = logic_and_right(given), disjoint = logic_and_right(right);
  FiniteMapView maps[] = {finite_map_view(X,logic_and_left(given)),finite_map_view(Y,logic_and_left(right))};
  Theorem steps[3];
  steps[0] = union_permutation(maps,maps[0].edge,maps[1].edge,maps[0].edgePerm,maps[1].edgePerm,disjoint);
  steps[1] = union_permutation(maps,maps[0].face,maps[1].face,maps[0].facePerm,maps[1].facePerm,disjoint);
  steps[2] = union_permutation(maps,maps[0].node,maps[1].node,maps[0].nodePerm,maps[1].nodePerm,disjoint);
  Theorem finite = use_map_law(topology_cardinal_truth("finite-union",maps[0].carrier,maps[1].carrier),
                                conjoin(maps[0].finite,maps[1].finite));
  ThmBody conclusion = topology_application(law.y,boolean.And);
  Symbol valid = require_is_finite_map(s), map = topology_application(conclusion.x,valid).x;
  Theorem mapEq = topology_opened(valid,map,map);
  Symbol all = get_thm(mapEq)->f;
  for (unsigned i = 0; i < 4; ++i)
    all = topology_application(all,boolean.And).y;
  Theorem composition = union_composition(maps,steps,all,g);
  Theorem fields = conjoin(finite,conjoin(logic_and_left(steps[0]),
      conjoin(logic_and_left(steps[2]),conjoin(logic_and_left(steps[1]),composition))));
  Theorem known = fol_rewrite_reverse(topology_matched(fields,get_thm(mapEq)->f),mapEq);
  ThmBody rows = topology_application(conclusion.y,boolean.And);
  Theorem result = conjoin(known,conjoin(union_row_contract(steps,0,rows.x,g),union_row_contract(steps,1,rows.y,g)));
  fol_operators_end(folds,sizeof operators / sizeof *operators);
  topology_uniform_end(uniform);
  return result;
}
