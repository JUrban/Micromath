static Theorem dart_disjoint_size(Symbol a, Symbol b, Theorem finiteA, Theorem finiteB, Theorem disjoint) {
  DefinitionState *s = topology_state;
  Symbol joined = set_union2(a,b), x = context.Bvar0, add = require_integer_add(s);
  Theorem first = ear_cardinal("finite-cardinality",a,a,finiteA);
  Theorem second = ear_cardinal("finite-cardinality",b,b,finiteB);
  Theorem unionResult = ear_cardinal("finite-disjoint-union",a,b,conjoin(finiteA,conjoin(finiteB,disjoint)));
  Theorem size = ear_cardinal("finite-cardinality",joined,joined,logic_and_left(unionResult));
  Theorem move = logic_eq_congruence(boolean.Pair,logic_eq_symmetry(first),logic_eq_symmetry(second));
  return topology_equal_chain(size,topology_equal_chain(logic_and_right(unionResult),
      fol_object_congruence(move,term(add,fst(x),snd(x)))));
}

static Symbol dart_raw_field(const EarMap *m, unsigned i) {
  const Symbol fields[] = {m->e,m->n,m->f};
  return fields[i];
}

static Symbol dart_euler_count(Symbol map, unsigned i) {
  DefinitionState *s = topology_state;
  const Symbol ops[] = {require_map_edge(s),require_map_node(s),require_map_face(s)};
  Symbol d = unary(require_map_darts(s),map), q = unary(ops[i],map);
  return unary(require_nat_cardinality(s),term(require_orbit_family(s),d,q));
}

static Theorem dart_union_orbits(const DartMapUnion *u, unsigned field) {
  const EarMap *a = &u->maps[0], *b = &u->maps[1];
  return topology_implication("disjoint-permutation-union-orbits",pair(a->d,dart_raw_field(a,field)),
      pair(b->d,dart_raw_field(b,field)),conjoin(u->disjoint,conjoin(a->fields[field],b->fields[field])));
}

static Theorem dart_union_right(const DartMapUnion *u, Theorem normal[3][4]) {
  DefinitionState *s = topology_state;
  Symbol a = u->maps[0].map, b = u->maps[1].map, all = u->joined.map, x = context.Bvar0;
  Symbol rel = require_map_euler_right(s), add = require_integer_add(s), g = get_thm(u->joined.valid)->x;
  Theorem counts[3];
  Symbol left[3], right[3], sums[3];
  for (unsigned j = 0; j < 3; ++j) {
    Theorem raw = dart_union_orbits(u,j);
    Theorem size = logic_apply(logic_and_right(raw),topology_matched(u->joined.finite,
        topology_application(get_thm(logic_and_right(raw))->y,boolean.Impl).x));
    Theorem low = primal_normal_count(normal[2][0],normal[2][j+1]);
    Theorem aEq = primal_normal_count(normal[0][0],normal[0][j+1]), bEq = primal_normal_count(normal[1][0],normal[1][j+1]);
    Theorem normalized = logic_eq_congruence(boolean.Pair,logic_eq_symmetry(aEq),logic_eq_symmetry(bEq));
    Theorem total = fol_object_congruence(normalized,term(add,fst(x),snd(x)));
    counts[j] = topology_equal_chain(low,topology_equal_chain(size,total));
    left[j] = dart_euler_count(a,j);
    right[j] = dart_euler_count(b,j);
    sums[j] = term(add,left[j],right[j]);
  }
  Theorem moved = logic_eq_congruence(boolean.Pair,logic_eq_congruence(boolean.Pair,counts[0],counts[1]),counts[2]);
  Symbol regroup = term(add,term(add,fst(fst(x)),snd(fst(x))),snd(x));
  Theorem actual = fol_object_congruence(moved,regroup);
  Theorem existing = topology_exact_under(g,topology_opened(rel,all,all));
  Symbol split = term(add,term(add,sums[0],sums[1]),sums[2]);
  Symbol side0 = term(add,term(add,left[0],left[1]),left[2]), side1 = term(add,term(add,right[0],right[1]),right[2]);
  Theorem rearrange = topology_exact_under(g,integer_additive_equation(s,split,term(add,side0,side1)));
  Theorem expansion0 = topology_exact_under(g,topology_opened(rel,a,a)), expansion1 = topology_exact_under(g,topology_opened(rel,b,b));
  Theorem child = fol_object_congruence(logic_eq_congruence(boolean.Pair,expansion0,expansion1),term(add,fst(x),snd(x)));
  return topology_equal_chain(existing,topology_equal_chain(actual,topology_equal_chain(rearrange,logic_eq_symmetry(child))));
}

static Theorem dart_union_left(const DartMapUnion *u, Theorem normal[3][4], Theorem typed) {
  DefinitionState *s = topology_state;
  const EarMap *a = &u->maps[0], *b = &u->maps[1], *ab = &u->joined;
  Symbol g = get_thm(ab->valid)->x, left = require_map_euler_left(s), comp = require_map_components(s);
  Symbol nc = require_nat_cardinality(s), add = require_integer_add(s), x = context.Bvar0;
  Theorem expanded = topology_exact_under(g,topology_opened(left,ab->map,ab->map));
  Symbol familyA = unary(comp,a->map), familyB = unary(comp,b->map);
  Theorem finiteA = logic_from_truth(g,four_color_finitary_fact(s,"component-family-finite",a->map,a->map));
  Theorem finiteB = logic_from_truth(g,four_color_finitary_fact(s,"component-family-finite",b->map,b->map));
  Theorem split = topology_implication("disjoint-finite-map-union-components",a->map,b->map,typed);
  Theorem compEq = fol_object_congruence(logic_and_left(split),unary(nc,x));
  Theorem compSize = dart_disjoint_size(familyA,familyB,finiteA,finiteB,logic_and_right(split));
  compSize = topology_equal_chain(compEq,compSize);
  Theorem size = dart_disjoint_size(a->d,b->d,a->finite,b->finite,u->disjoint);
  Theorem rawD = fol_object_congruence(normal[2][0],unary(nc,x));
  Theorem oldD[2] = {fol_object_congruence(normal[0][0],unary(nc,x)),fol_object_congruence(normal[1][0],unary(nc,x))};
  Theorem asNamed = fol_object_congruence(logic_eq_congruence(boolean.Pair,logic_eq_symmetry(oldD[0]),logic_eq_symmetry(oldD[1])),
      term(add,fst(x),snd(x)));
  Theorem dartSize = topology_equal_chain(rawD,topology_equal_chain(size,asNamed));
  Theorem moved = logic_eq_congruence(boolean.Pair,dartSize,compSize);
  Theorem equals = fol_object_congruence(moved,term(add,fst(x),term(add,snd(x),snd(x))));
  Symbol d0 = unary(nc,unary(require_map_darts(s),a->map)), d1 = unary(nc,unary(require_map_darts(s),b->map));
  Symbol c0 = unary(nc,familyA), c1 = unary(nc,familyB), sum = term(add,c0,c1);
  Symbol source = term(add,term(add,d0,d1),term(add,sum,sum));
  Symbol one = term(add,d0,term(add,c0,c0)), two = term(add,d1,term(add,c1,c1));
  Theorem regroup = topology_exact_under(g,integer_additive_equation(s,source,term(add,one,two)));
  Theorem oldA = topology_exact_under(g,topology_opened(left,a->map,a->map));
  Theorem oldB = topology_exact_under(g,topology_opened(left,b->map,b->map));
  Theorem sides = fol_object_congruence(logic_eq_congruence(boolean.Pair,oldA,oldB),term(add,fst(x),snd(x)));
  return topology_equal_chain(expanded,topology_equal_chain(equals,topology_equal_chain(regroup,logic_eq_symmetry(sides))));
}

static Theorem disjoint_finite_map_union_planar(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"disjoint-finite-map-union","disjoint-finite-map-union-components","disjoint-permutation-union-orbits"};
  const char *cards[] = {"finite-disjoint-union","finite-cardinality"};
  const char *mapLaws[] = {"component-family-finite","map-planarity-euler","to-finite-map-identity"};
  for (unsigned j = 0; j < sizeof names / sizeof *names; ++j)
    require_topology_theorem(s,jordan_challenge(names[j]));
  for (unsigned j = 0; j < sizeof cards / sizeof *cards; ++j)
    require_cardinal_theorem(s,cardinal_challenge(cards[j]));
  for (unsigned j = 0; j < sizeof mapLaws / sizeof *mapLaws; ++j)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(mapLaws[j]));
  FolOperator operators[] = {{require_graph_apply(s),0,2},{require_is_finite_map(s),0,1},{require_finite(s),0,1},
    {require_permutation_on(s),0,2},{require_to_finite_map(s),0,1},{require_map_darts(s),0,1},
    {require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_map_components(s),0,1},
    {require_orbit_family(s),0,2},{require_map_planar(s),0,1},{require_map_euler_left(s),0,1},
    {require_map_euler_right(s),0,1},{require_nat_cardinality(s),0,1},{require_cardinality(s),0,1},
    {require_integer_add(s),0,2},{sets.Union2,0,2},{sets.Disjoint,0,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("disjoint-finite-map-union-planar");
  Symbol g = statement.x, x = context.Bvar0;
  Theorem input = logic_assume(g), typed = logic_and_left(input), plans = logic_and_right(input);
  Theorem record = logic_and_right(typed);
  EarMap a = ear_map_view(X,logic_and_left(typed)), b = ear_map_view(Y,logic_and_left(record));
  DartMapUnion u = dart_map_union(&a,&b,logic_and_right(record));
  Theorem normal[3][4];
  dart_normal_fields(&a,normal[0]);
  dart_normal_fields(&b,normal[1]);
  dart_normal_fields(&u.joined,normal[2]);
  Theorem right = dart_union_right(&u,normal), left = dart_union_left(&u,normal,typed);
  Theorem ruleA = logic_from_truth(g,four_color_finitary_fact(s,"map-planarity-euler",X,X));
  Theorem ruleB = logic_from_truth(g,four_color_finitary_fact(s,"map-planarity-euler",Y,Y));
  Theorem rule = logic_from_truth(g,four_color_finitary_fact(s,"map-planarity-euler",u.joined.map,u.joined.map));
  Theorem calA = rewrite(logic_and_left(plans),ruleA), calB = rewrite(logic_and_right(plans),ruleB);
  Theorem totals = fol_object_congruence(logic_eq_congruence(boolean.Pair,calA,calB),term(require_integer_add(s),fst(x),snd(x)));
  Theorem exact = topology_equal_chain(right,topology_equal_chain(totals,logic_eq_symmetry(left)));
  Theorem result = topology_matched(rewrite(exact,logic_eq_symmetry(rule)),statement.y);
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  return result;
}
