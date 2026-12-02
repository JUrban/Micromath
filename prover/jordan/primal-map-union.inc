typedef struct {
  EarMap maps[2], joined;
  Theorem rows[2], disjoint;
} DartMapUnion;

static DartMapUnion dart_map_union(const EarMap *a, const EarMap *b, Theorem disjoint) {
  Symbol d = set_union2(a->d,b->d), e = set_union2(a->e,b->e), n = set_union2(a->n,b->n), f = set_union2(a->f,b->f);
  Symbol map = pair(d,pair(e,pair(n,f)));
  Theorem theorem = topology_implication("disjoint-finite-map-union",a->map,b->map,
      conjoin(a->valid,conjoin(b->valid,disjoint)));
  Theorem rows = logic_and_right(theorem);
  DartMapUnion result = {.maps={*a,*b},.joined=ear_map_view(map,logic_and_left(theorem)),
    .rows={logic_and_left(rows),logic_and_right(rows)},.disjoint=disjoint};
  return result;
}

static void dart_normal_fields(const EarMap *m, Theorem result[4]) {
  DefinitionState *s = topology_state;
  Symbol x = context.Bvar0;
  Theorem norm = node_named_law("to-finite-map-identity",m->map,m->map,m->valid);
  Symbol named[] = {require_map_darts(s),require_map_edge(s),require_map_node(s),require_map_face(s)};
  Symbol raw[] = {fst(x),fst(snd(x)),fst(snd(snd(x))),snd(snd(snd(x)))};
  for (unsigned j = 0; j < 4; ++j)
    result[j] = primal_field(named[j],raw[j],m->map,norm);
}

typedef struct {
  DartMapUnion map;
  Theorem normalized[3][4];
} ComponentUnion;

static Theorem union_component_rows(const ComponentUnion *c, unsigned j, Symbol set, Theorem bound, Theorem source,
                                    bool fromUnion) {
  DefinitionState *s = topology_state;
  const EarMap *old = &c->map.maps[j], *all = &c->map.joined;
  const EarMap *a = fromUnion ? all : old, *b = fromUnion ? old : all;
  Symbol keys[] = {require_map_edge(s),require_map_node(s),require_map_face(s)}, close = require_closed_under(s);
  Symbol g = get_thm(source)->x, d = old->d, apply = require_graph_apply(s);
  Theorem record = fol_rewrite(source,topology_opened(require_map_closed(s),a->map,set));
  Theorem fields[] = {logic_and_left(record),logic_and_left(logic_and_right(record)),logic_and_right(logic_and_right(record))};
  Theorem proved[3];
  for (unsigned i = 0; i < 3; ++i) {
    Symbol own = unary(keys[i],old->map), together = unary(keys[i],all->map);
    Symbol oldStep = fromUnion ? together : own, nextStep = fromUnion ? own : together;
    Theorem prior = fol_rewrite(fields[i],topology_opened(close,set,oldStep));
    Theorem newDef = topology_opened(close,set,nextStep);
    Symbol every = get_thm(newDef)->f, x = fol_witness(every,false), h = both(g,set_in(x,set));
    Theorem member = logic_and_right(logic_assume(h));
    Theorem before = guarded_all_at(prior,x,member);
    Theorem onBlock = sub_at(x,set,d,bound,member);
    Theorem row = guarded_all_at(c->map.rows[j],x,onBlock);
    if (i)
      row = i == 1 ? logic_and_left(logic_and_right(row)) : logic_and_right(logic_and_right(row));
    else
      row = logic_and_left(row);
    Theorem first = topology_guarded_argument(apply,logic_weaken(h,c->normalized[2][i+1]),x,false);
    Theorem second = topology_guarded_argument(apply,logic_weaken(h,c->normalized[j][i+1]),x,false);
    Theorem steps = topology_equal_chain(first,topology_equal_chain(row,logic_eq_symmetry(second)));
    if (!fromUnion)
      steps = logic_eq_symmetry(steps);
    Theorem memberAfter = rewrite(before,topology_guarded_argument(sets.In,steps,set,false));
    proved[i] = fol_rewrite_reverse(fol_all_intro(every,logic_curry(memberAfter)),newDef);
  }
  Theorem definition = topology_opened(require_map_closed(s),b->map,set);
  Theorem parts = conjoin(proved[0],conjoin(proved[1],proved[2]));
  return fol_rewrite_reverse(topology_matched(parts,get_thm(definition)->f),definition);
}

static Theorem union_component_at(const ComponentUnion *c, unsigned j, Symbol root, Theorem live) {
  DefinitionState *s = topology_state;
  const EarMap *a = &c->map.maps[j], *b = &c->map.joined;
  Symbol g = get_thm(live)->x, comp = require_map_component(s), small = term(comp,a->map,root), large = term(comp,b->map,root);
  Symbol nd = unary(require_map_darts(s),b->map);
  Theorem dst = logic_from_truth(g,four_color_finitary_fact(s,"component-subset",a->map,root));
  Theorem inside = rewrite(dst,topology_guarded_argument(sets.Subset,logic_weaken(g,c->normalized[j][0]),small,true));
  Theorem aLive = replace_set(root,live,logic_eq_symmetry(logic_weaken(g,c->normalized[j][0])));
  Theorem own = node_named_law("component-self",a->map,root,aLive);
  Theorem unionBound = logic_from_truth(g,proof_equation(set_union_inclusion(c->map.maps[0].d,c->map.maps[1].d,j != 0)));
  unionBound = topology_matched(unionBound,set_subset(a->d,b->d));
  Theorem smallBig = topology_subset_chain(small,a->d,b->d,inside,unionBound);
  Theorem eligible = rewrite(smallBig,topology_guarded_argument(sets.Subset,logic_eq_symmetry(logic_weaken(g,c->normalized[2][0])),small,true));
  Theorem oldClosed = logic_from_truth(g,four_color_finitary_fact(s,"component-closed",a->map,root));
  Theorem also = union_component_rows(c,j,small,inside,oldClosed,false);
  Theorem lower = node_named_law("component-least",b->map,pair(root,small),conjoin(eligible,conjoin(own,also)));
  Theorem inBlock = topology_subset_chain(large,small,a->d,lower,inside);
  Theorem bound = rewrite(inBlock,topology_guarded_argument(sets.Subset,logic_eq_symmetry(logic_weaken(g,c->normalized[j][0])),large,true));
  Theorem rawLive = sub_at(root,a->d,b->d,unionBound,live);
  Theorem bLive = replace_set(root,rawLive,logic_eq_symmetry(logic_weaken(g,c->normalized[2][0])));
  Theorem isRoot = node_named_law("component-self",b->map,root,topology_matched(bLive,set_in(root,nd)));
  Theorem newClosed = logic_from_truth(g,four_color_finitary_fact(s,"component-closed",b->map,root));
  Theorem source = union_component_rows(c,j,large,inBlock,newClosed,true);
  Theorem upper = node_named_law("component-least",a->map,pair(root,large),conjoin(bound,conjoin(isRoot,source)));
  return fol_rewrite(conjoin(lower,upper),set_extensionality(large,small));
}

static Theorem union_component_entry(Symbol map, Symbol value, Symbol root, Theorem member, Theorem reading) {
  DefinitionState *s = topology_state;
  Symbol comp = require_map_components(s), carrier = unary(require_map_darts(s),map);
  Theorem definition = topology_opened(comp,map,map);
  Symbol body = topology_application(get_thm(definition)->f,sets.Image).y;
  Theorem child = set_image_membership(value,carrier,body);
  Theorem proof = fol_exists_intro(get_thm(child)->f,root,conjoin(member,reading));
  proof = fol_rewrite_reverse(proof,child);
  return fol_rewrite_reverse(proof,proof_congruence(sets.In,proof_refl(value),definition));
}

static Theorem union_component_origin(Symbol map, Symbol value, Theorem member, Symbol *root, Theorem *point) {
  DefinitionState *s = topology_state;
  Symbol carrier = unary(require_map_darts(s),map);
  Theorem def = topology_opened(require_map_components(s),map,map);
  Symbol body = topology_application(get_thm(def)->f,sets.Image).y;
  Theorem image = fol_rewrite(member,proof_congruence(sets.In,proof_refl(value),def));
  Theorem exists = fol_rewrite(image,set_image_membership(value,carrier,body));
  *root = fol_witness(get_thm(exists)->y,true);
  Theorem parts = fol_exists_eliminate(exists);
  *point = logic_and_left(parts);
  return logic_and_right(parts);
}

static Theorem union_component_family(const ComponentUnion *c, Symbol family[3]) {
  const EarMap *m = &c->map.joined;
  Symbol g = get_thm(m->valid)->x, a = family[0], b = family[1], joined = set_union2(a,b), all = family[2];
  Symbol x = set_subset_witness(all,joined), h = both(g,set_in(x,all)), root;
  Theorem rootLive, value = union_component_origin(m->map,x,logic_and_right(logic_assume(h)),&root,&rootLive);
  Theorem rawLive = replace_set(root,rootLive,logic_weaken(h,c->normalized[2][0]));
  Symbol d0 = c->map.maps[0].d, d1 = c->map.maps[1].d, d[] = {d0,d1};
  Theorem options = fol_rewrite(rawLive,set_union2_membership(root,d0,d1)), proofs[2];
  for (unsigned j = 0; j < 2; ++j) {
    const EarMap *k = &c->map.maps[j];
    Symbol guard = both(h,set_in(root,d[j]));
    Theorem live = logic_and_right(logic_assume(guard));
    Theorem typed = replace_set(root,live,logic_eq_symmetry(logic_weaken(guard,c->normalized[j][0])));
    Theorem own = topology_equal_chain(logic_weaken(guard,value),union_component_at(c,j,root,live));
    proofs[j] = logic_or_intro(union_component_entry(k->map,x,root,typed,own),set_in(x,family[1-j]),j != 0);
  }
  Theorem inUnion = fol_rewrite_reverse(logic_or_cases(options,proofs[0],proofs[1]),set_union2_membership(x,a,b));
  Theorem forward = set_subset_intro(all,joined,logic_curry(inUnion));
  x = set_subset_witness(joined,all);
  h = both(g,set_in(x,joined));
  options = fol_rewrite(logic_and_right(logic_assume(h)),set_union2_membership(x,a,b));
  for (unsigned j = 0; j < 2; ++j) {
    Symbol guard = both(h,set_in(x,family[j]));
    value = union_component_origin(c->map.maps[j].map,x,logic_and_right(logic_assume(guard)),&root,&rootLive);
    Theorem live = replace_set(root,rootLive,logic_weaken(guard,c->normalized[j][0]));
    Theorem sub = logic_from_truth(guard,proof_equation(set_union_inclusion(d0,d1,j != 0)));
    Theorem inAll = sub_at(root,d[j],m->d,sub,live);
    Theorem typed = replace_set(root,inAll,logic_eq_symmetry(logic_weaken(guard,c->normalized[2][0])));
    Theorem above = topology_equal_chain(value,logic_eq_symmetry(union_component_at(c,j,root,live)));
    proofs[j] = union_component_entry(m->map,x,root,typed,above);
  }
  Theorem back = set_subset_intro(joined,all,logic_curry(logic_or_cases(options,proofs[0],proofs[1])));
  return fol_rewrite(conjoin(forward,back),set_extensionality(all,joined));
}

static Theorem union_component_disjoint(const ComponentUnion *c, Symbol family[3]) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(c->map.joined.valid)->x;
  Theorem def = set_disjoint_definition(family[0],family[1]);
  Symbol all = get_thm(def)->f, x = fol_witness(all,false), on0 = set_in(x,family[0]), on1 = set_in(x,family[1]);
  Symbol h = both(g,on0), k = both(h,on1);
  Theorem member[] = {logic_extract(k,on0),logic_and_right(logic_assume(k))}, witness[2];
  Symbol z = set_nonempty_witness(x), d[] = {c->map.maps[0].d,c->map.maps[1].d};
  for (unsigned j = 0; j < 2; ++j) {
    Symbol map = c->map.maps[j].map;
    Theorem typed = node_named_law("component-family-members",map,x,member[j]);
    Symbol normal = unary(require_map_darts(s),map);
    Theorem start = apply(logic_and_right(typed),set_nonempty_member(x));
    Theorem known = sub_at(z,x,normal,logic_and_left(typed),start);
    witness[j] = replace_set(z,known,logic_weaken(k,c->normalized[j][0]));
  }
  Theorem apart = dir_no_point(d[0],d[1],z,logic_weaken(k,c->map.disjoint),witness[0]);
  Theorem off = topology_negate_after_contradiction(refute(witness[1],apart));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(off)),def);
}

static Theorem disjoint_finite_map_union_components(void) {
  DefinitionState *s = topology_state;
  require_topology_theorem(s,jordan_challenge("disjoint-finite-map-union"));
  const char *names[] = {"to-finite-map-identity","component-subset","component-self","component-least","component-closed","component-family-members"};
  for (unsigned j = 0; j < sizeof names / sizeof *names; ++j)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(names[j]));
  FolOperator operators[] = {{require_graph_apply(s),0,2},{require_is_finite_map(s),0,1},{require_finite(s),0,1},
    {require_permutation_on(s),0,2},{require_to_finite_map(s),0,1},{require_map_darts(s),0,1},
    {require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_map_components(s),0,1},
    {require_map_component(s),0,2},{require_map_closed(s),0,2},{require_closed_under(s),0,2},{sets.Image,2,2},
    {sets.Union2,0,2},{sets.Disjoint,0,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("disjoint-finite-map-union-components");
  Theorem known = logic_assume(statement.x), more = logic_and_right(known);
  EarMap a = ear_map_view(X,logic_and_left(known)), b = ear_map_view(Y,logic_and_left(more));
  ComponentUnion c = {.map=dart_map_union(&a,&b,logic_and_right(more))};
  const EarMap *maps[] = {&a,&b,&c.map.joined};
  Symbol operator = require_map_components(s), family[3];
  for (unsigned j = 0; j < 3; ++j) {
    dart_normal_fields(maps[j],c.normalized[j]);
    family[j] = unary(operator,maps[j]->map);
  }
  Theorem exact = union_component_family(&c,family);
  Theorem disjoint = union_component_disjoint(&c,family);
  Theorem result = topology_matched(conjoin(exact,disjoint),statement.y);
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  return result;
}
