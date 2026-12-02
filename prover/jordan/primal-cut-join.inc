typedef struct {
  PrimalJoin base;
  Symbol vertex, port[2];
  Theorem marks[2], portIn[2], portTail[2], head[2], faceMove, nodeMove;
} PrimalCutJoin;

static void primal_cut_corner(PrimalCutJoin *c, unsigned j) {
  DefinitionState *s = topology_state;
  DrawnSplice *sp = &c->base.splice;
  const EarMap *m = j ? &sp->ear : &sp->old;
  Theorem originalRows = j ? sp->earRows : sp->face.rows;
  Theorem representative = guarded_all_at(c->base.reps[j],c->vertex,c->marks[j]);
  Symbol start = fol_witness(get_thm(representative)->y,true), arrival = at(m->e,start);
  Theorem data = fol_exists_eliminate(representative), live = logic_and_left(data);
  Theorem edgeClosed = node_named_law("permutation-closed-carrier",m->d,m->e,m->fields[0]);
  Theorem edges = fol_rewrite(edgeClosed,topology_opened(require_closed_under(s),m->d,m->e));
  Theorem arrivalIn = guarded_all_at(edges,start,live);
  sp->corner[j] = arrival;
  sp->inBlock[j] = arrivalIn;
  sp->members[j] = ear_block_member(sp,j,arrival,arrivalIn);
  Theorem row = guarded_all_at(originalRows,start,live), applied = logic_and_left(row);
  Theorem head = fol_object_congruence(applied,snd(context.Bvar0));
  c->head[j] = topology_equal_chain(head,logic_and_right(data));
  c->port[j] = at(sp->before.f,arrival);
  Theorem former = ear_face_values(sp,j,arrival,arrivalIn);
  Theorem faceClosed = node_named_law("permutation-closed-carrier",m->d,m->f,m->fields[2]);
  Theorem faces = fol_rewrite(faceClosed,topology_opened(require_closed_under(s),m->d,m->f));
  Theorem portIn = guarded_all_at(faces,arrival,arrivalIn);
  c->portIn[j] = rewrite(portIn,topology_guarded_argument(sets.In,logic_eq_symmetry(former),m->d,false));
  Theorem faceHead = ear_joined_face_head(sp,arrival,sp->members[j]);
  c->portTail[j] = topology_equal_chain(faceHead,c->head[j]);
}

static void primal_cut_exchange(PrimalCutJoin *c) {
  DrawnSplice *sp = &c->base.splice;
  primal_cut_corner(c,0);
  primal_cut_corner(c,1);
  sp->distinct[0][1] = ear_cross_distinct(sp,0,1);
  Symbol a = sp->corner[0], b = sp->corner[1];
  Theorem given = conjoin(sp->before.valid,conjoin(sp->members[0],conjoin(sp->members[1],sp->distinct[0][1])));
  Theorem swap = topology_implication("face-corner-exchange",sp->before.map,pair(a,b),given);
  Symbol steps = fol_witness(get_thm(swap)->y,true);
  Symbol map = pair(sp->before.d,pair(sp->before.e,pair(fst(steps),snd(steps))));
  Theorem facts = fol_exists_eliminate(swap), moves = logic_and_right(facts);
  sp->mid = ear_map_view(map,logic_and_left(facts));
  c->faceMove = logic_and_left(moves);
  c->nodeMove = logic_and_right(moves);
}

static Theorem primal_cut_cross_tail(const PrimalCutJoin *c) {
  const PrimalJoin *p = &c->base;
  const DrawnSplice *sp = &p->splice;
  Symbol g = get_thm(p->input)->x, x = context.Bvar0, a = fst(x), b = snd(x);
  Symbol dom = both(set_in(a,ctx_lift(sp->old.d)),set_in(b,ctx_lift(sp->ear.d)));
  Symbol all = quant_all_implies(dom,term(boolean.Impl,eq_value(fst(a),fst(b)),eq_value(fst(a),ctx_lift(fst(c->port[0])))));
  Symbol point = fol_witness(all,false), u = fst(point), v = snd(point);
  ThmBody shape = topology_application(get_thm(fol_evaluate(point,fol_body(all,false)))->f,boolean.Impl);
  ThmBody eq = topology_application(shape.y,boolean.Impl);
  Symbol h = both(both(g,shape.x),eq.x), tail = fst(u);
  Theorem members = logic_extract(h,shape.x), same = logic_and_right(logic_assume(h));
  Theorem first = primal_join_dart_tail(p,0,u,logic_and_left(members));
  Theorem second = primal_join_dart_tail(p,1,v,logic_and_right(members));
  Theorem inRight = rewrite(second,topology_guarded_argument(sets.In,logic_eq_symmetry(same),p->support[1],false));
  Theorem intersection = fol_rewrite_reverse(conjoin(first,inRight),set_intersection_membership(tail,p->support[0],p->support[1]));
  Theorem cut = replace_set(tail,intersection,logic_weaken(h,p->supported));
  Theorem atCut = fol_rewrite(cut,set_singleton_membership(tail,c->vertex));
  Theorem actual = topology_equal_chain(atCut,logic_eq_symmetry(logic_weaken(h,c->portTail[0])));
  return fol_all_intro(all,logic_curry(logic_curry(topology_matched(actual,eq.y))));
}

static Theorem primal_cut_node_fibers(const PrimalCutJoin *c) {
  const DrawnSplice *sp = &c->base.splice;
  Symbol blocks = pair(sp->old.d,sp->ear.d);
  Symbol graphs = pair(sp->before.n,sp->mid.n), ports = pair(c->port[0],c->port[1]);
  Theorem types = conjoin(sp->before.finite,conjoin(sp->before.fields[1],sp->mid.fields[1]));
  Theorem membership = conjoin(sp->disjoint,conjoin(c->portIn[0],c->portIn[1]));
  Theorem same = topology_equal_chain(c->portTail[0],logic_eq_symmetry(c->portTail[1]));
  Theorem cross = primal_cut_cross_tail(c), rows = conjoin(c->base.fullNodes[0],c->base.fullNodes[1]);
  Theorem data = conjoin(membership,conjoin(same,conjoin(cross,rows)));
  return topology_implication("single-tail-fiber-swap",pair(blocks,graphs),ports,conjoin(types,conjoin(c->nodeMove,data)));
}

static Theorem primal_cut_count_drop(const DartMapUnion *u, const EarMap *m, unsigned field, const Symbol points[2],
                                    const Theorem members[2], Theorem move) {
  DefinitionState *s = topology_state;
  const EarMap *old = &u->joined;
  Symbol g = get_thm(move)->x, d = old->d, op = dart_raw_field(old,field), next = dart_raw_field(m,field);
  Theorem subtype = logic_and_left(dart_union_orbits(u,field));
  Theorem right = logic_and_right(logic_and_right(subtype));
  Theorem measured = guarded_all_at(right,points[1],members[1]);
  Theorem inD[2];
  for (unsigned j = 0; j < 2; ++j) {
    Symbol d0 = u->maps[0].d, d1 = u->maps[1].d, smaller = u->maps[j].d;
    Theorem included = logic_from_truth(g,proof_equation(set_union_inclusion(d0,d1,j != 0)));
    inD[j] = sub_at(points[j],smaller,d,included,members[j]);
  }
  Symbol a = points[0], b = points[1], e0 = u->maps[0].d, e1 = u->maps[1].d;
  Symbol oldOrbit = map_orbit(d,op,a), otherOrbit = map_orbit(d,op,b);
  Symbol same = eq_value(oldOrbit,otherOrbit), h = both(g,same);
  Theorem root = node_named_law("orbit-self",pair(d,op),a,logic_weaken(h,inD[0]));
  Theorem crossed = replace_set(a,root,logic_and_right(logic_assume(h)));
  crossed = replace_set(a,crossed,logic_weaken(h,measured));
  Symbol child = dart_raw_field(&u->maps[1],field), orbit = map_orbit(e1,child,b);
  Theorem subset = logic_from_truth(h,four_color_finitary_fact(s,"orbit-subset",pair(e1,child),b));
  Theorem otherBlock = sub_at(a,orbit,e1,subset,crossed);
  Theorem absent = dir_no_point(e0,e1,a,logic_weaken(h,u->disjoint),logic_weaken(h,members[0]));
  Theorem apart = topology_negate_after_contradiction(refute(otherBlock,absent));
  Symbol sameDart = eq_value(a,b), k = both(g,sameDart);
  Theorem onBoth = rewrite(logic_weaken(k,members[1]),
      topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(logic_assume(k))),e1,false));
  Theorem off = dir_no_point(e0,e1,a,logic_weaken(k,u->disjoint),logic_weaken(k,members[0]));
  Theorem different = topology_negate_after_contradiction(refute(onBoth,off));
  Theorem can = conjoin(old->finite,conjoin(old->fields[field],m->fields[field]));
  Theorem atCuts = conjoin(inD[0],conjoin(inD[1],different));
  Theorem packed = conjoin(can,conjoin(atCuts,move));
  Theorem cases = node_named_law("permutation-swap-count",pair(d,pair(op,next)),pair(a,b),packed);
  Theorem close = logic_and_right(cases);
  return logic_apply(close,topology_matched(apart,topology_application(get_thm(close)->y,boolean.Impl).x));
}

static Theorem primal_cut_components(const PrimalCutJoin *c, Theorem connected, Theorem typed) {
  DefinitionState *s = topology_state;
  const PrimalJoin *p = &c->base;
  const DrawnSplice *sp = &p->splice;
  Symbol g = get_thm(typed)->x, comp = require_map_components(s), nc = require_nat_cardinality(s), x = context.Bvar0;
  const EarMap *blocks[] = {&sp->old,&sp->ear};
  Symbol family[2];
  Theorem numbers[2], finite[2];
  Symbol edges = snd(p->graph);
  for (unsigned j = 0; j < 2; ++j) {
    const EarMap *m = blocks[j];
    Symbol graph = pair(p->vertexSet,p->edges[j]);
    Theorem incl = logic_from_truth(g,proof_equation(set_union_inclusion(p->edges[0],p->edges[1],j != 0)));
    incl = topology_matched(incl,set_subset(p->edges[j],edges));
    Theorem simple = primal_restricted_simple(p->graph,p->edges[j],p->simple,incl);
    Theorem nonempty = set_member_nonempty(m->d,sp->corner[j],sp->inBlock[j]);
    Theorem child = j ? logic_and_left(logic_and_right(connected)) : logic_and_left(connected);
    Theorem equality = topology_implication("drawn-primal-map-connected",graph,m->map,
        conjoin(simple,conjoin(p->primal[j],conjoin(child,nonempty))));
    Theorem count = fol_object_congruence(equality,unary(nc,x));
    numbers[j] = topology_equal_chain(count,cycle_singleton_count(m->d,g));
    family[j] = unary(comp,m->map);
    finite[j] = logic_from_truth(g,four_color_finitary_fact(s,"component-family-finite",m->map,m->map));
  }
  Theorem unioned = topology_implication("disjoint-finite-map-union-components",sp->old.map,sp->ear.map,typed);
  Theorem first = fol_object_congruence(logic_and_left(unioned),unary(nc,x));
  Theorem sum = dart_disjoint_size(family[0],family[1],finite[0],finite[1],logic_and_right(unioned));
  Theorem packed = logic_eq_congruence(boolean.Pair,numbers[0],numbers[1]);
  return topology_equal_chain(first,topology_equal_chain(sum,fol_object_congruence(packed,term(require_integer_add(s),fst(x),snd(x)))));
}

static Theorem primal_cut_before_right(const DartMapUnion *u, const EarMap *m, Theorem before[4], Theorem after[4],
                                        const Theorem drops[2]) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(m->valid)->x, op = require_map_euler_right(s), add = require_integer_add(s);
  const EarMap *old = &u->joined;
  Symbol x = context.Bvar0, one = boolean.True, offset = term(add,one,one);
  Theorem edges = topology_equal_chain(primal_normal_count(before[0],before[1]),
      logic_eq_symmetry(primal_normal_count(after[0],after[1])));
  Theorem counts[] = {edges,0,0};
  Symbol normalized[3];
  for (unsigned j = 0; j < 3; ++j)
    normalized[j] = dart_euler_count(m->map,j);
  for (unsigned j = 1; j < 3; ++j) {
    Symbol f = dart_raw_field(m,j), family = term(require_orbit_family(s),m->d,f);
    Theorem natural = logic_from_truth(g,topology_cardinal_truth("nat-cardinality-natural",family,family));
    Theorem successor = arithmetic_natural_successor_add(s,natural);
    Theorem prior = primal_normal_count(before[0],before[j+1]);
    Theorem exact = topology_equal_chain(prior,topology_equal_chain(logic_eq_symmetry(drops[j-1]),successor));
    Theorem next = primal_normal_count(after[0],after[j+1]);
    Symbol more = term(add,x,ctx_lift(one));
    counts[j] = topology_equal_chain(exact,fol_object_congruence(logic_eq_symmetry(next),more));
  }
  Theorem coordinates = logic_eq_congruence(boolean.Pair,logic_eq_congruence(boolean.Pair,counts[0],counts[1]),counts[2]);
  Symbol sum = term(add,term(add,fst(fst(x)),snd(fst(x))),snd(x));
  Theorem changed = fol_object_congruence(coordinates,sum);
  Symbol source = term(add,term(add,normalized[0],term(add,normalized[1],one)),term(add,normalized[2],one));
  Symbol post = term(add,term(add,normalized[0],normalized[1]),normalized[2]);
  Theorem ids = topology_exact_under(g,integer_additive_equation(s,source,term(add,offset,post)));
  Theorem previous = topology_exact_under(g,topology_opened(op,old->map,old->map));
  Theorem now = topology_exact_under(g,topology_opened(op,m->map,m->map));
  Theorem final = topology_guarded_argument(add,logic_eq_symmetry(now),offset,true);
  return topology_equal_chain(previous,topology_equal_chain(changed,topology_equal_chain(ids,final)));
}

static Theorem primal_cut_before_left(const EarMap *old, const EarMap *next, Theorem before[4], Theorem after[4],
                                       Theorem countBefore, Theorem countAfter) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(countBefore)->x, op = require_map_euler_left(s), add = require_integer_add(s), nc = require_nat_cardinality(s);
  Symbol x = context.Bvar0, one = boolean.True, offset = term(add,one,one), d = unary(nc,unary(require_map_darts(s),next->map));
  Theorem oldD = fol_object_congruence(before[0],unary(nc,x)), newD = fol_object_congruence(after[0],unary(nc,x));
  Theorem same = topology_equal_chain(oldD,logic_eq_symmetry(newD));
  Theorem names = logic_eq_congruence(boolean.Pair,same,countBefore);
  Symbol body = term(add,fst(x),term(add,snd(x),snd(x)));
  Theorem equal = fol_object_congruence(names,body);
  Theorem first = topology_exact_under(g,topology_opened(op,old->map,old->map));
  Theorem reorganize = topology_exact_under(g,integer_additive_equation(s,term(add,d,term(add,offset,offset)),
      term(add,offset,term(add,d,offset))));
  Theorem afterDef = topology_exact_under(g,topology_opened(op,next->map,next->map));
  Theorem post = fol_object_congruence(countAfter,term(add,ctx_lift(d),term(add,x,x)));
  Theorem afterLeft = topology_equal_chain(afterDef,post);
  Theorem derived = topology_guarded_argument(add,logic_eq_symmetry(afterLeft),offset,true);
  return topology_equal_chain(first,topology_equal_chain(equal,topology_equal_chain(reorganize,derived)));
}

static Theorem primal_euler_cancel(Symbol map, Theorem shifted) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(shifted)->x, toInt = require_to_int(s), x = context.Bvar0;
  Symbol op[] = {require_map_euler_right(s),require_map_euler_left(s)}, rhs[] = {unary(op[0],map),unary(op[1],map)};
  Symbol prefix = term(require_integer_add(s),boolean.True,boolean.True);
  const DefinitionChallenge *law = arithmetic_challenge("int-add-cancel-left");
  Symbol function = definition_require(s,&law->recipe);
  Theorem expression = topology_chain(proof_equation(require_arithmetic_theorem(s,law)),topology_opened(function,X,Y));
  Theorem normalized = apply(shifted,proof_template_instantiate(expression,pair(rhs[0],rhs[1]),prefix));
  Theorem become[2];
  for (unsigned j = 0; j < 2; ++j) {
    Theorem def = topology_opened(op[j],map,map);
    Symbol value = get_thm(def)->f;
    Theorem exact = topology_exact_under(g,def);
    Theorem unpack = fol_object_congruence(exact,unary(toInt,x));
    Theorem normal = topology_exact_under(g,integer_normalized(s,value));
    become[j] = topology_equal_chain(unpack,topology_equal_chain(normal,logic_eq_symmetry(exact)));
  }
  Theorem equality = topology_equal_chain(logic_eq_symmetry(become[0]),topology_equal_chain(normalized,become[1]));
  Theorem form = logic_from_truth(g,four_color_finitary_fact(s,"map-planarity-euler",map,map));
  return rewrite(equality,logic_eq_symmetry(form));
}

static Theorem primal_cut_euler(const PrimalCutJoin *c, Theorem primal, Theorem connected) {
  DefinitionState *s = topology_state;
  const PrimalJoin *p = &c->base;
  const DrawnSplice *sp = &p->splice;
  const EarMap *m = &sp->mid, *old = &sp->before;
  Symbol g = get_thm(primal)->x;
  DartMapUnion u = {.maps={sp->old,sp->ear},.joined=*old,.disjoint=sp->disjoint};
  Theorem drops[] = {primal_cut_count_drop(&u,m,1,c->port,c->portIn,c->nodeMove),
      primal_cut_count_drop(&u,m,2,sp->corner,sp->inBlock,c->faceMove)};
  Theorem typed = conjoin(sp->old.valid,conjoin(sp->ear.valid,sp->disjoint));
  Theorem beforePlanar = topology_implication("disjoint-finite-map-union-planar",sp->old.map,sp->ear.map,
      conjoin(typed,conjoin(p->planar[0],p->planar[1])));
  Theorem form = logic_from_truth(g,four_color_finitary_fact(s,"map-planarity-euler",old->map,old->map));
  Theorem equality = rewrite(beforePlanar,form);
  Theorem before[4], after[4];
  dart_normal_fields(old,before);
  dart_normal_fields(m,after);
  Theorem countBefore = primal_cut_components(c,connected,typed);
  Theorem nonempty = set_member_nonempty(m->d,sp->corner[0],sp->members[0]);
  Theorem activeConnected = logic_and_right(logic_and_right(connected));
  Theorem singleton = topology_implication("drawn-primal-map-connected",p->graph,m->map,
      conjoin(p->simple,conjoin(primal,conjoin(activeConnected,nonempty))));
  Theorem number = fol_object_congruence(singleton,unary(require_nat_cardinality(s),context.Bvar0));
  Theorem countAfter = topology_equal_chain(number,cycle_singleton_count(m->d,g));
  Theorem right = primal_cut_before_right(&u,m,before,after,drops);
  Theorem left = primal_cut_before_left(old,m,before,after,countBefore,countAfter);
  Theorem changed = topology_equal_chain(logic_eq_symmetry(right),topology_equal_chain(equality,left));
  return primal_euler_cancel(m->map,changed);
}

static Theorem drawn_primal_map_cut_join(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"drawn-darts-edge-partition","disjoint-finite-map-union","disjoint-permutation-union-orbits",
    "disjoint-finite-map-union-planar","disjoint-finite-map-union-components","drawn-primal-map-from-incidence",
    "drawn-primal-map-connected","face-corner-exchange","single-tail-fiber-swap","successor-swap-values"};
  const char *mapLaws[] = {"to-finite-map-identity","component-family-finite","map-planarity-euler","orbit-self","orbit-subset",
    "permutation-closed-carrier","permutation-swap-count"};
  const char *cards[] = {"finite-disjoint-union","finite-cardinality","finite-singleton","cardinality-singleton","nat-cardinality-natural"};
  for (unsigned j = 0; j < sizeof names / sizeof *names; ++j)
    require_topology_theorem(s,jordan_challenge(names[j]));
  for (unsigned j = 0; j < sizeof mapLaws / sizeof *mapLaws; ++j)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(mapLaws[j]));
  for (unsigned j = 0; j < sizeof cards / sizeof *cards; ++j)
    require_cardinal_theorem(s,cardinal_challenge(cards[j]));
  require_arithmetic_theorem(s,arithmetic_challenge("int-add-cancel-left"));
  FolOperator operators[] = {{require_simple_graph(s),0,1},{require_graph_edge_on(s),0,2},{require_graph_connected(s),0,1},
    {require_graph_apply(s),0,2},{require_is_finite_map(s),0,1},{require_finite(s),0,1},{require_drawn_darts(s),0,2},
    {require_finite_orbit(s),0,2},{require_orbit_family(s),0,2},{require_drawn_primal_map(s),0,2},{require_permutation_on(s),0,2},
    {require_closed_under(s),0,2},{require_permutation_successor_swap(s),0,2},{require_to_finite_map(s),0,1},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_map_components(s),0,1},{require_map_planar(s),0,1},{require_map_euler_left(s),0,1},{require_map_euler_right(s),0,1},
    {require_nat_cardinality(s),0,1},{require_cardinality(s),0,1},{require_integer_add(s),0,2},{require_to_int(s),0,1},
    {require_natural(s),0,1},{require_successor(s),0,1},{require_select(s),2,2},{require_intersection(s),0,2},
    {sets.Union2,0,2},{sets.Disjoint,0,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-primal-map-cut-join");
  Symbol g = statement.x, data = fst(X), vertex = snd(X), vertices = fst(data), edges[] = {fst(snd(data)),snd(snd(data))};
  Symbol maps[] = {fst(Y),snd(Y)};
  Theorem input = logic_assume(g), details = logic_and_right(input), split = logic_and_right(details);
  Theorem overlap = logic_and_left(split), more = logic_and_right(split), connected = logic_and_left(more);
  Theorem blocks = logic_and_right(more), left = logic_and_left(blocks), right = logic_and_right(blocks);
  Theorem primal[] = {logic_and_left(left),logic_and_left(right)}, plans[] = {logic_and_right(left),logic_and_right(right)};
  Theorem points = logic_and_right(overlap);
  PrimalCutJoin joined = {.base={.supported=logic_and_left(overlap)},.vertex=vertex,
    .marks={logic_and_left(points),logic_and_right(points)}};
  primal_join_blocks(&joined.base,vertices,edges,maps,logic_and_left(input),logic_and_left(details),primal,plans);
  primal_cut_exchange(&joined);
  Theorem nodes = primal_cut_node_fibers(&joined);
  DrawnSplice *sp = &joined.base.splice;
  Theorem moves[] = {ear_incidence_swap(sp,0,joined.faceMove),0};
  Theorem heads[] = {topology_equal_chain(joined.head[0],logic_eq_symmetry(joined.head[1])),0};
  Theorem formed = primal_join_incidence(&joined.base,&sp->mid,true,moves,heads,nodes);
  Theorem planarity = primal_cut_euler(&joined,formed,connected);
  Theorem result = fol_exists_intro(statement.y,sp->mid.map,conjoin(formed,planarity));
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  return result;
}
