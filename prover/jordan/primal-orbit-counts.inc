typedef struct {
  PrimalIncidence incidence;
  Symbol step, labels, labelBody, fiberBody, family, image;
  Theorem representatives, originalEdges, closed;
  bool edges;
} PrimalOrbitCount;

static Symbol primal_label(bool edges, Symbol dart) {
  return edges ? dart_edge(dart) : fst(dart);
}

static Symbol primal_label_fiber(const PrimalOrbitCount *c, Symbol label) {
  Symbol z = context.Bvar0;
  return set_select(c->incidence.map.d,eq_value(primal_label(c->edges,z),ctx_lift(label)));
}

static Theorem primal_label_member(const PrimalOrbitCount *c, Symbol dart, Theorem live) {
  const PrimalIncidence *p = &c->incidence;
  PrimalComponent view = {.graph=p->graph,.carrier=p->carrier};
  Theorem edge;
  Theorem tail = primal_active_tail(&view,dart,live,&edge);
  return c->edges ? edge : tail;
}

/* Find a dart carrying a supplied original edge or active vertex label. */
static Theorem primal_label_representative(const PrimalOrbitCount *c, Symbol label, Theorem member,
                                           Symbol *dart, Theorem *value) {
  const PrimalIncidence *p = &c->incidence;
  if (!c->edges) {
    Theorem exists = guarded_all_at(c->representatives,label,member);
    *dart = fol_witness(get_thm(exists)->y,true);
    Theorem result = fol_exists_eliminate(exists);
    *value = topology_matched(logic_and_right(result),eq_value(primal_label(false,*dart),label));
    return topology_matched(logic_and_left(result),set_in(*dart,p->map.d));
  }
  Theorem exists = primal_edge_endpoints(p->graph,label,member,p->simple);
  Symbol endpoints = fol_witness(get_thm(exists)->y,true), a = fst(endpoints), b = snd(endpoints);
  *dart = pair(a,b);
  Theorem facts = fol_exists_eliminate(exists);
  Theorem alias = logic_and_right(logic_and_right(facts));
  Theorem original = rewrite(member,topology_guarded_argument(sets.In,alias,snd(p->graph),false));
  Theorem oriented = guarded_all_at(c->originalEdges,*dart,original);
  *value = topology_matched(logic_eq_symmetry(alias),eq_value(dart_edge(*dart),label));
  return topology_matched(logic_and_left(oriented),set_in(*dart,p->map.d));
}

static Theorem primal_edge_fiber_forward(const PrimalOrbitCount *c, Symbol dart, Theorem live,
                                        Symbol fiber) {
  const PrimalIncidence *p = &c->incidence;
  const EarMap *m = &p->map;
  Symbol closed = require_closed_under(topology_state), g = get_thm(live)->x;
  Symbol label = dart_edge(dart), k = context.Bvar0, body = eq_value(dart_edge(k),ctx_lift(label));
  Theorem bounded = logic_from_truth(g,proof_equation(set_select_subset(m->d,body)));
  Theorem self = fol_rewrite_reverse(conjoin(live,eq_under(g,label)),evaluated_selection(m->d,body,dart));
  Theorem def = topology_opened(closed,fiber,m->e);
  Symbol all = get_thm(def)->f, point = fol_witness(all,false), h = both(g,set_in(point,fiber)), flip = at(m->e,point);
  Theorem fields = fol_rewrite(logic_and_right(logic_assume(h)),evaluated_selection(m->d,body,point));
  Theorem liveHere = logic_and_left(fields);
  Theorem step = guarded_all_at(c->closed,point,liveHere);
  Theorem reversal = logic_and_left(guarded_all_at(p->rows,point,liveHere));
  Theorem reversedEdge = fol_object_congruence(reversal,dart_edge(k));
  Theorem order = topology_exact_under(h,set_upair_commutative(snd(point),fst(point)));
  Theorem sameEdge = topology_equal_chain(reversedEdge,topology_equal_chain(order,logic_and_right(fields)));
  Theorem member = fol_rewrite_reverse(conjoin(step,sameEdge),evaluated_selection(m->d,body,flip));
  Theorem stable = fol_rewrite_reverse(fol_all_intro(all,logic_curry(member)),def);
  return node_named_law("orbit-least",pair(m->d,m->e),pair(dart,fiber),conjoin(bounded,conjoin(self,stable)));
}

static Theorem primal_edge_fiber_backward(const PrimalOrbitCount *c, Symbol dart, Theorem live,
                                         Symbol fiber) {
  const PrimalIncidence *p = &c->incidence;
  const EarMap *m = &p->map;
  Symbol g = get_thm(live)->x, carrier = m->d, op = m->e, space = pair(carrier,op);
  Symbol orbit = map_orbit(carrier,op,dart), a = fst(dart), b = snd(dart), edge = dart_edge(dart);
  Symbol y = set_subset_witness(fiber,orbit), h = both(g,set_in(y,fiber)), k = context.Bvar0;
  Symbol body = eq_value(dart_edge(k),ctx_lift(edge)), vertices = fst(p->graph), edges = snd(p->graph);
  Theorem fields = fol_rewrite(logic_and_right(logic_assume(h)),evaluated_selection(carrier,body,y));
  Theorem base = replace_set(y,logic_and_left(fields),logic_weaken(h,p->carrier));
  Theorem cart = logic_and_left(fol_rewrite(base,drawn_dart_member(y,vertices,edges)));
  Theorem shape = logic_and_left(fol_rewrite(cart,set_product_membership(y,vertices,vertices)));
  Theorem different = primal_dart_distinct(p,dart,logic_weaken(h,live));
  Theorem cases = path_dart_order(y,a,b,shape,logic_and_right(fields),different);
  Theorem inD = replace_set(dart,logic_weaken(h,live),logic_weaken(h,p->carrier));
  Theorem type = logic_and_left(fol_rewrite(inD,drawn_dart_member(dart,vertices,edges)));
  Theorem forward = logic_and_left(fol_rewrite(type,set_product_membership(dart,vertices,vertices)));
  Theorem backward = logic_and_left(guarded_all_at(p->rows,dart,logic_weaken(h,live)));
  Theorem self = node_named_law("orbit-self",space,dart,logic_weaken(h,live));
  Symbol closed = require_closed_under(topology_state);
  Theorem closedCarrier = fol_rewrite_reverse(logic_weaken(h,c->closed),topology_opened(closed,carrier,op));
  Theorem closedOrbit = node_named_law("orbit-closed",space,dart,closedCarrier);
  Theorem inside = fol_rewrite(closedOrbit,topology_opened(closed,orbit,op));
  Theorem mate = guarded_all_at(inside,dart,self);
  Symbol orientation[] = {pair(a,b),pair(b,a)};
  Theorem readings[] = {forward,backward}, members[] = {self,mate}, results[2];
  for (unsigned j = 0; j < 2; ++j) {
    Symbol q = both(h,eq_value(y,orientation[j]));
    Theorem equal = topology_equal_chain(logic_weaken(q,readings[j]),logic_eq_symmetry(logic_and_right(logic_assume(q))));
    results[j] = rewrite(logic_weaken(q,members[j]),topology_guarded_argument(sets.In,equal,orbit,false));
  }
  return set_subset_intro(fiber,orbit,logic_curry(logic_or_cases(cases,results[0],results[1])));
}

static Theorem primal_orbit_is_fiber(const PrimalOrbitCount *c, Symbol dart, Theorem live) {
  const PrimalIncidence *p = &c->incidence;
  if (!c->edges) {
    Theorem row = guarded_all_at(p->rows,dart,live);
    return logic_and_left(logic_and_right(logic_and_right(row)));
  }
  Symbol set = primal_label_fiber(c,dart_edge(dart)), orbit = map_orbit(p->map.d,c->step,dart);
  Theorem into = primal_edge_fiber_forward(c,dart,live,set);
  Theorem back = primal_edge_fiber_backward(c,dart,live,set);
  return fol_rewrite(conjoin(into,back),set_extensionality(orbit,set));
}

static Theorem primal_fiber_congruence(const PrimalOrbitCount *c, Theorem equality) {
  Symbol k = context.Bvar0, d = c->incidence.map.d;
  Symbol nested = eq_value(primal_label(c->edges,k),ctx_lift(k));
  return fol_object_congruence(equality,set_select(ctx_lift(d),nested));
}

static Theorem primal_fiber_image(const PrimalOrbitCount *c) {
  EarMap space = c->incidence.map;
  space.f = c->step;
  Symbol g = get_thm(space.valid)->x, a = c->family, b = c->image, parts[2] = {a,b};
  Theorem directions[2];
  for (unsigned j = 0; j < 2; ++j) {
    Symbol from = parts[j], to = parts[1-j], value = set_subset_witness(from,to);
    Symbol h = both(g,set_in(value,from));
    Theorem member = logic_and_right(logic_assume(h));
    Symbol dart, label;
    Theorem live, base, shape;
    if (j == 0) {
      Theorem eq = ear_family_dart(&space,value,member,&dart,&live);
      label = primal_label(c->edges,dart);
      base = primal_label_member(c,dart,live);
      shape = topology_equal_chain(eq,primal_orbit_is_fiber(c,dart,live));
      Theorem goal = set_image_membership(value,c->labels,c->fiberBody);
      Theorem found = fol_exists_intro(get_thm(goal)->f,label,conjoin(base,shape));
      directions[j] = fol_rewrite_reverse(found,goal);
    } else {
      Theorem definition = set_image_membership(value,c->labels,c->fiberBody);
      Theorem fromLabel = fol_rewrite(member,definition);
      label = fol_witness(get_thm(fromLabel)->y,true);
      Theorem witnesses = fol_exists_eliminate(fromLabel), read;
      live = primal_label_representative(c,label,logic_and_left(witnesses),&dart,&read);
      Theorem exact = primal_orbit_is_fiber(c,dart,live);
      Theorem alias = primal_fiber_congruence(c,read);
      shape = topology_equal_chain(logic_and_right(witnesses),logic_eq_symmetry(topology_equal_chain(exact,alias)));
      directions[j] = ear_face_family_entry(&space,dart,value,live,shape);
    }
    directions[j] = set_subset_intro(from,to,logic_curry(topology_matched(directions[j],set_in(value,to))));
  }
  return fol_rewrite(conjoin(directions[1],directions[0]),set_extensionality(b,a));
}

static Theorem primal_fibers_injective(const PrimalOrbitCount *c, Symbol graph) {
  DefinitionState *s = topology_state;
  const EarMap *m = &c->incidence.map;
  Symbol g = get_thm(m->valid)->x, all = fun_graph_injectivity_predicate(c->labels,c->fiberBody);
  Symbol w = fol_witness(all,false), a = fst(w), b = snd(w);
  ThmBody detail = topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  ThmBody eq = topology_application(detail.y,boolean.Impl);
  Symbol h = both(both(g,detail.x),eq.x), dart;
  Theorem local = logic_extract(h,detail.x), read;
  Theorem live = primal_label_representative(c,a,logic_and_left(local),&dart,&read);
  Symbol k = context.Bvar0, atA = eq_value(primal_label(c->edges,k),ctx_lift(a));
  Symbol atB = eq_value(primal_label(c->edges,k),ctx_lift(b));
  Theorem left = fol_rewrite_reverse(conjoin(live,read),evaluated_selection(m->d,atA,dart));
  Theorem right = replace_set(dart,left,topology_matched(logic_and_right(logic_assume(h)),
      eq_value(primal_label_fiber(c,a),primal_label_fiber(c,b))));
  Theorem value = logic_and_right(fol_rewrite(right,evaluated_selection(m->d,atB,dart)));
  Theorem same = topology_equal_chain(logic_eq_symmetry(read),value);
  Theorem universal = fol_all_intro(all,logic_curry(logic_curry(topology_matched(same,eq.y))));
  FolFold extra[2];
  fol_unfold_begin(extra,require_function(s));
  fol_unfold_begin(extra+1,require_injective_function(s));
  Theorem result = bool_implication_transitive(universal,fun_graph_injective(s,c->labels,c->fiberBody));
  result = topology_matched(result,unary(require_injective_function(s),graph));
  fol_fold_end(extra+1);
  fol_fold_end(extra);
  return result;
}

static Theorem primal_relative_count(PrimalOrbitCount *c) {
  DefinitionState *s = topology_state;
  const EarMap *m = &c->incidence.map;
  Symbol g = get_thm(m->valid)->x, x = context.Bvar0;
  c->labelBody = primal_label(c->edges,x);
  c->labels = c->edges ? snd(c->incidence.graph) : set_bigunion(snd(c->incidence.graph));
  c->fiberBody = set_select(ctx_lift(m->d),eq_value(c->labelBody,ctx_lift(x)));
  c->family = term(require_orbit_family(s),m->d,c->step);
  c->image = set_image(c->labels,c->fiberBody);
  Theorem image = primal_fiber_image(c);
  Symbol graph = fun_graph(s,c->labels,c->fiberBody);
  Theorem inj = primal_fibers_injective(c,graph);
  Theorem dom = logic_from_truth(g,proof_equation(fun_graph_domain(s,c->labels,c->fiberBody)));
  Theorem range = logic_from_truth(g,proof_equation(fun_graph_range(s,c->labels,c->fiberBody)));
  range = topology_equal_chain(range,image);
  Theorem law = cardinal_bijection_cardinality(s,c->labels,c->family,graph);
  FolFold scopes[2];
  fol_unfold_begin(scopes,require_function(s));
  fol_unfold_begin(scopes+1,require_injective_function(s));
  Theorem count = apply(conjoin(inj,conjoin(dom,range)),law);
  fol_fold_end(scopes+1);
  fol_fold_end(scopes);
  Symbol labels = c->labels, family = c->family, nc = require_nat_cardinality(s);
  Theorem exact = fol_object_congruence(logic_eq_symmetry(count),unary(require_to_nat(s),x));
  Theorem source = topology_exact_under(g,topology_opened(nc,family,family));
  Theorem target = topology_exact_under(g,topology_opened(nc,labels,labels));
  return topology_equal_chain(source,topology_equal_chain(exact,logic_eq_symmetry(target)));
}

static Theorem drawn_primal_map_orbit_counts(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"orbit-self","orbit-least","orbit-closed","permutation-closed-carrier"};
  for (unsigned j = 0; j < sizeof names / sizeof *names; ++j)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(names[j]));
  (void)cardinal_bijection_cardinality(s,X,Y,boolean.False);
  FolOperator operators[] = {{require_simple_graph(s),0,1},{require_graph_edge_on(s),0,2},{require_graph_apply(s),0,2},
    {require_finite(s),0,1},{require_is_finite_map(s),0,1},{require_drawn_darts(s),0,2},{require_finite_orbit(s),0,2},
    {require_drawn_primal_map(s),0,2},{require_permutation_on(s),0,2},{require_closed_under(s),0,2},{require_map_plain(s),0,1},
    {require_select(s),2,2},{sets.Image,2,2},{require_orbit_family(s),0,2},{require_cardinality(s),0,1},
    {require_nat_cardinality(s),0,1},{require_to_nat(s),0,1},{require_function_graph(s),2,2},
    {require_function_domain(s),0,1},{require_function_image(s),0,1},{require_injective_function(s),0,1}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-primal-map-orbit-counts");
  Theorem input = logic_assume(statement.x);
  Theorem opened = fol_rewrite(logic_and_right(input),topology_opened(require_drawn_primal_map(s),X,Y));
  Theorem raw = logic_and_right(logic_and_right(opened)), local = logic_and_right(raw);
  Theorem ports = logic_and_right(local), valid = logic_and_left(opened);
  PrimalOrbitCount c = {.incidence={.map=ear_map_view(Y,valid),.graph=X,.simple=logic_and_left(input),
      .carrier=logic_and_left(raw),.rows=logic_and_left(local)},
    .representatives=logic_and_left(ports),.originalEdges=logic_and_right(ports)};
  const EarMap *m = &c.incidence.map;
  Theorem closed = node_named_law("permutation-closed-carrier",m->d,m->e,m->fields[0]);
  c.closed = fol_rewrite(closed,topology_opened(require_closed_under(s),m->d,m->e));
  c.edges = true;
  c.step = m->e;
  Theorem edge = primal_relative_count(&c);
  c.edges = false;
  c.step = m->n;
  Theorem node = primal_relative_count(&c);
  Theorem result = topology_matched(conjoin(edge,node),statement.y);
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  return result;
}
