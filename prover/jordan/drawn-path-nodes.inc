static Theorem guarded_all_at(Theorem all, Symbol point, Theorem bound) {
  all = logic_weaken(get_thm(bound)->x,all);
  return fol_apply_bounded(fol_all_eliminate(all,point),bound,NULL);
}

static Theorem node_named_law(const char *name, Symbol a, Symbol b, Theorem premise) {
  return apply(premise,four_color_finitary_fact(topology_state,name,a,b));
}

static Symbol involution_rows(Symbol d, Symbol p) {
  Symbol x = context.Bvar0, lift = ctx_lift(p), fx = at(lift,x);
  return quant_all_implies(set_in(x,ctx_lift(d)),both(set_in(fx,ctx_lift(d)),eq_value(at(lift,fx),x)));
}

static Theorem involution_graph_injective(Symbol d, Symbol p, Symbol body, Theorem law) {
  DefinitionState *s = topology_state;
  Symbol guard = get_thm(law)->x, all = fun_graph_injectivity_predicate(d,body), w = fol_witness(all,false);
  Symbol a = fst(w), b = snd(w), applyOp = require_graph_apply(s);
  ThmBody rows = topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  ThmBody row = topology_application(rows.y,boolean.Impl);
  Symbol h = both(both(guard,rows.x),row.x);
  Theorem bounds = topology_matched(logic_extract(h,rows.x),both(set_in(a,d),set_in(b,d)));
  Theorem readA = topology_finite_label_value(d,body,a,logic_and_left(bounds));
  Theorem readB = topology_finite_label_value(d,body,b,logic_and_right(bounds));
  Theorem same = topology_equal_chain(readA,logic_and_right(logic_assume(h)));
  same = topology_equal_chain(same,logic_eq_symmetry(readB));
  Theorem nested = topology_guarded_argument(applyOp,same,p,true);
  Theorem twiceA = logic_and_right(guarded_all_at(law,a,logic_and_left(bounds)));
  Theorem twiceB = logic_and_right(guarded_all_at(law,b,logic_and_right(bounds)));
  Theorem match = topology_equal_chain(logic_eq_symmetry(twiceA),topology_equal_chain(nested,twiceB));
  Theorem checked = fol_all_intro(all,logic_curry(logic_curry(topology_matched(match,row.y))));
  FolFold unroll[2];
  fol_unfold_begin(unroll,require_function(s));
  fol_unfold_begin(unroll+1,require_injective_function(s));
  Theorem result = bool_implication_transitive(checked,fun_graph_injective(s,d,body));
  result = topology_matched(result,unary(require_injective_function(s),p));
  fol_fold_end(unroll+1);
  fol_fold_end(unroll);
  return result;
}

static Theorem involutive_graph_permutation(Symbol d, Symbol p, Symbol body, Theorem law) {
  DefinitionState *s = topology_state;
  Symbol guard = get_thm(law)->x;
  Theorem injective = involution_graph_injective(d,p,body,law);
  Theorem graphDomain = logic_from_truth(guard,proof_equation(fun_graph_domain(s,d,body)));
  FolFold unroll[4];
  fol_unfold_begin(unroll,require_graph_apply(s));
  fol_unfold_begin(unroll+1,require_function(s));
  fol_unfold_begin(unroll+2,require_function_domain(s));
  fol_unfold_begin(unroll+3,require_function_image(s));
  Theorem rangeRule = proof_equation(fun_involution_range(p));
  ThmBody needed = topology_application(topology_application(get_thm(rangeRule)->f,boolean.Impl).x,boolean.And);
  Symbol w = fol_witness(needed.y,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(w,fol_body(needed.y,false)))->f,boolean.Impl);
  Symbol h = both(guard,row.x);
  Theorem asDomain = logic_and_right(logic_assume(h));
  Symbol rawDomain = fun_domain(p), app = at(p,w);
  Theorem domain = topology_matched(logic_weaken(h,graphDomain),eq_value(rawDomain,d));
  Theorem bound = replace_set(w,asDomain,domain);
  Theorem details = guarded_all_at(law,w,bound);
  Theorem output = replace_set(app,logic_and_left(details),logic_eq_symmetry(domain));
  Theorem typed = fol_all_intro(needed.y,logic_curry(topology_matched(conjoin(output,logic_and_right(details)),row.y)));
  Theorem function = logic_from_truth(guard,proof_equation(fun_graph_function(s,d,body)));
  Theorem range = apply(conjoin(function,typed),rangeRule);
  Theorem image = topology_equal_chain(range,graphDomain);
  graphDomain = topology_matched(graphDomain,eq_value(unary(require_function_domain(s),p),d));
  image = topology_matched(image,eq_value(unary(require_function_image(s),p),d));
  for (unsigned i = 4; i > 0; --i)
    fol_fold_end(unroll+i-1);
  Symbol perm = require_permutation_on(s);
  Theorem definition = topology_opened(perm,d,p);
  return fol_rewrite_reverse(topology_matched(conjoin(injective,conjoin(graphDomain,image)),get_thm(definition)->f),definition);
}

typedef struct {
  Symbol d, node, body, input;
  Theorem pathProof;
} PathNodes;

typedef struct { Symbol dart; Theorem fields, lookup; } ChosenDart;
typedef struct { Theorem closed, tail, involution; } NodeValue;

static Symbol same_tail_body(Symbol dart) {
  return eq_value(fst(context.Bvar0),ctx_lift(fst(dart)));
}

static Symbol other_dart_body(Symbol dart) {
  return both(same_tail_body(dart),neg(eq_value(context.Bvar0,ctx_lift(dart))));
}

static Symbol other_darts(Symbol carrier, Symbol dart) {
  return set_select(carrier,other_dart_body(dart));
}

static Symbol node_neighbour_value(Symbol carrier, Symbol dart) {
  Symbol other = other_darts(carrier,dart);
  return ite(eq_value(other,boolean.False),dart,set_nonempty_witness(other));
}

static Theorem evaluated_selection(Symbol a, Symbol body, Symbol point) {
  Theorem test = set_select_membership(point,a,body);
  Theorem selected = proof_congruence(boolean.And,proof_refl(set_in(point,a)),fol_evaluate(point,body));
  return topology_chain(test,selected);
}

static Theorem node_selection_at(const PathNodes *p, Symbol dart, Symbol other) {
  return evaluated_selection(p->d,other_dart_body(dart),other);
}

static Theorem node_value_selection(const PathNodes *p, Symbol dart, bool empty, Theorem inD, Theorem test) {
  Symbol d = p->d, s = other_darts(d,dart), c = eq_value(s,boolean.False), chosen = set_nonempty_witness(s);
  Theorem lookup = topology_finite_label_value(d,p->body,dart,inD);
  Theorem selection = bool_implication_transitive(test,topology_paste_selection(c,dart,chosen,empty));
  return topology_equal_chain(lookup,selection);
}

static ChosenDart chosen_other(const PathNodes *p, Symbol dart, Theorem inD, Theorem nonempty) {
  Symbol s = other_darts(p->d,dart), other = set_nonempty_witness(s);
  Theorem selected = apply(nonempty,set_nonempty_member(s));
  Theorem fields = fol_rewrite(selected,node_selection_at(p,dart,other));
  Symbol shape = both(set_in(other,p->d),both(eq_value(fst(other),fst(dart)),neg(eq_value(other,dart))));
  Theorem lookup = node_value_selection(p,dart,false,inD,nonempty);
  return (ChosenDart){other,topology_matched(fields,shape),lookup};
}

static Theorem node_hits_other(const PathNodes *p, Symbol dart, Symbol other, Theorem inD, Theorem facts) {
  Symbol h = get_thm(inD)->x, options = other_darts(p->d,dart);
  Theorem equation = node_selection_at(p,dart,other);
  Theorem member = fol_rewrite_reverse(topology_matched(facts,get_thm(equation)->f),equation);
  Theorem nonempty = set_member_nonempty(options,other,member);
  ChosenDart chosen = chosen_other(p,dart,inD,nonempty);
  Theorem proof = logic_weaken(h,p->pathProof);
  Theorem equal = topology_implication("drawn-path-tail-degree",p->input,pair(dart,pair(chosen.dart,other)),
      conjoin(proof,conjoin(inD,conjoin(chosen.fields,facts))));
  return topology_equal_chain(chosen.lookup,equal);
}

static NodeValue node_value_details(const PathNodes *p, Symbol dart, Theorem member) {
  Symbol g = get_thm(member)->x, d = p->d, value = at(p->node,dart);
  Symbol members = other_darts(d,dart), empty = eq_value(members,boolean.False);
  Symbol h = both(g,empty), k = both(g,neg(empty));
  Theorem one = logic_weaken(h,member), two = logic_weaken(k,member);
  Theorem stays = node_value_selection(p,dart,true,one,logic_and_right(logic_assume(h)));
  ChosenDart change = chosen_other(p,dart,two,logic_and_right(logic_assume(k)));
  Theorem tail = logic_and_left(logic_and_right(change.fields));
  Theorem apart = neg_eq_flip(change.dart,dart,logic_and_right(logic_and_right(change.fields)));
  Theorem reverseFacts = conjoin(two,conjoin(logic_eq_symmetry(tail),apart));
  Theorem returning = node_hits_other(p,change.dart,dart,logic_and_left(change.fields),reverseFacts);
  Theorem changed = logic_and_left(change.fields), valueEq[] = {stays,change.lookup};
  Theorem live[] = {one,changed}, tails[] = {eq_under(h,fst(dart)),tail}, again[] = {stays,returning};
  Theorem rules[2];
  for (unsigned i = 0; i < 2; ++i) {
    Theorem movedMember = rewrite(live[i],topology_guarded_argument(sets.In,logic_eq_symmetry(valueEq[i]),d,false));
    Theorem atTail = topology_equal_chain(fol_object_congruence(valueEq[i],fst(context.Bvar0)),tails[i]);
    Theorem doubled = topology_guarded_argument(require_graph_apply(topology_state),valueEq[i],p->node,true);
    Theorem undo = topology_equal_chain(doubled,again[i]);
    rules[i] = conjoin(movedMember,conjoin(atTail,undo));
  }
  Theorem cases = logic_from_truth(g,proof_symm(bool_or_complement(empty)));
  Theorem result = logic_or_cases(cases,rules[0],rules[1]);
  result = topology_matched(result,both(set_in(value,d),both(eq_value(fst(value),fst(dart)),eq_value(at(p->node,value),dart))));
  Theorem rest = logic_and_right(result);
  return (NodeValue){logic_and_left(result),logic_and_left(rest),logic_and_right(rest)};
}

static Theorem node_involution_rows(const PathNodes *p, Symbol g) {
  Symbol all = involution_rows(p->d,p->node), w = fol_witness(all,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Theorem member = logic_and_right(logic_assume(both(g,row.x)));
  NodeValue facts = node_value_details(p,w,topology_matched(member,set_in(w,p->d)));
  return fol_all_intro(all,logic_curry(topology_matched(conjoin(facts.closed,facts.involution),row.y)));
}

static Theorem node_fiber_stable(const PathNodes *p, Symbol fiber, Symbol body, Symbol g) {
  Symbol op = require_closed_under(topology_state);
  Theorem definition = topology_opened(op,fiber,p->node);
  Symbol all = get_thm(definition)->f, w = fol_witness(all,false), moved = at(p->node,w);
  ThmBody row = topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x);
  Theorem inFiber = topology_matched(logic_and_right(logic_assume(h)),set_in(w,fiber));
  Theorem fields = fol_rewrite(inFiber,evaluated_selection(p->d,body,w));
  NodeValue same = node_value_details(p,w,logic_and_left(fields));
  Theorem tail = topology_equal_chain(same.tail,logic_and_right(fields));
  Theorem test = evaluated_selection(p->d,body,moved);
  Theorem closed = fol_rewrite_reverse(topology_matched(conjoin(same.closed,tail),get_thm(test)->f),test);
  Theorem result = fol_all_intro(all,logic_curry(topology_matched(closed,row.y)));
  return fol_rewrite_reverse(result,definition);
}

static Theorem node_orbit_exact(const PathNodes *p, Symbol dart, Theorem member, Theorem perm) {
  Symbol g = get_thm(member)->x, data = pair(p->d,p->node), body = same_tail_body(dart), fiber = set_select(p->d,body);
  Symbol orbit = term(require_finite_orbit(topology_state),data,dart), w = set_subset_witness(fiber,orbit);
  Theorem atDart = evaluated_selection(p->d,body,dart);
  Theorem ownFiber = fol_rewrite_reverse(topology_matched(conjoin(member,eq_under(g,fst(dart))),get_thm(atDart)->f),atDart);
  Symbol z = set_subset_witness(fiber,p->d), j = both(g,set_in(z,fiber));
  Theorem zIn = fol_rewrite(logic_and_right(logic_assume(j)),evaluated_selection(p->d,body,z));
  Theorem contained = set_subset_intro(fiber,p->d,logic_curry(logic_and_left(zIn)));
  Theorem stable = node_fiber_stable(p,fiber,body,g);
  Theorem least = node_named_law("orbit-least",data,pair(dart,fiber),conjoin(contained,conjoin(ownFiber,stable)));
  Theorem self = node_named_law("orbit-self",data,dart,member);
  Theorem carrierClosed = node_named_law("permutation-closed-carrier",p->d,p->node,perm);
  Theorem orbitClosed = node_named_law("orbit-closed",data,dart,carrierClosed);
  orbitClosed = fol_rewrite(orbitClosed,topology_opened(require_closed_under(topology_state),orbit,p->node));
  Theorem oneStep = guarded_all_at(orbitClosed,dart,self);
  Symbol h = both(g,set_in(w,fiber)), eq = eq_value(w,dart), yes = both(h,eq), no = both(h,neg(eq));
  Theorem same = logic_eq_symmetry(logic_and_right(logic_assume(yes)));
  Theorem first = rewrite(logic_weaken(yes,self),topology_guarded_argument(sets.In,same,orbit,false));
  Theorem live = fol_rewrite(logic_extract(no,set_in(w,fiber)),evaluated_selection(p->d,body,w));
  Theorem newFact = conjoin(logic_and_left(live),conjoin(logic_and_right(live),logic_and_right(logic_assume(no))));
  Theorem chosen = node_hits_other(p,dart,w,logic_weaken(no,member),newFact);
  Theorem second = rewrite(logic_weaken(no,oneStep),topology_guarded_argument(sets.In,chosen,orbit,false));
  Theorem cases = logic_from_truth(h,proof_symm(bool_or_complement(eq)));
  Theorem covers = set_subset_intro(fiber,orbit,logic_curry(logic_or_cases(cases,first,second)));
  return fol_rewrite(conjoin(least,covers),set_extensionality(orbit,fiber));
}

static Theorem node_all_neighbours(const PathNodes *p, Symbol dart, Symbol all, Theorem member) {
  Symbol other = fol_witness(all,false), g = get_thm(member)->x;
  ThmBody row = topology_application(get_thm(fol_evaluate(other,fol_body(all,false)))->f,boolean.Impl);
  ThmBody arrow = topology_application(row.y,boolean.Impl);
  Symbol h = both(both(g,row.x),arrow.x);
  Theorem fields = conjoin(logic_extract(h,row.x),logic_and_right(logic_assume(h)));
  Theorem value = node_hits_other(p,dart,other,logic_weaken(h,member),fields);
  return fol_all_intro(all,logic_curry(logic_curry(topology_matched(value,arrow.y))));
}

static Theorem drawn_path_node_permutation(void) {
  DefinitionState *s = topology_state;
  require_topology_theorem(s,jordan_challenge("drawn-path-tail-degree"));
  const char *names[] = {"orbit-least","orbit-self","orbit-closed","permutation-closed-carrier"};
  for (unsigned i = 0; i < sizeof names / sizeof *names; ++i)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(names[i]));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator operators[] = {{require_drawn_darts(s),0,2},{require_drawn_path_edges(s),0,1},{require_permutation_on(s),0,2},
                             {require_finite_orbit(s),0,2},{require_closed_under(s),0,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-path-node-permutation");
  Symbol g = statement.x, d = drawn_dart_set(fst(X),unary(require_drawn_path_edges(s),Y));
  Symbol body = node_neighbour_value(ctx_lift(d),context.Bvar0), node = fun_graph(s,d,body);
  PathNodes p = {d,node,body,pair(X,Y),logic_assume(g)};
  Theorem allInvolution = node_involution_rows(&p,g);
  Theorem perm = involutive_graph_permutation(d,node,body,allInvolution);
  Symbol evaluated = get_thm(fol_evaluate(node,fol_body(statement.y,true)))->f;
  Symbol all = topology_application(evaluated,boolean.And).y, w = fol_witness(all,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x);
  Theorem member = topology_matched(logic_and_right(logic_assume(h)),set_in(w,d));
  NodeValue atPoint = node_value_details(&p,w,member);
  Theorem orbit = node_orbit_exact(&p,w,member,logic_weaken(h,perm));
  Symbol neighbours = row.y;
  for (unsigned i = 0; i < 3; ++i) neighbours = topology_application(neighbours,boolean.And).y;
  Theorem everyOther = node_all_neighbours(&p,w,neighbours,member);
  Theorem shape = conjoin(atPoint.tail,conjoin(atPoint.involution,conjoin(orbit,everyOther)));
  Theorem fields = fol_all_intro(all,logic_curry(topology_matched(shape,row.y)));
  Theorem result = fol_exists_intro(statement.y,node,conjoin(perm,fields));
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  drawn_end(&scopes);
  return result;
}
