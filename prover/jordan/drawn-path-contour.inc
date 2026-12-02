typedef struct {
  PathCarrier path;
  Symbol face, node, edge, data, root, orbit;
  Theorem rows, finite, permutation, closed, points;
} PathContour;

static Theorem contour_dart(const PathContour *c, Symbol i, bool reverse, Theorem bound) {
  Symbol dart = directed_path_dart(c->path.path.seq,i,reverse);
  return path_dart_extend_index(&c->path,dart,i,reverse,bound,eq_under(get_thm(bound)->x,dart));
}

static Theorem contour_map_rows(const PathContour *c, Symbol all, Symbol g) {
  Symbol x = fol_witness(all,false);
  ThmBody claim = topology_application(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Theorem member = logic_and_right(logic_assume(both(g,claim.x)));
  Theorem material = guarded_all_at(c->rows,x,member), tail = logic_and_right(logic_and_right(material));
  Theorem result = conjoin(logic_and_left(material),conjoin(logic_and_left(tail),logic_and_left(logic_and_right(tail))));
  return fol_all_intro(all,logic_curry(topology_matched(result,claim.y)));
}

static Theorem contour_transition(const PathContour *c, Symbol starts, Symbol reversal, Symbol target,
                                   Theorem inStart, Theorem inReversal, Theorem inTarget, Theorem different) {
  Theorem row = guarded_all_at(c->rows,starts,inStart), node = guarded_all_at(c->rows,reversal,inReversal);
  Theorem readF = logic_and_left(logic_and_right(row)), edge = logic_and_left(row);
  Theorem nodeRows = logic_and_right(logic_and_right(logic_and_right(logic_and_right(node))));
  Theorem successors = guarded_all_at(nodeRows,target,inTarget);
  Symbol g = get_thm(inStart)->x, claim = eq_value(fst(target),fst(reversal));
  Theorem sameTail = topology_matched(eq_under(g,fst(reversal)),claim);
  Theorem nodeStep = logic_apply(successors,topology_matched(conjoin(sameTail,different),
      topology_application(get_thm(successors)->y,boolean.Impl).x));
  Theorem revChoice = topology_matched(edge,eq_value(at(c->edge,starts),reversal));
  Theorem redirect = topology_guarded_argument(require_graph_apply(topology_state),revChoice,c->node,true);
  return topology_equal_chain(topology_equal_chain(readF,redirect),nodeStep);
}

static Theorem contour_next_rows(const PathContour *c, Symbol i, Theorem beforeEnd) {
  const DrawnPath *p = &c->path.path;
  Symbol h = get_thm(beforeEnd)->x, j = step_index(i), k = step_index(j), w = p->seq;
  Theorem nNat = logic_weaken(h,p->natural), domainNat = logic_weaken(h,p->indexNatural);
  Theorem iIn, jIn, iv, jv, kv, extra;
  topology_finite_index_bounds(p->n,i,nNat,beforeEnd,&iIn,&jIn);
  topology_finite_index_bounds(p->indices,i,domainNat,iIn,&iv,&jv);
  topology_finite_index_bounds(p->indices,j,domainNat,jIn,&extra,&kv);
  Theorem iNat = topology_walk_set_apply("nat-member",p->indices,i,conjoin(domainNat,iIn));
  Theorem jNat = topology_walk_set_apply("nat-member",p->indices,j,conjoin(domainNat,jIn));
  Theorem kNat = logic_from_truth(h,topology_walk_natural_next(j));
  Theorem tr = fol_rewrite(ordinal_transitive(k,kNat),set_definition(sets.IsTransitiveSet,k,k));
  Theorem between = set_theory_transitive_member(k,j,i,tr,index_inside_after(j,jNat),index_inside_after(i,iNat));
  Theorem apart = different_vertices(p,i,k,iv,kv,member_not_equal(i,k,between));
  Symbol fwd = directed_path_dart(w,i,false), back = directed_path_dart(w,i,true);
  Symbol nextFwd = directed_path_dart(w,j,false), nextBack = directed_path_dart(w,j,true);
  Symbol m = both(h,eq_value(back,nextFwd));
  Theorem head = fol_object_congruence(logic_and_right(logic_assume(m)),snd(context.Bvar0));
  Theorem no = topology_negate_after_contradiction(refute(topology_matched(head,eq_value(at(w,i),at(w,k))),logic_weaken(m,apart)));
  Theorem liveFwd = contour_dart(c,i,false,iIn), liveBack = contour_dart(c,i,true,iIn);
  Theorem liveNextFwd = contour_dart(c,j,false,jIn), liveNextBack = contour_dart(c,j,true,jIn);
  Theorem forward = contour_transition(c,fwd,back,nextFwd,liveFwd,liveBack,liveNextFwd,neg_eq_flip(back,nextFwd,no));
  Theorem backward = contour_transition(c,nextBack,nextFwd,back,liveNextBack,liveNextFwd,liveBack,no);
  return conjoin(forward,backward);
}

static Theorem contour_all_steps(const PathContour *p, Symbol all, Symbol g) {
  Symbol i = fol_witness(all,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Theorem bound = topology_matched(logic_and_right(logic_assume(both(g,row.x))),set_in(i,p->path.path.n));
  Theorem bothSteps = contour_next_rows(p,i,bound);
  return fol_all_intro(all,logic_curry(topology_matched(bothSteps,row.y)));
}

static Theorem contour_turn(const PathContour *c, bool last, Theorem inIndex) {
  const DrawnPath *p = &c->path.path;
  Symbol g = get_thm(inIndex)->x, n = p->n, zero = boolean.False;
  Symbol i = last ? n : zero, j = last ? step_index(n) : zero;
  Symbol dart = directed_path_dart(p->seq,i,!last), expected = directed_path_dart(p->seq,i,last);
  Symbol actual = at(c->face,dart), requirement = eq_value(actual,expected);
  Theorem live = contour_dart(c,i,!last,inIndex);
  Theorem theMap = guarded_all_at(c->rows,dart,live);
  Theorem head = logic_and_left(logic_and_right(logic_and_right(theMap)));
  Theorem tail = topology_matched(head,eq_value(fst(actual),at(p->seq,j)));
  Theorem inD = guarded_all_at(c->closed,dart,live), vIn[2];
  topology_finite_index_bounds(p->indices,i,p->indexNatural,inIndex,&vIn[0],&vIn[1]);
  Theorem read = topology_implication("drawn-path-tail-fiber",c->path.input,pair(j,actual),
                                     conjoin(c->path.pathProof,vIn[last ? 1 : 0]));
  Theorem alternatives = rewrite(conjoin(inD,tail),read);
  ThmBody branch = topology_application(get_thm(alternatives)->y,boolean.Or);
  Symbol left = both(g,branch.x), right = both(g,branch.y);
  Theorem forward = logic_and_right(logic_assume(left)), backward = logic_and_right(logic_assume(right));
  Symbol prev = fol_witness(branch.y,true);
  Theorem pred = fol_exists_eliminate(backward), inside = topology_matched(logic_and_left(pred),set_in(prev,p->indices));
  Theorem pn = topology_walk_set_apply("nat-member",p->indices,prev,conjoin(logic_weaken(right,p->indexNatural),inside));
  Theorem byStep = topology_walk_next_as_successor(prev,pn);
  Theorem move = logic_and_left(logic_and_right(pred));
  if (last) {
    Theorem endEq = topology_walk_next_as_successor(n,logic_weaken(left,p->natural));
    Theorem has = topology_matched(logic_and_left(forward),set_in(j,p->indices));
    has = rewrite(has,topology_guarded_argument(sets.In,endEq,p->indices,false));
    Theorem out = logic_from_truth(left,topology_walk_set_truth("membership-irreflexive",p->indices,p->indices));
    forward = logic_contradiction(has,out,requirement);
    endEq = topology_walk_next_as_successor(n,logic_weaken(right,p->natural));
    Theorem eq = topology_equal_chain(logic_eq_symmetry(byStep),topology_equal_chain(move,endEq));
    Theorem previous = topology_walk_set_apply("successor-injective",prev,n,eq);
    Symbol body = pair(ctx_lift(at(p->seq,j)),at(ctx_lift(p->seq),context.Bvar0));
    backward = topology_equal_chain(logic_and_right(logic_and_right(pred)),fol_object_congruence(previous,body));
  } else {
    forward = logic_and_right(forward);
    Theorem atZero = topology_equal_chain(logic_eq_symmetry(byStep),move);
    Theorem noZero = logic_from_truth(right,topology_walk_set_truth("successor-nonzero",prev,prev));
    backward = logic_contradiction(topology_matched(atZero,eq_value(succ_index(prev),zero)),
                                  topology_matched(noZero,neg(eq_value(succ_index(prev),zero))),requirement);
  }
  return logic_or_cases(alternatives,topology_matched(forward,requirement),topology_matched(backward,requirement));
}

static Theorem contour_orbit_closed(const PathContour *c, Symbol root, Symbol g) {
  Symbol closed = require_closed_under(topology_state), d = c->path.carrier;
  Symbol result = term(require_finite_orbit(topology_state),c->data,root);
  Theorem carrier = fol_rewrite_reverse(logic_weaken(g,c->closed),topology_opened(closed,d,c->face));
  Theorem stable = node_named_law("orbit-closed",c->data,root,carrier);
  return fol_rewrite(stable,topology_opened(closed,result,c->face));
}

static Theorem contour_orbit_back(const PathContour *c, Symbol old, Symbol image, Theorem oldInD,
                                   Theorem imageInOrbit, Theorem step) {
  Symbol g = get_thm(oldInD)->x, p = c->data, root = c->root;
  Theorem start = node_named_law("orbit-self",p,old,oldInD);
  Theorem all = contour_orbit_closed(c,old,g);
  Symbol orbit = term(require_finite_orbit(topology_state),p,old);
  Theorem next = guarded_all_at(all,old,start);
  next = rewrite(next,topology_guarded_argument(sets.In,step,orbit,false));
  Theorem typed = conjoin(logic_weaken(g,c->finite),logic_weaken(g,c->permutation));
  Theorem first = node_named_law("orbit-equal",p,pair(old,image),conjoin(logic_and_left(typed),conjoin(logic_and_right(typed),next)));
  Theorem second = node_named_law("orbit-equal",p,pair(root,image),conjoin(logic_and_left(typed),conjoin(logic_and_right(typed),imageInOrbit)));
  Theorem equal = topology_equal_chain(first,logic_eq_symmetry(second));
  return replace_set(old,start,equal);
}

static Symbol contour_membership(const PathContour *p, Symbol i, bool lift) {
  Symbol seq = p->path.path.seq, orbit = p->orbit;
  if (lift) {
    seq = ctx_lift(seq);
    orbit = ctx_lift(orbit);
  }
  return both(set_in(directed_path_dart(seq,i,false),orbit),set_in(directed_path_dart(seq,i,true),orbit));
}

static Theorem contour_label(Symbol d, Symbol p, Symbol body, Symbol i, Theorem member) {
  Symbol f = at(p,i), g = get_thm(member)->x;
  Theorem lookup = topology_finite_label_value(d,body,i,member);
  Symbol proposition = topology_application(get_thm(lookup)->y,equality_axioms.Eq).y;
  Theorem rounded = fol_object_congruence(lookup,ite_round(context.Bvar0));
  Theorem check = topology_exact_under(g,proof_symm(logic_proposition(proposition)));
  return topology_equal_chain(topology_exact_under(g,ite_round_definition(f)),topology_equal_chain(rounded,check));
}

static Theorem contour_reaches_index(const PathContour *c, Symbol i, Theorem bound, Theorem bothZero, Theorem zeroIn) {
  const DrawnPath *p = &c->path.path;
  Symbol g = get_thm(bound)->x, n = p->n, d = p->indices;
  Symbol body = contour_membership(c,context.Bvar0,true), test = fun_graph(topology_state,d,body);
  Theorem iNat = topology_walk_set_apply("nat-member",d,i,conjoin(logic_weaken(g,p->indexNatural),bound));
  Theorem compare = topology_walk_set_apply("ordinal-subset-order",i,n,conjoin(ordinal_fact(i,iNat),ordinal_fact(n,logic_weaken(g,p->natural))));
  Theorem smaller = fol_rewrite(bound,topology_exact_truth(topology_walk_set_truth("successor-membership",n,i)));
  Theorem subset = rewrite(smaller,logic_eq_symmetry(compare));
  Theorem start = rewrite(logic_weaken(g,bothZero),logic_eq_symmetry(contour_label(d,test,body,boolean.False,logic_weaken(g,zeroIn))));
  Theorem chain = topology_truth("finite-predicate-chain",i,test);
  ThmBody laws = topology_application(get_thm(chain)->f,boolean.Impl);
  Symbol all = topology_application(topology_application(laws.x,boolean.And).y,boolean.And).y;
  Symbol k = fol_witness(all,false), next = step_index(k), seq = p->seq;
  ThmBody step = topology_application(get_thm(fol_evaluate(k,fol_body(all,false)))->f,boolean.Impl);
  ThmBody endpoints = topology_application(step.y,boolean.Impl);
  Symbol h = both(both(g,step.x),endpoints.x);
  Theorem kIn = topology_matched(logic_extract(h,step.x),set_in(k,i));
  Theorem beforeEnd = sub_at(k,i,n,subset,kIn), here, there;
  topology_finite_index_bounds(n,k,logic_weaken(h,p->natural),beforeEnd,&here,&there);
  Theorem transition = guarded_all_at(c->points,k,beforeEnd);
  Theorem previous = fol_rewrite_reverse(logic_and_right(logic_assume(h)),ite_round_definition(at(test,k)));
  Theorem have = rewrite(previous,contour_label(d,test,body,k,here));
  Symbol from = directed_path_dart(seq,k,false), to = directed_path_dart(seq,next,true);
  Symbol back = directed_path_dart(seq,k,true), orbit = c->orbit;
  Theorem live = contour_orbit_closed(c,c->root,h), atForward = guarded_all_at(live,from,logic_and_left(have));
  Theorem forward = rewrite(atForward,topology_guarded_argument(sets.In,logic_and_left(transition),orbit,false));
  Theorem backward = contour_orbit_back(c,to,back,contour_dart(c,next,true,there),logic_and_right(have),logic_and_right(transition));
  Theorem following = rewrite(conjoin(forward,backward),logic_eq_symmetry(contour_label(d,test,body,next,there)));
  following = fol_rewrite(following,ite_round_definition(at(test,next)));
  Theorem steps = fol_all_intro(all,logic_curry(logic_curry(topology_matched(following,endpoints.y))));
  Theorem obtained = apply(conjoin(iNat,conjoin(start,steps)),chain);
  return rewrite(obtained,contour_label(d,test,body,i,bound));
}

static Theorem contour_one_face(const PathContour *c, Theorem zeroIn, Theorem turn) {
  Symbol g = get_thm(zeroIn)->x, root = c->root, seq = c->path.path.seq, rev = directed_path_dart(seq,boolean.False,true);
  Theorem forward = node_named_law("orbit-self",c->data,root,contour_dart(c,boolean.False,false,zeroIn));
  Theorem reverse = contour_orbit_back(c,rev,root,contour_dart(c,boolean.False,true,zeroIn),forward,turn);
  Symbol d = c->path.carrier, orbit = c->orbit, dart = set_subset_witness(d,orbit), h = both(g,set_in(dart,d));
  Theorem membership = logic_and_right(logic_assume(h));
  Theorem indexed = topology_implication("drawn-path-darts",c->path.input,dart,logic_weaken(h,c->path.pathProof));
  Theorem exists = rewrite(membership,indexed);
  Symbol i = fol_witness(get_thm(exists)->y,true);
  Theorem data = fol_exists_eliminate(exists), inIndex = topology_matched(logic_and_left(data),set_in(i,c->path.path.indices));
  Theorem reached = contour_reaches_index(c,i,inIndex,conjoin(forward,reverse),zeroIn);
  Symbol fwd = eq_value(dart,directed_path_dart(seq,i,false)), bwd = eq_value(dart,directed_path_dart(seq,i,true));
  Theorem alternatives = topology_matched(logic_and_right(data),term(boolean.Or,fwd,bwd));
  Symbol one = both(h,fwd), two = both(h,bwd);
  Theorem left = rewrite(logic_weaken(one,logic_and_left(reached)),topology_guarded_argument(sets.In,
      logic_eq_symmetry(logic_and_right(logic_assume(one))),orbit,false));
  Theorem right = rewrite(logic_weaken(two,logic_and_right(reached)),topology_guarded_argument(sets.In,
      logic_eq_symmetry(logic_and_right(logic_assume(two))),orbit,false));
  Theorem subset = set_subset_intro(d,orbit,logic_curry(logic_or_cases(alternatives,left,right)));
  Theorem bounded = logic_from_truth(g,four_color_finitary_fact(topology_state,"orbit-subset",c->data,root));
  return fol_rewrite(conjoin(bounded,subset),set_extensionality(orbit,d));
}

static Theorem drawn_path_contour(void) {
  DefinitionState *s = topology_state;
  const char *topo[] = {"drawn-path-map","drawn-path-tail-fiber","drawn-path-darts","finite-predicate-chain"};
  const char *finite[] = {"orbit-self","orbit-subset","orbit-closed","orbit-equal","permutation-closed-carrier"};
  for (unsigned i = 0; i < sizeof topo / sizeof *topo; ++i)
    require_topology_theorem(s,jordan_challenge(topo[i]));
  for (unsigned i = 0; i < sizeof finite / sizeof *finite; ++i)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(finite[i]));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator operators[] = {{require_drawn_darts(s),0,2},{require_drawn_path_edges(s),0,1},{require_permutation_on(s),0,2},
    {require_finite(s),0,1},{require_finite_graph(s),0,1},{require_is_finite_map(s),0,1},{require_closed_under(s),0,2},
    {require_finite_orbit(s),0,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-path-contour");
  Symbol g = statement.x;
  Theorem input = logic_assume(g), ex = topology_implication("drawn-path-map",X,Y,input);
  Symbol all = fol_witness(get_thm(ex)->y,true), edge = fst(all), node = fst(snd(all)), face = snd(snd(all));
  Symbol data = pair(X,Y), v = fst(X), edges = unary(require_drawn_path_edges(s),Y), d = drawn_dart_set(v,edges);
  Symbol map = pair(d,pair(edge,pair(node,face))), fdata = pair(d,face);
  Theorem chosen = fol_exists_eliminate(ex), valid = logic_and_left(chosen), rows = logic_and_right(chosen);
  Theorem fields = fol_rewrite(valid,topology_opened(require_is_finite_map(s),map,map));
  Theorem properties = logic_and_right(fields);
  Theorem permF = logic_and_left(logic_and_right(logic_and_right(properties)));
  Theorem closed = node_named_law("permutation-closed-carrier",d,face,permF);
  Theorem pathProof = logic_and_right(input);
  DrawnPath p = path_index_view(data,pathProof);
  Symbol root = directed_path_dart(p.seq,boolean.False,false), orbit = term(require_finite_orbit(s),fdata,root);
  PathContour c = {{data,d,edges,v,p,pathProof},face,node,edge,fdata,root,orbit,rows,logic_and_left(fields),permF,
                  fol_rewrite(closed,topology_opened(require_closed_under(s),d,face)),0};
  Symbol statementAtMap = get_thm(fol_evaluate(all,fol_body(statement.y,true)))->f;
  Symbol outcome = topology_application(statementAtMap,boolean.And).y;
  ThmBody claims = topology_application(outcome,boolean.And), tail = topology_application(claims.y,boolean.And);
  c.points = contour_all_steps(&c,tail.x,g);
  Theorem zeroIn = topology_natural_zero_successor(p.n,p.natural), end = topology_ordinal_self_successor_member(p.n,g);
  Theorem first = contour_turn(&c,false,zeroIn), last = contour_turn(&c,true,end);
  Theorem whole = contour_one_face(&c,zeroIn,first);
  Theorem incidence = contour_map_rows(&c,claims.x,g);
  Theorem answer = conjoin(valid,conjoin(incidence,conjoin(c.points,conjoin(conjoin(first,last),whole))));
  Theorem result = fol_exists_intro(statement.y,all,topology_matched(answer,statementAtMap));
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  drawn_end(&scopes);
  return result;
}
