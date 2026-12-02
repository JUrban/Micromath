typedef struct {
  PathCarrier ear;
  Symbol d, old, cut, ports[2], dirs[2];
  Theorem oldCover, dirsCover, apartDirs, domainOther[2], portInDirections[2], indexEnds[2],
          turns, steps, cutValues, unchanged, cutCover;
} PathDirectionCut;

static Theorem dir_at_index(const PathDirectionCut *c, Symbol i, bool rev, Theorem bound) {
  Symbol dart = directed_path_dart(c->ear.path.seq,i,rev);
  return path_direction_member(&c->ear.path,dart,i,rev,bound,eq_under(get_thm(bound)->x,dart));
}

static Theorem dir_no_point(Symbol a, Symbol b, Symbol point, Theorem disjoint, Theorem member) {
  Symbol g = get_thm(member)->x;
  Theorem def = set_disjoint_definition(a,b);
  Theorem all = fol_rewrite(topology_matched(logic_weaken(g,disjoint),set_disjoint(a,b)),def);
  Theorem step = fol_all_eliminate(all,point);
  return topology_matched(logic_apply(step,topology_matched(member,topology_application(get_thm(step)->y,boolean.Impl).x)),neg(set_in(point,b)));
}

static Theorem direction_index_equality(const PathDirectionCut *c, Symbol i, Symbol j, bool reverse,
                                        Theorem a, Theorem b, Theorem same) {
  Symbol g = get_thm(a)->x;
  Theorem edges = fol_object_congruence(same,dart_edge(context.Bvar0));
  if (reverse) {
    Symbol w = c->ear.path.seq;
    Theorem left = topology_exact_under(g,set_upair_commutative(at(w,i),at(w,step_index(i))));
    Theorem right = topology_exact_under(g,set_upair_commutative(at(w,step_index(j)),at(w,j)));
    edges = topology_equal_chain(left,topology_equal_chain(edges,right));
  }
  return topology_implication("drawn-path-edge-index",c->ear.input,pair(i,j),
      conjoin(logic_weaken(g,c->ear.pathProof),conjoin(conjoin(a,b),edges)));
}

static Theorem direction_previous(const DrawnPath *p, Symbol i, Theorem bound, Theorem nonzero, Theorem *value) {
  Symbol g = get_thm(bound)->x, n = p->n, k = set_bigunion(i), d = p->indices;
  Theorem iNat = topology_walk_set_apply("nat-member",d,i,conjoin(logic_weaken(g,p->indexNatural),bound));
  Theorem pred = topology_walk_set_apply("nat-predecessor",i,i,conjoin(iNat,nonzero));
  Theorem equation = logic_and_right(pred), next = topology_walk_next_as_successor(k,logic_and_left(pred));
  *value = topology_equal_chain(next,equation);
  Theorem inI = replace_set(k,topology_ordinal_self_successor_member(k,g),equation);
  Theorem cases = fol_rewrite(bound,topology_exact_truth(topology_walk_set_truth("successor-membership",n,i)));
  Symbol less = both(g,set_in(i,n)), eq = both(g,eq_value(i,n));
  Theorem transitive = fol_rewrite(ordinal_transitive(n,logic_weaken(less,p->natural)),set_definition(sets.IsTransitiveSet,n,n));
  Theorem fromLess = set_theory_transitive_member(n,i,k,transitive,logic_and_right(logic_assume(less)),logic_weaken(less,inI));
  Theorem fromEq = replace_set(k,logic_weaken(eq,inI),logic_and_right(logic_assume(eq)));
  return logic_or_cases(cases,fromLess,fromEq);
}

static Theorem direction_next(const DrawnPath *p, Symbol i, Theorem bound, Theorem notLast) {
  Symbol g = get_thm(bound)->x, n = p->n, appears = set_in(i,n), last = eq_value(i,n);
  Theorem cases = fol_rewrite(bound,topology_exact_truth(topology_walk_set_truth("successor-membership",n,i)));
  Symbol a = both(g,appears), b = both(g,last);
  Theorem first = logic_and_right(logic_assume(a));
  Theorem second = logic_contradiction(logic_and_right(logic_assume(b)),logic_weaken(b,notLast),appears);
  return logic_or_cases(cases,first,second);
}

static Theorem path_direction_into_carrier(const PathDirectionCut *c, Symbol dart, unsigned k, Theorem member) {
  Symbol g = get_thm(member)->x, dir = c->dirs[k], a = c->dirs[0], b = c->dirs[1];
  Symbol joined = set_union2(a,b);
  Theorem inUnion = sub_at(dart,dir,joined,logic_from_truth(g,proof_equation(set_union_inclusion(a,b,k != 0))),member);
  Theorem inPath = replace_set(dart,inUnion,logic_weaken(g,c->dirsCover));
  Theorem inOrbit = replace_set(dart,inPath,logic_eq_symmetry(logic_weaken(g,c->oldCover)));
  Symbol data = pair(c->d,c->old), orbit = term(require_finite_orbit(topology_state),data,c->ports[1]);
  Theorem subset = logic_from_truth(g,four_color_finitary_fact(topology_state,"orbit-subset",data,c->ports[1]));
  return sub_at(dart,orbit,c->d,subset,inOrbit);
}

static Theorem cut_direction_step(const PathDirectionCut *c, unsigned k, Symbol dart, Symbol i,
                                  Theorem inIndex, Theorem oriented, Theorem inDir, Theorem inD, Theorem notEnd) {
  const DrawnPath *p = &c->ear.path;
  Symbol g = get_thm(inIndex)->x, seq = p->seq, n = p->n, endIndex = k ? boolean.False : n;
  Symbol own = c->ports[k], other = c->ports[1-k], dir = c->dirs[k], remote = c->dirs[1-k];
  Symbol yes = both(g,eq_value(dart,own));
  Theorem equal = topology_equal_chain(logic_eq_symmetry(logic_weaken(yes,oriented)),logic_and_right(logic_assume(yes)));
  Theorem idx = direction_index_equality(c,i,endIndex,k != 0,logic_weaken(yes,inIndex),logic_weaken(yes,c->indexEnds[k]),equal);
  Theorem denyOwn = topology_negate_after_contradiction(refute(idx,logic_weaken(yes,notEnd)));
  Theorem apart = logic_weaken(g,c->apartDirs);
  if (k)
    apart = fol_rewrite(apart,set_disjoint_symmetric(remote,dir));
  Theorem denyOther = dir_no_point(dir,remote,dart,apart,inDir);
  Symbol opposite = both(g,eq_value(dart,other));
  Theorem conflict = rewrite(logic_weaken(opposite,c->portInDirections[1-k]),
      topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(logic_assume(opposite))),remote,false));
  Theorem away = topology_negate_after_contradiction(refute(conflict,logic_weaken(opposite,denyOther)));
  Theorem noCuts = k ? conjoin(denyOwn,away) : conjoin(away,denyOwn);
  Theorem criterion = guarded_all_at(c->unchanged,dart,inD);
  Theorem read = logic_apply(criterion,topology_matched(noCuts,topology_application(get_thm(criterion)->y,boolean.Impl).x));
  Theorem start = topology_guarded_argument(require_graph_apply(topology_state),oriented,c->old,true);
  Symbol goalIndex;
  Theorem advance, bound, oldStep;
  if (k) {
    goalIndex = set_bigunion(i);
    Theorem pred = direction_previous(p,i,inIndex,notEnd,&advance);
    Theorem reached;
    topology_finite_index_bounds(n,goalIndex,logic_weaken(g,p->natural),pred,&bound,&reached);
    Theorem arg = fol_object_congruence(logic_eq_symmetry(advance),path_direction_body(seq,true));
    Theorem transfer = topology_guarded_argument(require_graph_apply(topology_state),arg,c->old,true);
    start = topology_equal_chain(start,transfer);
    oldStep = logic_and_right(guarded_all_at(c->steps,goalIndex,pred));
  } else {
    goalIndex = step_index(i);
    Theorem preEnd = direction_next(p,i,inIndex,notEnd), unused;
    topology_finite_index_bounds(n,i,logic_weaken(g,p->natural),preEnd,&unused,&bound);
    oldStep = logic_and_left(guarded_all_at(c->steps,i,preEnd));
  }
  Theorem result = topology_equal_chain(read,topology_equal_chain(start,oldStep));
  return path_direction_member(p,at(c->cut,dart),goalIndex,k != 0,bound,result);
}

static Theorem path_direction_closure(const PathDirectionCut *c, unsigned k, Symbol g) {
  DefinitionState *s = topology_state;
  const DrawnPath *p = &c->ear.path;
  Symbol op = require_closed_under(s), dir = c->dirs[k], q = c->cut;
  Theorem definition = topology_opened(op,dir,q);
  Symbol all = get_thm(definition)->f, dart = fol_witness(all,false);
  ThmBody step = topology_application(get_thm(fol_evaluate(dart,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,step.x), i;
  Theorem live = topology_matched(logic_and_right(logic_assume(h)),set_in(dart,dir));
  Theorem found = path_direction_index(p,dart,k != 0,live,&i);
  Theorem bound = logic_and_left(found), same = logic_and_right(found);
  Symbol endIndex = k ? boolean.False : p->n, stop = eq_value(i,endIndex), a = both(h,stop), b = both(h,neg(stop));
  Theorem end = fol_object_congruence(logic_and_right(logic_assume(a)),path_direction_body(p->seq,k != 0));
  Theorem here = topology_equal_chain(logic_weaken(a,same),end);
  Theorem transport = topology_guarded_argument(require_graph_apply(s),here,q,true);
  Theorem cuts = logic_weaken(a,c->cutValues), turns = logic_weaken(a,c->turns);
  Theorem selection = k ? logic_and_left(cuts) : logic_and_right(cuts);
  Theorem target = k ? logic_and_right(turns) : logic_and_left(turns);
  Theorem value = topology_equal_chain(transport,topology_equal_chain(selection,target));
  Symbol start = k ? p->n : boolean.False;
  Theorem closes = path_direction_member(p,at(q,dart),start,k != 0,logic_weaken(a,c->indexEnds[1-k]),value);
  Theorem onward = cut_direction_step(c,k,dart,i,logic_weaken(b,bound),logic_weaken(b,same),logic_weaken(b,live),
      path_direction_into_carrier(c,dart,k,logic_weaken(b,live)),logic_and_right(logic_assume(b)));
  Theorem cases = logic_from_truth(h,proof_symm(bool_or_complement(stop)));
  Theorem supported = logic_or_cases(cases,topology_matched(closes,step.y),topology_matched(onward,step.y));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(supported)),definition);
}

static Theorem path_direction_subset(const PathDirectionCut *c, unsigned k, Symbol g) {
  Symbol dir = c->dirs[k], dart = set_subset_witness(dir,c->d), h = both(g,set_in(dart,dir));
  Theorem member = logic_and_right(logic_assume(h));
  Theorem typed = path_direction_into_carrier(c,dart,k,member);
  return set_subset_intro(dir,c->d,logic_curry(typed));
}

static Theorem path_direction_exact(const PathDirectionCut *c, Symbol g) {
  DefinitionState *s = topology_state;
  Symbol data = pair(c->d,c->cut), orbit[2];
  Theorem inside[2], eq[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol dir = c->dirs[k], root = c->ports[k];
    orbit[k] = term(require_finite_orbit(s),data,root);
    Theorem closure = path_direction_closure(c,k,g), subset = path_direction_subset(c,k,g);
    inside[k] = node_named_law("orbit-least",data,pair(root,dir),conjoin(subset,conjoin(c->portInDirections[k],closure)));
  }
  for (unsigned k = 0; k < 2; ++k) {
    Symbol dir = c->dirs[k], other = c->dirs[1-k], dart = set_subset_witness(dir,orbit[k]);
    Symbol h = both(g,set_in(dart,dir)), joined = set_union2(c->dirs[0],c->dirs[1]);
    Theorem side = logic_and_right(logic_assume(h));
    Theorem united = sub_at(dart,dir,joined,logic_from_truth(h,proof_equation(set_union_inclusion(c->dirs[0],c->dirs[1],k != 0))),side);
    Theorem original = replace_set(dart,united,logic_weaken(h,c->dirsCover));
    Theorem parts = replace_set(dart,original,logic_eq_symmetry(logic_weaken(h,c->cutCover)));
    Theorem alternatives = fol_rewrite(parts,set_union2_membership(dart,orbit[0],orbit[1]));
    Symbol desired = set_in(dart,orbit[k]), undesirable = set_in(dart,orbit[1-k]);
    Symbol a = both(h,desired), b = both(h,undesirable);
    Theorem disjoint = k ? fol_rewrite(c->apartDirs,set_disjoint_symmetric(other,dir)) : c->apartDirs;
    Theorem never = dir_no_point(dir,other,dart,disjoint,logic_weaken(b,side));
    Theorem unexpected = sub_at(dart,orbit[1-k],other,inside[1-k],logic_and_right(logic_assume(b)));
    Theorem no = logic_contradiction(unexpected,topology_matched(never,neg(get_thm(unexpected)->y)),desired);
    Theorem yes = logic_and_right(logic_assume(a));
    Theorem decided = k ? logic_or_cases(alternatives,no,yes) : logic_or_cases(alternatives,yes,no);
    Theorem covers = set_subset_intro(dir,orbit[k],logic_curry(decided));
    eq[k] = fol_rewrite(conjoin(inside[k],covers),set_extensionality(orbit[k],dir));
  }
  return conjoin(eq[0],eq[1]);
}

static Theorem drawn_path_direction_orbits(void) {
  DefinitionState *s = topology_state;
  const char *jordan[] = {"drawn-path-direction-supports","drawn-path-darts","drawn-path-edge-index","permutation-cut-segments"};
  const char *finitary[] = {"orbit-subset","orbit-least","orbit-equal"};
  for (unsigned i = 0; i < sizeof jordan / sizeof *jordan; ++i)
    require_topology_theorem(s,jordan_challenge(jordan[i]));
  for (unsigned i = 0; i < sizeof finitary / sizeof *finitary; ++i)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(finitary[i]));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator operators[] = {{require_drawn_darts(s),0,2},{require_drawn_path_edges(s),0,1},{require_permutation_on(s),0,2},
    {require_finite(s),0,1},{require_finite_orbit(s),0,2},{require_closed_under(s),0,2},{require_permutation_successor_swap(s),0,2},
    {sets.Image,2,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-path-direction-orbits");
  Symbol g = statement.x, graph = fst(X), p = snd(X), verts = fst(graph), edges = unary(require_drawn_path_edges(s),p);
  Symbol D = fst(Y), F = fst(snd(Y)), Q = snd(snd(Y));
  Theorem given = logic_assume(g), path = logic_and_left(given), data = logic_and_right(given);
  Theorem typed = logic_and_left(data), rest = logic_and_right(data), swap = logic_and_left(rest);
  Theorem scope = logic_and_right(rest), oldCover = logic_and_left(scope), read = logic_and_right(scope);
  DrawnPath w = path_index_view(X,path);
  Symbol forward = directed_path_dart(w.seq,w.n,false), reverse = directed_path_dart(w.seq,boolean.False,true), n = w.n;
  Theorem partition = topology_implication("drawn-path-direction-supports",X,Y,path);
  Theorem pieces = logic_and_left(partition), dirsCover = logic_and_left(pieces), apart = logic_and_right(pieces);
  PathDirectionCut c = {.ear={X,drawn_dart_set(verts,edges),edges,verts,w,path},.d=D,.old=F,.cut=Q,
    .ports={forward,reverse},.dirs={path_direction_set(&w,false),path_direction_set(&w,true)},
    .oldCover=oldCover,.dirsCover=dirsCover,.apartDirs=apart,
    .indexEnds={topology_ordinal_self_successor_member(n,g),topology_natural_zero_successor(n,w.natural)},
    .steps=logic_and_left(read),.turns=logic_and_right(read)};
  for (unsigned k = 0; k < 2; ++k) {
    c.portInDirections[k] = dir_at_index(&c,k ? boolean.False : n,k != 0,c.indexEnds[k]);
    c.domainOther[k] = path_direction_into_carrier(&c,c.ports[k],k,c.portInDirections[k]);
  }
  Symbol joined = set_union2(c.dirs[0],c.dirs[1]);
  Theorem bound = logic_from_truth(g,proof_equation(set_union_inclusion(c.dirs[0],c.dirs[1],false)));
  Theorem startsIn = sub_at(forward,c.dirs[0],joined,bound,c.portInDirections[0]);
  startsIn = replace_set(forward,replace_set(forward,startsIn,dirsCover),logic_eq_symmetry(oldCover));
  Theorem original = node_named_law("orbit-equal",pair(D,F),pair(reverse,forward),
      conjoin(logic_and_left(typed),conjoin(logic_and_left(logic_and_right(typed)),startsIn)));
  Symbol h = both(g,eq_value(reverse,forward));
  Theorem reverseNot = dir_no_point(c.dirs[1],c.dirs[0],reverse,
      fol_rewrite(apart,set_disjoint_symmetric(c.dirs[0],c.dirs[1])),c.portInDirections[1]);
  Theorem collision = rewrite(logic_weaken(h,c.portInDirections[0]),topology_guarded_argument(sets.In,
      logic_eq_symmetry(logic_and_right(logic_assume(h))),c.dirs[0],false));
  Theorem separatePorts = topology_negate_after_contradiction(refute(collision,logic_weaken(h,reverseNot)));
  Theorem corners = conjoin(c.domainOther[1],conjoin(c.domainOther[0],separatePorts));
  Theorem cut = topology_implication("permutation-cut-segments",pair(D,pair(F,Q)),pair(reverse,forward),
      conjoin(conjoin(typed,conjoin(corners,swap)),original));
  Theorem after = logic_and_right(cut);
  c.cutValues = logic_and_left(after);
  c.unchanged = logic_and_left(logic_and_right(after));
  c.cutCover = topology_equal_chain(logic_and_right(logic_and_left(cut)),oldCover);
  Theorem result = topology_matched(path_direction_exact(&c,g),statement.y);
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  drawn_end(&scopes);
  return result;
}
