typedef struct {
  DrawnPath path;
  Symbol dart, j, tail;
  Theorem pathProof, jIn;
} PathFiber;

static Symbol directed_path_dart(Symbol sequence, Symbol i, bool backward) {
  Symbol a = at(sequence,i), b = at(sequence,step_index(i));
  return backward ? pair(b,a) : pair(a,b);
}

static Theorem path_vertex_index_equal(const PathFiber *p, Symbol i, Theorem iIn, Theorem same) {
  Symbol g = get_thm(same)->x;
  Theorem injectivity = fol_all_eliminate(logic_weaken(g,p->path.injective),pair(i,p->j));
  Theorem bounds = conjoin(iIn,logic_weaken(g,p->jIn));
  Theorem atBoth = fol_apply_bounded(injectivity,bounds,NULL);
  Symbol required = topology_application(get_thm(atBoth)->y,boolean.Impl).x;
  return topology_matched(logic_apply(atBoth,topology_matched(same,required)),eq_value(i,p->j));
}

static Theorem path_fiber_classify(const PathFiber *p, Symbol claim, Theorem fields) {
  Symbol g = get_thm(fields)->x, dart = p->dart, seq = p->path.seq;
  Theorem named = topology_implication("drawn-path-darts",X,dart,logic_weaken(g,p->pathProof));
  Theorem exists = rewrite(logic_and_left(fields),named);
  Symbol i = fol_witness(get_thm(exists)->y,true), after = step_index(i), edges = p->path.indices;
  Theorem occurrence = fol_exists_eliminate(exists), inIndex = topology_matched(logic_and_left(occurrence),set_in(i,edges));
  Theorem inVertices[2];
  topology_finite_index_bounds(edges,i,logic_weaken(g,p->path.indexNatural),inIndex,&inVertices[0],&inVertices[1]);
  ThmBody options = topology_application(claim,boolean.Or);
  Symbol directions[] = {directed_path_dart(seq,i,false),directed_path_dart(seq,i,true)};
  Symbol forward = eq_value(dart,directions[0]), backward = eq_value(dart,directions[1]);
  Theorem orientation = topology_matched(logic_and_right(occurrence),term(boolean.Or,forward,backward));
  Symbol indices[] = {i,after};
  Theorem possibilities[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol h = both(g,eq_value(dart,directions[k])), index = indices[k];
    Theorem ordered = logic_and_right(logic_assume(h));
    Theorem actual = topology_matched(fol_object_congruence(ordered,fst(context.Bvar0)),
                                     eq_value(fst(dart),at(seq,index)));
    Theorem sameTail = topology_equal_chain(logic_eq_symmetry(actual),logic_weaken(h,logic_and_right(fields)));
    Theorem matchIndex = path_vertex_index_equal(p,index,logic_weaken(h,inVertices[k]),sameTail);
    Theorem edgeBound = logic_weaken(h,inIndex);
    Symbol body = k ? pair(at(ctx_lift(seq),context.Bvar0),ctx_lift(at(seq,i)))
                    : directed_path_dart(ctx_lift(seq),context.Bvar0,false);
    Theorem equivalent = topology_equal_chain(ordered,fol_object_congruence(matchIndex,body));
    Theorem result;
    if (k) {
      result = fol_exists_intro(options.y,i,conjoin(edgeBound,conjoin(matchIndex,equivalent)));
    } else {
      Theorem jInEdges = rewrite(edgeBound,topology_guarded_argument(sets.In,matchIndex,edges,false));
      result = topology_matched(conjoin(jInEdges,equivalent),options.x);
    }
    possibilities[k] = logic_or_intro(result,k ? options.x : options.y,k == 1);
  }
  return logic_or_cases(orientation,possibilities[0],possibilities[1]);
}

static Theorem path_fiber_from_side(const PathFiber *p, bool backward, Theorem fact, Symbol target) {
  Symbol g = get_thm(fact)->x, dart = p->dart, seq = p->path.seq, i = p->j;
  Theorem atIndex = fact, eq;
  if (backward) {
    i = fol_witness(get_thm(fact)->y,true);
    atIndex = fol_exists_eliminate(fact);
    Theorem parts = logic_and_right(atIndex), index = logic_eq_symmetry(logic_and_left(parts));
    Symbol body = pair(at(ctx_lift(seq),context.Bvar0),ctx_lift(at(seq,i)));
    eq = topology_equal_chain(logic_and_right(parts),fol_object_congruence(index,body));
  } else {
    eq = logic_and_right(atIndex);
  }
  Theorem inIndex = topology_matched(logic_and_left(atIndex),set_in(i,p->path.indices));
  Symbol a = eq_value(dart,directed_path_dart(seq,i,false)), b = eq_value(dart,directed_path_dart(seq,i,true));
  eq = topology_matched(eq,backward ? b : a);
  Theorem either = logic_or_intro(eq,backward ? a : b,backward);
  Theorem equivalence = topology_implication("drawn-path-darts",X,dart,logic_weaken(g,p->pathProof));
  ThmBody form = topology_application(get_thm(equivalence)->y,equality_axioms.Eq);
  Theorem exists = fol_exists_intro(form.y,i,conjoin(inIndex,either));
  Theorem member = rewrite(exists,logic_eq_symmetry(equivalence));
  Theorem tail = fol_object_congruence(backward ? logic_and_right(logic_and_right(atIndex)) : logic_and_right(atIndex),
                                        fst(context.Bvar0));
  tail = topology_matched(tail,eq_value(fst(dart),p->tail));
  return topology_matched(conjoin(member,tail),target);
}

static Theorem drawn_path_tail_fiber(void) {
  require_topology_theorem(topology_state,jordan_challenge("drawn-path-darts"));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator operators[] = {{require_drawn_darts(topology_state),0,2},{require_drawn_path_edges(topology_state),0,1}};
  FolFold extra[2];
  fol_operators_begin(extra,2,operators);
  ThmBody statement = law("drawn-path-tail-fiber"), form = topology_application(statement.y,equality_axioms.Eq);
  Symbol g = statement.x, j = fst(Y), dart = snd(Y), path = snd(X), seq = snd(path);
  Theorem premise = logic_assume(g), typedPath = logic_and_left(premise);
  PathFiber p = {path_index_view(X,typedPath),dart,j,at(seq,j),typedPath,logic_and_right(premise)};
  Symbol h = both(g,form.x), k = both(g,form.y);
  Theorem forward = path_fiber_classify(&p,form.y,logic_and_right(logic_assume(h)));
  ThmBody cases = topology_application(form.y,boolean.Or);
  Theorem left = path_fiber_from_side(&p,false,logic_and_right(logic_assume(both(k,cases.x))),form.x);
  Theorem right = path_fiber_from_side(&p,true,logic_and_right(logic_assume(both(k,cases.y))),form.x);
  Theorem backward = logic_or_cases(logic_and_right(logic_assume(k)),left,right);
  Theorem result = logic_equivalence(logic_curry(forward),logic_curry(backward));
  fol_operators_end(extra,2);
  drawn_end(&scopes);
  return result;
}
