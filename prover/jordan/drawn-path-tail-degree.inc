static Symbol preceding_path_dart(Symbol sequence, Symbol j) {
  return pair(at(sequence,j),at(sequence,set_bigunion(j)));
}

static Theorem path_index_predecessor(const DrawnPath *p, Symbol i, Symbol j, Theorem bound, Theorem nextEq) {
  Symbol g = get_thm(bound)->x, indices = p->indices;
  Theorem iNat = topology_walk_set_apply("nat-member",indices,i,conjoin(logic_weaken(g,p->indexNatural),bound));
  Theorem advance = topology_walk_next_as_successor(i,iNat);
  Theorem eq = topology_equal_chain(logic_eq_symmetry(nextEq),advance);
  Theorem pred = topology_walk_set_apply("nat-successor-union",i,i,iNat);
  Theorem image = fol_object_congruence(eq,set_bigunion(context.Bvar0));
  return topology_matched(topology_equal_chain(image,pred),eq_value(set_bigunion(j),i));
}

static Theorem path_dart_options(const PathFiber *p, Theorem input) {
  Symbol j = p->j, seq = p->path.seq, dart = p->dart, g = get_thm(input)->x;
  Theorem guard = conjoin(logic_weaken(g,p->pathProof),logic_weaken(g,p->jIn));
  Theorem fib = topology_implication("drawn-path-tail-fiber",X,pair(j,dart),guard);
  Theorem either = rewrite(input,fib);
  ThmBody options = topology_application(get_thm(either)->y,boolean.Or);
  Symbol exact[2] = {eq_value(dart,directed_path_dart(seq,j,false)),eq_value(dart,preceding_path_dart(seq,j))};
  Symbol l = both(g,options.x), r = both(g,options.y);
  Theorem forward = topology_matched(logic_and_right(logic_and_right(logic_assume(l))),exact[0]);
  Theorem exists = logic_and_right(logic_assume(r));
  Symbol i = fol_witness(options.y,true);
  Theorem parts = fol_exists_eliminate(exists), aligned = logic_and_right(parts);
  Theorem iIn = topology_matched(logic_and_left(parts),set_in(i,p->path.indices));
  Theorem nextEq = topology_matched(logic_and_left(aligned),eq_value(step_index(i),j));
  Theorem back = path_index_predecessor(&p->path,i,j,iIn,nextEq);
  Symbol predicate = pair(ctx_lift(at(seq,j)),at(ctx_lift(seq),context.Bvar0));
  Theorem wanted = topology_equal_chain(logic_and_right(aligned),fol_object_congruence(logic_eq_symmetry(back),predicate));
  Theorem backward = topology_matched(wanted,exact[1]);
  return logic_or_cases(either,logic_or_intro(forward,exact[1],false),logic_or_intro(backward,exact[0],true));
}

static Theorem path_distinct_alternative(Symbol dart, Symbol center, const Symbol candidate[2], unsigned original,
                                        Theorem centerValue, Theorem distinct, Theorem choices) {
  Symbol g = get_thm(choices)->x, claim = eq_value(dart,candidate[1-original]);
  Symbol impossible = eq_value(dart,candidate[original]), h = both(g,impossible);
  Theorem equal = topology_equal_chain(logic_and_right(logic_assume(h)),logic_eq_symmetry(logic_weaken(h,centerValue)));
  Theorem excluded = logic_contradiction(topology_matched(equal,eq_value(dart,center)),logic_weaken(h,distinct),claim);
  Theorem other = logic_and_right(logic_assume(both(g,claim)));
  return original ? logic_or_cases(choices,other,excluded) : logic_or_cases(choices,excluded,other);
}

static Theorem path_tail_degree_at_vertex(const PathFiber *fiber, Theorem center, Theorem alternatives[2]) {
  Symbol j = fiber->j, seq = fiber->path.seq, d = fiber->dart, g = get_thm(center)->x;
  Symbol candidate[] = {directed_path_dart(seq,j,false),preceding_path_dart(seq,j)};
  Symbol tails[] = {fst(snd(Y)),snd(snd(Y))};
  Theorem branches[2], centerChoices = path_dart_options(fiber,center);
  for (unsigned k = 0; k < 2; ++k) {
    Symbol h = both(g,eq_value(d,candidate[k]));
    Theorem centerValue = logic_and_right(logic_assume(h)), value[2];
    for (unsigned i = 0; i < 2; ++i) {
      PathFiber other = *fiber;
      other.dart = tails[i];
      Theorem specs = logic_weaken(h,alternatives[i]), rest = logic_and_right(specs);
      Theorem tail = topology_equal_chain(logic_and_left(rest),logic_weaken(h,logic_and_right(center)));
      Theorem opts = path_dart_options(&other,conjoin(logic_and_left(specs),tail));
      Theorem distinct = topology_matched(logic_and_right(rest),neg(eq_value(tails[i],d)));
      value[i] = path_distinct_alternative(tails[i],d,candidate,k,centerValue,distinct,opts);
    }
    branches[k] = topology_equal_chain(value[0],logic_eq_symmetry(value[1]));
  }
  return logic_or_cases(centerChoices,branches[0],branches[1]);
}

static Theorem drawn_path_tail_degree(void) {
  require_topology_theorem(topology_state,jordan_challenge("drawn-path-darts"));
  require_topology_theorem(topology_state,jordan_challenge("drawn-path-tail-fiber"));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-successor-union"));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator operators[] = {{require_drawn_darts(topology_state),0,2},{require_drawn_path_edges(topology_state),0,1}};
  FolFold extra[2];
  fol_operators_begin(extra,2,operators);
  ThmBody statement = law("drawn-path-tail-degree");
  Symbol g = statement.x, d = fst(Y);
  Theorem input = logic_assume(g), typedPath = logic_and_left(input), rest = logic_and_right(input);
  Theorem inD = logic_and_left(rest), others = logic_and_right(rest), alternatives[] = {logic_and_left(others),logic_and_right(others)};
  DrawnPath p = path_index_view(X,typedPath);
  Theorem classified = topology_implication("drawn-path-darts",X,d,typedPath);
  Theorem exists = rewrite(inD,classified);
  Symbol i = fol_witness(get_thm(exists)->y,true), positions[] = {i,step_index(i)};
  Theorem row = fol_exists_eliminate(exists), index = topology_matched(logic_and_left(row),set_in(i,p.indices));
  Theorem bounds[2];
  topology_finite_index_bounds(p.indices,i,p.indexNatural,index,&bounds[0],&bounds[1]);
  Symbol dirs[] = {eq_value(d,directed_path_dart(p.seq,i,false)),eq_value(d,directed_path_dart(p.seq,i,true))};
  Theorem choices = topology_matched(logic_and_right(row),term(boolean.Or,dirs[0],dirs[1]));
  Theorem result[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol h = both(g,dirs[k]), j = positions[k], u = at(p.seq,j);
    PathFiber fiber = {p,d,j,u,typedPath,bounds[k]};
    Theorem ends = fol_object_congruence(logic_and_right(logic_assume(h)),fst(context.Bvar0));
    Theorem same = topology_matched(ends,eq_value(fst(d),u));
    result[k] = topology_matched(path_tail_degree_at_vertex(&fiber,conjoin(logic_weaken(h,inD),same),alternatives),statement.y);
  }
  Theorem coverage = logic_or_cases(choices,result[0],result[1]);
  fol_operators_end(extra,2);
  drawn_end(&scopes);
  return coverage;
}
