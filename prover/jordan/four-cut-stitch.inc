typedef struct {
  Symbol before, after;
  unsigned cuts[2];
  Theorem rule;
} StitchStage;

typedef struct {
  Symbol carrier, cut[4];
  Theorem live[4], different[4][4];
  StitchStage actual[2], alternative[4];
} Stitch;

static Theorem stitch_value(const Stitch *s, const StitchStage *stage, Symbol point,
                            Theorem member, const Theorem tests[2], unsigned arm) {
  Symbol g = get_thm(member)->x, left = s->cut[stage->cuts[0]], right = s->cut[stage->cuts[1]];
  Symbol a = eq_value(point,left), b = eq_value(point,right), p = stage->before;
  Symbol va = at(p,right), vb = at(p,left), vx = at(p,point);
  Symbol inputs = pair(s->carrier,pair(p,stage->after)), pairOfCuts = pair(left,right);
  Theorem def = topology_opened(require_permutation_successor_swap(topology_state),inputs,pairOfCuts);
  Theorem all = fol_rewrite(logic_weaken(g,stage->rule),def);
  Theorem statement = fol_apply_bounded(fol_all_eliminate(all,point),member,NULL);
  Theorem value = choose_ite(a,va,ite(b,vb,vx),arm == 0,tests[0]);
  if (arm)
    value = topology_equal_chain(value,choose_ite(b,vb,vx,arm == 1,tests[1]));
  return topology_equal_chain(statement,value);
}

static Theorem stitch_readback(const Stitch *s, const StitchStage stages[], unsigned count,
                               Symbol point, unsigned position, Theorem member, const Theorem outside[4]) {
  Symbol g = get_thm(member)->x;
  Theorem result = reflexive(g,at(stages[count-1].after,point));
  for (unsigned j = count; j > 0; --j) {
    const StitchStage *stage = stages+j-1;
    unsigned arm = position == stage->cuts[0] ? 0 : position == stage->cuts[1] ? 1 : 2;
    Theorem tests[2];
    for (unsigned k = 0; k < 2; ++k) {
      unsigned target = stage->cuts[k];
      tests[k] = position >= 4 ? outside[target] : position == target ? reflexive(g,point)
                                                                     : logic_weaken(g,s->different[position][target]);
    }
    Theorem lookup = stitch_value(s,stage,point,member,tests,arm);
    result = topology_equal_chain(result,lookup);
    if (arm < 2) {
      position = stage->cuts[1-arm];
      point = s->cut[position];
      member = logic_weaken(g,s->live[position]);
    }
  }
  return result;
}

static Theorem stitch_aligned_value(const Stitch *s, Symbol point, unsigned pos, Theorem member, const Theorem outside[4]) {
  Theorem original = stitch_readback(s,s->actual,2,point,pos,member,outside);
  Theorem virtual = stitch_readback(s,s->alternative,4,point,pos,member,outside);
  return topology_equal_chain(original,logic_eq_symmetry(virtual));
}

static Theorem stitch_cases(const Stitch *s, Symbol point, unsigned index, Theorem member,
                            const Theorem cutValues[4], Theorem outside[4]) {
  Symbol g = get_thm(member)->x;
  if (index == 4) {
    Theorem excluded[4];
    for (unsigned i = 0; i < 4; ++i)
      excluded[i] = logic_weaken(g,outside[i]);
    return stitch_aligned_value(s,point,index,member,excluded);
  }
  Symbol cut = s->cut[index], test = eq_value(point,cut);
  Symbol yes = both(g,test), no = both(g,neg(test));
  Theorem eq = logic_and_right(logic_assume(yes));
  Symbol apply = require_graph_apply(topology_state), p = s->actual[1].after, q = s->alternative[3].after;
  Theorem left = topology_guarded_argument(apply,eq,p,true), right = topology_guarded_argument(apply,eq,q,true);
  Theorem same = topology_equal_chain(left,topology_equal_chain(logic_weaken(yes,cutValues[index]),logic_eq_symmetry(right)));
  outside[index] = logic_and_right(logic_assume(no));
  Theorem other = stitch_cases(s,point,index+1,logic_weaken(no,member),cutValues,outside);
  return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(test))),same,other);
}

static Theorem stitch_all_values(const Stitch *s, Symbol all, Symbol g) {
  Theorem atCuts[4], negative[4];
  for (unsigned i = 0; i < 4; ++i)
    atCuts[i] = stitch_aligned_value(s,s->cut[i],i,s->live[i],NULL);
  Symbol point = fol_witness(all,false);
  ThmBody shape = topology_application(get_thm(fol_evaluate(point,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,shape.x);
  Theorem member = topology_matched(logic_and_right(logic_assume(h)),set_in(point,s->carrier));
  Theorem result = stitch_cases(s,point,0,member,atCuts,negative);
  return fol_all_intro(all,logic_curry(topology_matched(result,shape.y)));
}

static void stitch_unpack_points(Stitch *v, Theorem members, Theorem distinct) {
  for (unsigned i = 0; i < 4; ++i) {
    v->live[i] = i == 3 ? members : logic_and_left(members);
    if (i < 3)
      members = logic_and_right(members);
    v->live[i] = topology_matched(v->live[i],set_in(v->cut[i],v->carrier));
  }
  for (unsigned i = 0; i < 4; ++i) {
    for (unsigned j = i+1; j < 4; ++j) {
      Symbol a = v->cut[i], b = v->cut[j];
      Theorem law = i == 2 ? distinct : logic_and_left(distinct);
      law = topology_matched(law,neg(eq_value(a,b)));
      v->different[i][j] = law;
      v->different[j][i] = fol_rewrite(law,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(a,b)));
      if (i < 2)
        distinct = logic_and_right(distinct);
    }
  }
}

static Theorem stitch_produce(Stitch *v, Symbol before, Theorem perm, unsigned left, unsigned right, StitchStage *stage) {
  Symbol a = v->cut[left], b = v->cut[right];
  Splice change = permutation_data(v->carrier,before,a,b,perm);
  change.aIn = v->live[left];
  change.bIn = v->live[right];
  change.apart = v->different[left][right];
  Symbol after;
  Theorem result = swapped_exists(&change,pair(a,b),perm,&after);
  *stage = (StitchStage){before,after,{left,right},logic_and_right(result)};
  return logic_and_left(result);
}

static Theorem four_cut_stitch_permutations(void) {
  DefinitionState *s = topology_state;
  require_topology_theorem(s,jordan_challenge("permutation-swap-exists"));
  FolFold uniform[12];
  topology_uniform_scopes(uniform);
  FolOperator operators[] = {{require_permutation_on(s),0,2},{require_graph_apply(s),0,2},
                             {require_permutation_successor_swap(s),0,2}};
  FolFold folds[sizeof operators / sizeof *operators];
  fol_operators_begin(folds,sizeof operators / sizeof *operators,operators);
  Symbol problem = definition_require(s,&jordan_challenge("four-cut-stitch-permutations")->recipe);
  ThmBody law = topology_application(get_thm(topology_opened(problem,X,Y))->f,boolean.Impl);
  Symbol g = law.x, d = fst(X), p = fst(snd(X)), oldMid = fst(snd(snd(X))), oldEnd = snd(snd(snd(X)));
  Symbol cuts[] = {fst(Y),fst(snd(Y)),fst(snd(snd(Y))),snd(snd(snd(Y)))};
  Stitch v = {.carrier=d,.cut={cuts[0],cuts[1],cuts[2],cuts[3]}};
  Theorem input = logic_assume(g), perm = logic_and_left(input), tail = logic_and_right(input);
  Theorem actuality = logic_and_left(tail), cutsData = logic_and_right(tail);
  stitch_unpack_points(&v,logic_and_left(cutsData),logic_and_right(cutsData));
  v.actual[0] = (StitchStage){p,oldMid,{0,1},logic_and_left(actuality)};
  v.actual[1] = (StitchStage){oldMid,oldEnd,{2,3},logic_and_right(actuality)};
  unsigned moves[4][2] = {{0,2},{1,3},{0,3},{2,1}};
  Theorem typed[4], swaps[4];
  for (unsigned i = 0; i < 4; ++i) {
    typed[i] = stitch_produce(&v,p,perm,moves[i][0],moves[i][1],v.alternative+i);
    p = v.alternative[i].after;
    perm = typed[i];
    swaps[i] = v.alternative[i].rule;
  }
  Symbol w = pair(v.alternative[0].after,pair(v.alternative[1].after,pair(v.alternative[2].after,v.alternative[3].after)));
  Symbol evaluated = get_thm(fol_evaluate(w,fol_body(law.y,true)))->f;
  Symbol all = topology_application(topology_application(evaluated,boolean.And).y,boolean.And).y;
  Theorem rows = stitch_all_values(&v,all,g);
  Theorem types = conjoin(typed[0],conjoin(typed[1],conjoin(typed[2],typed[3])));
  Theorem exchanges = conjoin(swaps[0],conjoin(swaps[1],conjoin(swaps[2],swaps[3])));
  Theorem result = fol_exists_intro(law.y,w,topology_matched(conjoin(types,conjoin(exchanges,rows)),evaluated));
  fol_operators_end(folds,sizeof operators / sizeof *operators);
  topology_uniform_end(uniform);
  return result;
}
