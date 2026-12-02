static Theorem successor_swap_values(void) {
  DefinitionState *s = topology_state;
  FolFold uniform[12];
  topology_uniform_scopes(uniform);
  FolOperator operators[] = {{require_graph_apply(s),0,2},{require_permutation_successor_swap(s),0,2}};
  FolFold folds[2];
  fol_operators_begin(folds,2,operators);
  Symbol challenge = definition_require(s,&jordan_challenge("successor-swap-values")->recipe);
  ThmBody law = topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Symbol d = fst(X), p = fst(snd(X)), q = snd(snd(X)), a = fst(Y), b = snd(Y), h = law.x;
  Theorem given = logic_assume(h), side = logic_and_right(given), data = logic_and_right(side);
  Stitch points = {.carrier=d,.cut={a,b},.live={logic_and_left(side),logic_and_left(data)}};
  OrbitCuts c = {.points=&points,.move={p,q,{0,1},logic_and_left(given)}};
  cut_read_ports(&c,logic_and_right(data));
  Symbol all = topology_application(topology_application(law.y,boolean.And).y,boolean.And).y;
  Theorem result = conjoin(c.atCuts[0],conjoin(c.atCuts[1],cut_unaffected_steps(&c,all,h)));
  fol_operators_end(folds,2);
  topology_uniform_end(uniform);
  return topology_matched(result,law.y);
}

static Theorem swap_block_read(Symbol carrier, Symbol p, Symbol q, Symbol cuts, Symbol x,
                               Theorem known, Theorem bound) {
  Symbol op = require_permutation_successor_swap(topology_state), input = pair(carrier,pair(p,q));
  Theorem opened = fol_rewrite(logic_weaken(get_thm(bound)->x,known),topology_opened(op,input,cuts));
  return fol_apply_bounded(fol_all_eliminate(opened,x),bound,NULL);
}

static Theorem successor_swap_block_agreement(void) {
  DefinitionState *s = topology_state;
  FolFold uniform[12];
  topology_uniform_scopes(uniform);
  FolOperator operators[] = {{require_graph_apply(s),0,2},{require_permutation_successor_swap(s),0,2}};
  FolFold folds[2];
  fol_operators_begin(folds,2,operators);
  Symbol problem = definition_require(s,&jordan_challenge("successor-swap-block-agreement")->recipe);
  ThmBody law = topology_application(get_thm(topology_opened(problem,X,Y))->f,boolean.Impl);
  Symbol outer = fst(X), inner = snd(X), d = fst(outer), c = fst(inner);
  Symbol p = fst(snd(outer)), q = snd(snd(outer)), f = fst(snd(inner)), g = snd(snd(inner));
  Symbol a = fst(Y), b = snd(Y), cuts = pair(a,b), all = law.y, x = fol_witness(all,false);
  ThmBody claim = topology_application(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(law.x,claim.x);
  Theorem joint = logic_and_left(logic_assume(h)), bound = topology_matched(logic_and_right(logic_assume(h)),set_in(x,c));
  Theorem inclusion = logic_and_left(joint), tails = logic_and_right(joint), points = logic_and_left(tails);
  Theorem others = logic_and_right(tails), swaps = logic_and_left(others), before = logic_and_right(others);
  Theorem live = topology_subset_member(x,c,d,inclusion,bound);
  Theorem onBig = swap_block_read(d,p,q,cuts,x,logic_and_left(swaps),live);
  Theorem onSmall = swap_block_read(c,f,g,cuts,x,logic_and_right(swaps),bound);
  Symbol locations[] = {b,a,x};
  Theorem members[] = {logic_and_right(points),logic_and_left(points),bound}, reads[3];
  for (unsigned i = 0; i < 3; ++i)
    reads[i] = fol_apply_bounded(fol_all_eliminate(before,locations[i]),members[i],NULL);
  Theorem targets = logic_eq_congruence(boolean.Pair,reads[0],logic_eq_congruence(boolean.Pair,reads[1],reads[2]));
  Symbol v = context.Bvar0, first = ctx_lift(eq_value(x,a)), second = ctx_lift(eq_value(x,b));
  Symbol branch = ite(first,fst(v),ite(second,fst(snd(v)),snd(snd(v))));
  Theorem equations = fol_object_congruence(targets,branch);
  Theorem same = topology_equal_chain(onBig,topology_equal_chain(equations,logic_eq_symmetry(onSmall)));
  Theorem result = fol_all_intro(all,logic_curry(topology_matched(same,claim.y)));
  fol_operators_end(folds,2);
  topology_uniform_end(uniform);
  return result;
}
