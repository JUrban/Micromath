typedef struct {
  Stitch *points;
  StitchStage move;
  Theorem atCuts[2], finite, closed, afterPerm;
} OrbitCuts;

static Theorem cut_finitary(const char *name, Symbol a, Symbol b, Theorem premise) {
  return use_map_law(four_color_finitary_fact(topology_state,name,a,b),premise);
}

static void cut_read_ports(OrbitCuts *c, Theorem apart) {
  Stitch *v = c->points;
  Symbol g = get_thm(apart)->x, a = v->cut[0], b = v->cut[1];
  Theorem testsA[] = {reflexive(g,a),apart};
  Theorem reverse = fol_rewrite(apart,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(a,b)));
  Theorem testsB[] = {reverse,reflexive(g,b)};
  c->atCuts[0] = stitch_value(v,&c->move,a,v->live[0],testsA,0);
  c->atCuts[1] = stitch_value(v,&c->move,b,v->live[1],testsB,1);
}

static Theorem cut_unaffected_steps(const OrbitCuts *c, Symbol all, Symbol g) {
  const Stitch *v = c->points;
  Symbol x = fol_witness(all,false);
  ThmBody shape = topology_application(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  ThmBody row = topology_application(shape.y,boolean.Impl);
  Symbol h = both(both(g,shape.x),row.x);
  Theorem member = topology_matched(logic_extract(h,shape.x),set_in(x,v->carrier));
  Theorem tests = logic_and_right(logic_assume(h)), bothTests[] = {logic_and_left(tests),logic_and_right(tests)};
  Theorem equation = stitch_value(v,&c->move,x,member,bothTests,2);
  return fol_all_intro(all,logic_curry(logic_curry(topology_matched(equation,row.y))));
}

static Theorem cut_inverse_case(const OrbitCuts *c, Symbol x, Theorem member, const Theorem tests[2], unsigned arm) {
  const Stitch *v = c->points;
  Symbol g = get_thm(member)->x, p = c->move.before, q = c->move.after;
  Symbol a = v->cut[0], b = v->cut[1], eqA = eq_value(x,a), eqB = eq_value(x,b);
  Symbol va = at(q,b), vb = at(q,a), vx = at(q,x);
  Theorem caseValue = choose_ite(eqA,va,ite(eqB,vb,vx),arm == 0,tests[0]);
  if (arm)
    caseValue = topology_equal_chain(caseValue,choose_ite(eqB,vb,vx,arm == 1,tests[1]));
  Theorem expected;
  if (arm == 2) {
    expected = logic_eq_symmetry(stitch_value(v,&c->move,x,member,tests,arm));
  } else {
    Theorem moved = topology_guarded_argument(require_graph_apply(topology_state),tests[arm],p,true);
    expected = topology_equal_chain(moved,logic_eq_symmetry(logic_weaken(g,c->atCuts[1-arm])));
  }
  return topology_equal_chain(expected,logic_eq_symmetry(caseValue));
}

static Theorem cut_inverse_relation(const OrbitCuts *c, Symbol guard) {
  const Stitch *v = c->points;
  Symbol d = v->carrier, p = c->move.before, q = c->move.after;
  Symbol def = require_permutation_successor_swap(topology_state), args = pair(d,pair(q,p)), cuts = pair(v->cut[0],v->cut[1]);
  Theorem equation = topology_opened(def,args,cuts);
  Symbol all = get_thm(equation)->f, x = fol_witness(all,false);
  ThmBody shape = topology_application(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(guard,shape.x), a = eq_value(x,v->cut[0]), b = eq_value(x,v->cut[1]);
  Symbol later = both(h,neg(a)), branches[] = {both(h,a),both(later,b),both(later,neg(b))};
  Theorem cases[3];
  for (unsigned i = 0; i < 3; ++i) {
    Symbol g = branches[i];
    Theorem live = topology_matched(logic_extract(g,shape.x),set_in(x,d));
    Theorem criteria[] = {logic_extract(g,i ? neg(a) : a),i ? logic_and_right(logic_assume(g)) : 0};
    cases[i] = cut_inverse_case(c,x,live,criteria,i);
  }
  Theorem first = logic_from_truth(h,proof_symm(bool_or_complement(a)));
  Theorem next = logic_from_truth(later,proof_symm(bool_or_complement(b)));
  Theorem checked = fol_all_intro(all,logic_curry(topology_matched(
      logic_or_cases(first,cases[0],logic_or_cases(next,cases[1],cases[2])),shape.y)));
  return fol_rewrite_reverse(checked,equation);
}

static Theorem cut_partition(const OrbitCuts *c, Theorem typed, Theorem cuts, Theorem original,
                            Theorem same, Theorem opposite) {
  const Stitch *v = c->points;
  Symbol d = v->carrier, p = c->move.before, q = c->move.after, a = v->cut[0], b = v->cut[1];
  Symbol g = get_thm(same)->x, data = pair(d,q), at = pair(a,b);
  Theorem inverse = cut_inverse_relation(c,g);
  Theorem backTypes = conjoin(logic_and_left(typed),conjoin(c->afterPerm,original));
  Theorem undo = conjoin(backTypes,conjoin(cuts,inverse));
  Theorem result = cut_finitary("permutation-swap-merged-orbit",pair(d,pair(q,p)),at,conjoin(undo,opposite));
  Symbol A = face_orbit(d,q,a), B = face_orbit(d,q,b);
  Theorem unionFlip = topology_exact_under(g,set_lattice_commutative(true,B,A));
  Theorem unionEq = topology_equal_chain(unionFlip,logic_eq_symmetry(result));
  Theorem exclusive = cut_finitary("orbit-disjoint-or-equal",data,at,conjoin(c->finite,c->afterPerm));
  Symbol separate = set_disjoint(A,B), eq = eq_value(A,B), h = both(g,separate), k = both(g,eq);
  Theorem one = logic_and_right(logic_assume(h));
  Theorem two = logic_contradiction(logic_and_right(logic_assume(k)),logic_weaken(k,opposite),separate);
  Theorem disjoint = logic_or_cases(exclusive,two,one);
  Theorem flipped = fol_rewrite(disjoint,set_disjoint_symmetric(A,B));
  return conjoin(flipped,unionEq);
}

static Theorem cut_word(const OrbitCuts *c, unsigned last, Symbol *word) {
  const Stitch *v = c->points;
  Symbol d = v->carrier, q = c->move.after, data = pair(d,q), end = v->cut[last];
  Symbol start = at(c->move.before,v->cut[1-last]), oldOrbit = face_orbit(d,q,end);
  Symbol op = require_closed_under(topology_state);
  Theorem carrier = fol_rewrite(c->closed,topology_opened(op,d,q));
  Theorem step = fol_apply_bounded(fol_all_eliminate(carrier,end),v->live[last],NULL);
  Theorem samePoint = c->atCuts[last];
  Theorem startIn = rewrite(step,topology_guarded_argument(sets.In,samePoint,d,false));
  Theorem ownEnd = cut_finitary("orbit-self",data,end,v->live[last]);
  Theorem stay = cut_finitary("orbit-closed",data,end,c->closed);
  stay = fol_rewrite(stay,topology_opened(op,oldOrbit,q));
  Theorem reaches = fol_apply_bounded(fol_all_eliminate(stay,end),ownEnd,NULL);
  reaches = rewrite(reaches,topology_guarded_argument(sets.In,samePoint,oldOrbit,false));
  Theorem coincides = cut_finitary("orbit-equal",data,pair(end,start),conjoin(c->finite,conjoin(c->afterPerm,reaches)));
  Theorem takesEnd = rewrite(ownEnd,topology_guarded_argument(sets.In,coincides,end,true));
  Theorem exists = cut_finitary("orbit-simple-path",data,pair(start,end),conjoin(c->closed,conjoin(startIn,takesEnd)));
  *word = fol_witness(get_thm(exists)->y,true);
  Theorem path = logic_and_left(fol_exists_eliminate(exists));
  Symbol withWord = pair(start,pair(end,*word));
  Theorem range = cut_finitary("orbit-simple-cycle-range",data,withWord,conjoin(c->closed,conjoin(path,samePoint)));
  range = topology_equal_chain(range,logic_eq_symmetry(coincides));
  Symbol graph = unary(require_to_list(topology_state),*word);
  Symbol extent = unary(require_function_image(topology_state),graph);
  range = topology_matched(range,eq_value(extent,oldOrbit));
  return conjoin(path,range);
}

static Theorem permutation_cut_segments(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"permutation-swap-orbits","permutation-swap-merged-orbit","orbit-disjoint-or-equal",
    "permutation-closed-carrier","orbit-self","orbit-closed","orbit-equal","orbit-simple-path","orbit-simple-cycle-range"};
  for (unsigned i = 0; i < sizeof names / sizeof *names; ++i)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(names[i]));
  FolFold uniform[12];
  topology_uniform_scopes(uniform);
  FolOperator operators[] = {{require_permutation_on(s),0,2},{require_graph_apply(s),0,2},
    {require_permutation_successor_swap(s),0,2},{require_finite(s),0,1},{require_finite_orbit(s),0,2},
    {require_closed_under(s),0,2},{require_finite_orbit_path(s),0,2},{require_to_list(s),0,1},
    {require_function_image(s),0,1}};
  FolFold folds[sizeof operators / sizeof *operators];
  fol_operators_begin(folds,sizeof operators / sizeof *operators,operators);
  Symbol challenge = definition_require(s,&jordan_challenge("permutation-cut-segments")->recipe);
  ThmBody law = topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Symbol g = law.x, d = fst(X), p = fst(snd(X)), q = snd(snd(X)), a = fst(Y), b = snd(Y), ends = pair(a,b);
  Theorem given = logic_assume(g), transposition = logic_and_left(given), same = logic_and_right(given);
  Theorem typed = logic_and_left(transposition), edits = logic_and_right(transposition);
  Theorem cuts = logic_and_left(edits), swap = logic_and_right(edits), second = logic_and_right(cuts);
  Theorem oldPerm = logic_and_left(logic_and_right(typed)), newPerm = logic_and_right(logic_and_right(typed));
  Stitch points = {.carrier=d,.cut={a,b},.live={logic_and_left(cuts),logic_and_left(second)}};
  Theorem closed = cut_finitary("permutation-closed-carrier",d,q,newPerm);
  OrbitCuts c = {&points,{p,q,{0,1},swap},{0,0},logic_and_left(typed),closed,newPerm};
  cut_read_ports(&c,logic_and_right(second));
  Theorem alternatives = cut_finitary("permutation-swap-orbits",X,ends,transposition);
  Theorem different = guarded_apply(logic_and_left(alternatives),same);
  Theorem partition = cut_partition(&c,typed,cuts,oldPerm,same,different);
  Symbol wa, wb;
  Theorem left = cut_word(&c,1,&wa), right = cut_word(&c,0,&wb);
  Symbol data = topology_application(topology_application(law.y,boolean.And).y,boolean.And).y;
  ThmBody output = topology_application(data,boolean.And);
  Theorem rows = cut_unaffected_steps(&c,output.x,g);
  Theorem words = fol_exists_intro(output.y,pair(wa,wb),conjoin(left,right));
  Theorem values = conjoin(c.atCuts[0],c.atCuts[1]);
  Theorem result = conjoin(partition,conjoin(values,conjoin(rows,words)));
  fol_operators_end(folds,sizeof operators / sizeof *operators);
  topology_uniform_end(uniform);
  return result;
}
