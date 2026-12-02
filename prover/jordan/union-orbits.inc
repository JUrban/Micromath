typedef struct {
  Symbol block, carrier, old, joint;
  Theorem oldPerm, steps, closed, subset;
} OrbitBlock;

static Theorem orbit_block_closure(Symbol set, Symbol step, Theorem permutation) {
  Theorem law = four_color_finitary_fact(topology_state,"permutation-closed-carrier",set,step);
  return use_map_law(law,permutation);
}

static Theorem orbit_union_closed(const OrbitBlock *v, Symbol step) {
  DefinitionState *s = topology_state;
  Symbol op = require_closed_under(s), d = v->carrier;
  Theorem old = orbit_block_closure(d,v->old,v->oldPerm);
  old = fol_rewrite(old,topology_opened(op,d,v->old));
  Theorem definition = topology_opened(op,d,step);
  Symbol all = get_thm(definition)->f, dart = fol_witness(all,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(dart,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(get_thm(v->steps)->x,row.x);
  Theorem member = topology_matched(logic_and_right(logic_assume(h)),set_in(dart,d));
  Theorem oldIn = fol_apply_bounded(fol_all_eliminate(logic_weaken(h,old),dart),member,NULL);
  Theorem read = fol_apply_bounded(fol_all_eliminate(logic_weaken(h,v->steps),dart),member,NULL);
  Theorem newIn = rewrite(oldIn,topology_guarded_argument(sets.In,logic_eq_symmetry(read),d,false));
  Theorem body = fol_all_intro(all,logic_curry(topology_matched(newIn,row.y)));
  return fol_rewrite_reverse(body,definition);
}

static Theorem orbit_union_restrict(const OrbitBlock *v, Theorem closed, Symbol all) {
  Symbol dart = fol_witness(all,false), guard = get_thm(closed)->x;
  ThmBody row = topology_application(get_thm(fol_evaluate(dart,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(guard,row.x);
  Theorem member = logic_and_right(logic_assume(h));
  Theorem conditions = conjoin(logic_weaken(h,closed),conjoin(logic_weaken(h,v->subset),
      conjoin(logic_weaken(h,v->closed),conjoin(logic_weaken(h,v->steps),member))));
  Theorem formula = four_color_finitary_fact(topology_state,"orbit-closed-agreement",pair(v->joint,v->block),dart);
  Theorem obtained = use_map_law(formula,conditions);
  return fol_all_intro(all,logic_curry(topology_matched(obtained,row.y)));
}

static Theorem disjoint_permutation_union_orbits(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"permutation-disjoint-union","permutation-closed-carrier","orbit-closed-agreement","orbit-closed-block-count"};
  for (unsigned i = 0; i < sizeof names / sizeof *names; ++i)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(names[i]));
  FolFold uniform[12];
  topology_uniform_scopes(uniform);
  FolOperator operators[] = {{require_permutation_on(s),0,2},{require_graph_apply(s),0,2},
                             {require_finite(s),0,1},{require_closed_under(s),0,2},
                             {require_finite_orbit(s),0,2},{require_orbit_family(s),0,2},
                             {require_nat_cardinality(s),0,1}};
  FolFold folds[sizeof operators / sizeof *operators];
  fol_operators_begin(folds,sizeof operators / sizeof *operators,operators);
  Symbol challenge = definition_require(s,&jordan_challenge("disjoint-permutation-union-orbits")->recipe);
  ThmBody law = topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Symbol g = law.x, a = fst(X), p = snd(X), b = fst(Y), q = snd(Y), d = set_union2(a,b), f = set_union2(p,q);
  Symbol joint = pair(d,f), blockArgs = pair(pair(a,p),pair(b,q));
  Theorem given = logic_assume(g), disjoint = logic_and_left(given), types = logic_and_right(given);
  Theorem joined = use_map_law(four_color_finitary_fact(s,"permutation-disjoint-union",blockArgs,Y),given);
  Theorem values = logic_and_right(joined), closed = orbit_block_closure(d,f,logic_and_left(joined));
  OrbitBlock sides[] = {{pair(a,p),a,p,joint,logic_and_left(types),logic_and_left(values),0,
                        logic_from_truth(g,proof_equation(set_union_inclusion(a,b,false)))},
                       {pair(b,q),b,q,joint,logic_and_right(types),logic_and_right(values),0,
                        logic_from_truth(g,proof_equation(set_union_inclusion(a,b,true)))}};
  ThmBody answer = topology_application(law.y,boolean.And);
  ThmBody claims = topology_application(answer.x,boolean.And);
  Symbol row[] = {topology_application(claims.x,boolean.And).y,topology_application(claims.y,boolean.And).y};
  Theorem points[2];
  for (unsigned i = 0; i < 2; ++i) {
    sides[i].closed = orbit_union_closed(&sides[i],f);
    points[i] = conjoin(sides[i].closed,orbit_union_restrict(&sides[i],closed,row[i]));
  }
  ThmBody addCount = topology_application(answer.y,boolean.Impl);
  Symbol h = both(g,addCount.x);
  Theorem unionIsD = reflexive(g,d);
  Theorem blocks = conjoin(unionIsD,conjoin(disjoint,conjoin(conjoin(sides[0].closed,sides[0].steps),
                                                         conjoin(sides[1].closed,sides[1].steps))));
  Theorem typed = conjoin(logic_weaken(h,closed),logic_weaken(h,blocks));
  Theorem sum = use_map_law(four_color_finitary_fact(s,"orbit-closed-block-count",joint,blockArgs),
                          conjoin(logic_and_right(logic_assume(h)),typed));
  Theorem result = conjoin(conjoin(points[0],points[1]),logic_curry(topology_matched(sum,addCount.y)));
  fol_operators_end(folds,sizeof operators / sizeof *operators);
  topology_uniform_end(uniform);
  return result;
}
