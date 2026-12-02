typedef struct {
  Stitch cuts;
  Symbol p[5], physical, guard;
  Theorem perm[5], actualPerm, finite, changes[4], rows;
} StitchOrbits;

static Symbol stitch_orbit(const StitchOrbits *s, unsigned stage, unsigned root) {
  return face_orbit(s->cuts.carrier,s->p[stage],s->cuts.cut[root]);
}

static Theorem stitch_stage_guard(const StitchOrbits *s, unsigned stage, unsigned a, unsigned b) {
  const Stitch *d = &s->cuts;
  Theorem typed = conjoin(s->finite,conjoin(s->perm[stage],s->perm[stage+1]));
  Theorem ends = conjoin(d->live[a],conjoin(d->live[b],d->different[a][b]));
  return conjoin(typed,conjoin(ends,s->changes[stage]));
}

static Theorem stitch_stage_law(const StitchOrbits *s, const char *name, unsigned stage, Symbol args, Theorem given) {
  Symbol input = pair(s->cuts.carrier,pair(s->p[stage],s->p[stage+1]));
  return cut_finitary(name,input,args,given);
}

static Theorem stitch_self(const StitchOrbits *s, unsigned stage, unsigned root) {
  Symbol p = pair(s->cuts.carrier,s->p[stage]);
  return cut_finitary("orbit-self",p,s->cuts.cut[root],s->cuts.live[root]);
}

static Theorem stitch_member_eq(Symbol point, Theorem member, Theorem eq) {
  return rewrite(member,topology_guarded_argument(sets.In,eq,point,true));
}

static Theorem stitch_nonmember_eq(Symbol point, Theorem absent, Theorem eq) {
  Symbol key = context.Bvar0;
  return rewrite(absent,fol_object_congruence(eq,neg(set_in(ctx_lift(point),key))));
}

static Theorem stitch_avoid(const StitchOrbits *s, Symbol point, Symbol from, Symbol to, Theorem sub, Theorem absent) {
  Symbol g = s->guard, claim = set_in(point,from), h = both(g,claim);
  Theorem in = topology_subset_member(point,from,to,logic_weaken(h,sub),logic_and_right(logic_assume(h)));
  Theorem failure = logic_contradiction(in,topology_matched(logic_weaken(h,absent),neg(get_thm(in)->y)),boolean.False);
  return topology_negate_after_contradiction(failure);
}

static Theorem stitch_disjoint(const StitchOrbits *s, unsigned stage, unsigned first, unsigned second, Theorem apart) {
  Symbol a = stitch_orbit(s,stage,first), b = stitch_orbit(s,stage,second), g = s->guard;
  Symbol args = pair(s->cuts.cut[first],s->cuts.cut[second]), p = pair(s->cuts.carrier,s->p[stage]);
  Theorem choice = cut_finitary("orbit-disjoint-or-equal",p,args,conjoin(s->finite,s->perm[stage]));
  Symbol test = eq_value(a,b), disjoint = set_disjoint(a,b), h = both(g,test), k = both(g,disjoint);
  Theorem contradiction = logic_contradiction(logic_and_right(logic_assume(h)),topology_matched(logic_weaken(h,apart),neg(test)),disjoint);
  return logic_or_cases(topology_matched(choice,term(boolean.Or,test,disjoint)),contradiction,logic_and_right(logic_assume(k)));
}

static Theorem stitch_disjoint_member(Symbol a, Symbol b, Symbol point, Theorem separate, Theorem member) {
  Theorem definition = set_disjoint_definition(a,b);
  Theorem all = fol_rewrite(topology_matched(separate,set_disjoint(a,b)),definition);
  Theorem test = fol_all_eliminate(all,point);
  return topology_matched(guarded_apply(test,member),neg(set_in(point,b)));
}

static Theorem stitch_bound(const StitchOrbits *s, Symbol a, Symbol b, bool second, Theorem eq) {
  Symbol chosen = second ? b : a;
  Theorem member = logic_from_truth(s->guard,proof_equation(set_union_inclusion(a,b,second)));
  return rewrite(member,topology_guarded_argument(sets.Subset,eq,chosen,true));
}

static Theorem stitch_not_either(Symbol dart, Symbol a, Symbol b, Theorem noA, Theorem noB) {
  return fol_rewrite_reverse(conjoin(noA,noB),bool_not_or(set_in(dart,a),set_in(dart,b)));
}

static Theorem stitch_no_union(Symbol dart, Symbol a, Symbol b, Theorem noA, Theorem noB) {
  Theorem neither = stitch_not_either(dart,a,b,noA,noB);
  return fol_rewrite_reverse(neither,proof_diagonal_congruence(boolean.Not,set_union2_membership(dart,a,b)));
}

static Theorem stitch_keep(const StitchOrbits *s, unsigned stage, unsigned a, unsigned b,
                            unsigned root, Theorem noA, Theorem noB) {
  Symbol point = s->cuts.cut[root], set = stitch_orbit(s,stage,root), cuts = pair(s->cuts.cut[a],s->cuts.cut[b]);
  Theorem neither = fol_rewrite_reverse(conjoin(noA,noB),
      bool_not_or(set_in(s->cuts.cut[a],set),set_in(s->cuts.cut[b],set)));
  Theorem law = stitch_stage_law(s,"permutation-swap-unaffected",stage,pair(cuts,point),
      conjoin(stitch_stage_guard(s,stage,a,b),s->cuts.live[root]));
  return guarded_apply(logic_and_left(law),neither);
}

static Theorem stitch_merge(const StitchOrbits *s, unsigned stage, unsigned a, unsigned b, Theorem aOutsideB) {
  Symbol out = stitch_orbit(s,stage,b), in = stitch_orbit(s,stage,a), point = s->cuts.cut[a];
  Symbol g = s->guard, h = both(g,eq_value(in,out)), cuts = pair(point,s->cuts.cut[b]);
  Theorem atPoint = logic_weaken(h,stitch_self(s,stage,a));
  Theorem onBoth = stitch_member_eq(point,atPoint,logic_and_right(logic_assume(h)));
  Theorem absent = topology_matched(logic_weaken(h,aOutsideB),neg(get_thm(onBoth)->y));
  Theorem different = topology_negate_after_contradiction(logic_contradiction(onBoth,absent,boolean.False));
  return stitch_stage_law(s,"permutation-swap-merged-orbit",stage,cuts,
      conjoin(stitch_stage_guard(s,stage,a,b),different));
}

static Theorem stitch_orbit_agrees(const StitchOrbits *s, unsigned root) {
  Symbol d = s->cuts.carrier, a = s->physical, b = s->p[4], point = s->cuts.cut[root];
  Theorem outside = cut_finitary("permutation-closed-carrier",d,a,s->actualPerm);
  Theorem sub = logic_from_truth(s->guard,proof_equation(set_subset_reflexive(d)));
  Theorem data = conjoin(outside,conjoin(sub,conjoin(outside,conjoin(s->rows,s->cuts.live[root]))));
  return cut_finitary("orbit-closed-agreement",pair(pair(d,a),pair(d,b)),point,data);
}

static void stitched_faces(const StitchOrbits *s, Theorem groups, Theorem answer[2]) {
  const Symbol *x = s->cuts.cut;
  Symbol old = stitch_orbit(s,0,0), ear = stitch_orbit(s,0,1);
  Theorem sameOld = logic_and_left(groups), sameEar = logic_and_left(logic_and_right(groups));
  Theorem exclusive = stitch_disjoint(s,0,0,1,logic_and_right(logic_and_right(groups)));
  Theorem mirror = fol_rewrite(exclusive,set_disjoint_symmetric(old,ear));
  Theorem oldIn[2] = {stitch_self(s,0,0),stitch_member_eq(x[2],stitch_self(s,0,2),logic_eq_symmetry(sameOld))};
  Theorem earIn[2] = {stitch_self(s,0,1),stitch_member_eq(x[3],stitch_self(s,0,3),logic_eq_symmetry(sameEar))};
  Theorem offEar[2], offOld[2];
  for (unsigned i = 0; i < 2; ++i) {
    offEar[i] = stitch_disjoint_member(old,ear,x[2*i],exclusive,oldIn[i]);
    offOld[i] = stitch_disjoint_member(ear,old,x[1+2*i],mirror,earIn[i]);
  }
  Theorem cuts = topology_implication("permutation-cut-segments",pair(s->cuts.carrier,pair(s->p[0],s->p[1])),pair(x[0],x[2]),
      conjoin(stitch_stage_guard(s,0,0,2),sameOld));
  Theorem oldParts = logic_and_left(cuts), oldCover = logic_and_right(oldParts);
  Symbol o0 = stitch_orbit(s,1,0), o1 = stitch_orbit(s,1,2);
  Theorem earKeeps[2];
  for (unsigned i = 0; i < 2; ++i) {
    Theorem alignEar = i ? sameEar : reflexive(s->guard,ear);
    earKeeps[i] = stitch_keep(s,0,0,2,1+2*i,stitch_nonmember_eq(x[0],offEar[0],alignEar),stitch_nonmember_eq(x[2],offEar[1],alignEar));
  }
  Theorem sameMidEar = topology_equal_chain(logic_eq_symmetry(earKeeps[0]),topology_equal_chain(sameEar,earKeeps[1]));
  cuts = topology_implication("permutation-cut-segments",pair(s->cuts.carrier,pair(s->p[1],s->p[2])),pair(x[1],x[3]),
      conjoin(stitch_stage_guard(s,1,1,3),sameMidEar));
  Theorem earParts = logic_and_left(cuts), earCover = topology_equal_chain(logic_and_right(earParts),logic_eq_symmetry(earKeeps[0]));
  Symbol e0 = stitch_orbit(s,2,1), e1 = stitch_orbit(s,2,3);
  Theorem oldBound[] = {stitch_bound(s,o1,o0,true,oldCover),stitch_bound(s,o1,o0,false,oldCover)};
  Theorem earBound[] = {stitch_bound(s,e1,e0,true,earCover),stitch_bound(s,e1,e0,false,earCover)};
  Theorem oldKeeps[2], crossOld[2][2], crossEar[2][2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol oldPart = i ? o1 : o0, earPart = i ? e1 : e0;
    for (unsigned j = 0; j < 2; ++j) {
      crossOld[i][j] = stitch_avoid(s,x[1+2*j],oldPart,old,oldBound[i],offOld[j]);
      crossEar[i][j] = stitch_avoid(s,x[2*j],earPart,ear,earBound[i],offEar[j]);
    }
    oldKeeps[i] = stitch_keep(s,1,1,3,2*i,crossOld[i][0],crossOld[i][1]);
    for (unsigned j = 0; j < 2; ++j)
      crossOld[i][j] = stitch_nonmember_eq(x[1+2*j],crossOld[i][j],oldKeeps[i]);
  }
  Symbol oldB = stitch_orbit(s,2,0);
  Theorem bOutsideB = stitch_disjoint_member(o1,o0,x[2],logic_and_left(oldParts),stitch_self(s,1,2));
  bOutsideB = stitch_nonmember_eq(x[2],bOutsideB,oldKeeps[0]);
  Theorem revOld = fol_rewrite(logic_and_left(oldParts),set_disjoint_symmetric(o1,o0));
  Theorem aOutsideA = stitch_disjoint_member(o0,o1,x[0],revOld,stitch_self(s,1,0));
  aOutsideA = stitch_nonmember_eq(x[0],aOutsideA,oldKeeps[1]);
  Theorem alphaOutsideForward = stitch_disjoint_member(e0,e1,x[1],fol_rewrite(logic_and_left(earParts),set_disjoint_symmetric(e1,e0)),stitch_self(s,2,1));
  Theorem betaOutsideBackward = stitch_disjoint_member(e1,e0,x[3],logic_and_left(earParts),stitch_self(s,2,3));
  Theorem firstJoin = stitch_merge(s,2,0,3,crossEar[1][0]);
  Theorem oldAStays = stitch_keep(s,2,0,3,2,aOutsideA,crossOld[1][1]);
  Theorem revStays = stitch_keep(s,2,0,3,1,crossEar[0][0],betaOutsideBackward);
  Theorem lastJoin = stitch_merge(s,3,2,1,stitch_nonmember_eq(x[2],crossEar[0][1],revStays));
  Theorem bAvoid = stitch_no_union(x[2],oldB,e1,bOutsideB,crossEar[1][1]);
  Theorem alphaAvoid = stitch_no_union(x[1],oldB,e1,crossOld[0][0],alphaOutsideForward);
  Theorem moved[] = {stitch_nonmember_eq(x[2],bAvoid,logic_eq_symmetry(firstJoin)),
                     stitch_nonmember_eq(x[1],alphaAvoid,logic_eq_symmetry(firstJoin))};
  Theorem firstStays = stitch_keep(s,3,2,1,0,moved[0],moved[1]);
  Theorem firstTrace = topology_guarded_argument(sets.Union2,logic_eq_symmetry(oldKeeps[0]),e1,false);
  Theorem finalOld = topology_equal_chain(logic_eq_symmetry(oldAStays),logic_eq_symmetry(oldKeeps[1]));
  Theorem secondTrace = fol_object_congruence(logic_eq_congruence(boolean.Pair,finalOld,logic_eq_symmetry(revStays)),
      set_union2(fst(context.Bvar0),snd(context.Bvar0)));
  answer[0] = topology_equal_chain(stitch_orbit_agrees(s,0),topology_equal_chain(logic_eq_symmetry(firstStays),
      topology_equal_chain(firstJoin,firstTrace)));
  answer[1] = topology_equal_chain(stitch_orbit_agrees(s,2),topology_equal_chain(lastJoin,secondTrace));
}

static Theorem four_cut_stitch_orbits(void) {
  DefinitionState *s = topology_state;
  const char *topology[] = {"four-cut-stitch-permutations","permutation-cut-segments"};
  const char *finitary[] = {"orbit-self","orbit-disjoint-or-equal","permutation-swap-unaffected", "permutation-swap-merged-orbit",
    "permutation-closed-carrier","orbit-closed-agreement"};
  for (unsigned i = 0; i < sizeof topology / sizeof *topology; ++i)
    require_topology_theorem(s,jordan_challenge(topology[i]));
  for (unsigned i = 0; i < sizeof finitary / sizeof *finitary; ++i)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(finitary[i]));
  FolFold uniform[12];
  topology_uniform_scopes(uniform);
  FolOperator operators[] = {{require_permutation_on(s),0,2},{require_graph_apply(s),0,2},
    {require_permutation_successor_swap(s),0,2},{require_finite(s),0,1},{require_finite_orbit(s),0,2},{require_closed_under(s),0,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  Symbol challenge = definition_require(s,&jordan_challenge("four-cut-stitch-orbits")->recipe);
  ThmBody law = topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Symbol g = law.x, d = fst(X), p = fst(snd(X)), final = snd(snd(snd(X)));
  Theorem input = logic_assume(g), four = logic_and_left(input), types = logic_and_right(input);
  Theorem data = logic_and_right(logic_and_right(four)), typed = logic_and_right(types);
  StitchOrbits v = {.cuts={.carrier=d,.cut={fst(Y),fst(snd(Y)),fst(snd(snd(Y))),snd(snd(snd(Y)))}},
                    .physical=final,.guard=g,.actualPerm=logic_and_left(typed),.finite=logic_and_left(types)};
  v.p[0] = p;
  v.perm[0] = logic_and_left(four);
  stitch_unpack_points(&v.cuts,logic_and_left(data),logic_and_right(data));
  Theorem exists = topology_implication("four-cut-stitch-permutations",X,Y,four);
  Symbol w = fol_witness(get_thm(exists)->y,true);
  Symbol stages[] = {fst(w),fst(snd(w)),fst(snd(snd(w))),snd(snd(snd(w)))};
  Theorem given = fol_exists_eliminate(exists), tail = logic_and_right(given);
  Theorem perms = logic_and_left(given), changes = logic_and_left(tail);
  v.rows = logic_and_right(tail);
  for (unsigned i = 0; i < 4; ++i) {
    v.p[i+1] = stages[i];
    v.perm[i+1] = i == 3 ? perms : logic_and_left(perms);
    v.changes[i] = i == 3 ? changes : logic_and_left(changes);
    if (i < 3) {
      perms = logic_and_right(perms);
      changes = logic_and_right(changes);
    }
  }
  Theorem orbits[2];
  stitched_faces(&v,logic_and_right(typed),orbits);
  Theorem output = conjoin(v.perm[1],conjoin(v.perm[2],conjoin(v.changes[0],v.changes[1])));
  Theorem result = fol_exists_intro(law.y,pair(v.p[1],v.p[2]),conjoin(output,conjoin(orbits[0],orbits[1])));
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  topology_uniform_end(uniform);
  return result;
}
