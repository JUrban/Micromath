/* The chain invariant carries connectivity and exteriority together. The
 * accumulated left family is allowed to be empty, including at k=0. */
static Symbol chain_union(Symbol n, Symbol f) {
  return term(require_finite_family_union(topology_state), n, f);
}
static Theorem chain_union_step(Symbol n, Symbol f) {
  Symbol sn = unary(require_successor(topology_state), n);
  Theorem def =
      topology_opened(require_finite_family_union(topology_state), sn, f);
  ThmBody iu = topology_application(get_thm(def)->f, sets.Iunion);
  Theorem t = topology_chain(
      def,
      proof_congruence(sets.Iunion,
                       topology_opened(require_successor(topology_state), n, n),
                       proof_refl(iu.y)));
  t = topology_chain(t, set_iunion_insert(n, iu.y, n));
  t = topology_chain(
      t,
      proof_congruence(sets.Union2,
                       proof_symm(topology_opened(
                           require_finite_family_union(topology_state), n, f)),
                       fol_value(n, iu.y)));
  return t;
}
static Theorem chain_union_zero(Symbol f) {
  Theorem def = topology_opened(require_finite_family_union(topology_state),
                                boolean.False, f);
  ThmBody iu = topology_application(get_thm(def)->f, sets.Iunion);
  return topology_chain(def, set_iunion_empty(iu.y));
}
static Symbol chain_invariant(Symbol k, Symbol data) {
  return term(require_grid_chain_state(topology_state), k, data);
}
static Theorem chain_state_label(Symbol domain, Symbol body, Symbol k,
                                 Symbol data, Theorem bound) {
  Symbol g = get_thm(bound)->x, state = chain_invariant(k, data);
  Theorem value = topology_finite_label_value(domain, body, k, bound);
  value = ear_match(
      value,
      eq_value(term(require_graph_apply(topology_state),
                    term(require_function_graph(topology_state), domain, body),
                    k),
               state));
  value = logic_eq_congruence(conditional.RoundBool, value, value);
  Theorem rounded = topology_chain(ite_round_definition(state),
                                   proof_symm(logic_proposition(state)));
  return topology_equal_chain(value, topology_exact_under(g, rounded));
}
static Theorem chain_family_at(Symbol f, Symbol k, Symbol G, Theorem each,
                               Theorem bound) {
  (void)f;
  (void)G;
  return fol_apply_bounded(fol_all_eliminate(each, k), bound, NULL);
}
/* Disjointness of a union from a non-neighbour uses membership elimination
 * twice, not enumeration of its edges or indices. */
static Theorem chain_prefix_disjoint(Symbol n, Symbol f, Symbol k, Symbol G,
                                     Theorem nn, Theorem kn, Theorem kInN,
                                     Theorem separated) {
  Symbol g = get_thm(kn)->x, next = require_natural_successor(topology_state),
         nk = unary(next, k),
         R = term(require_graph_apply(topology_state), f, nk),
         L = chain_union(k, f), sl = set_bigunion(L), sr = set_bigunion(R),
         domain = unary(require_successor(topology_state), n);
  Theorem def = set_disjoint_definition(sl, sr);
  Symbol all = get_thm(def)->f, z = fol_witness(all, false);
  ThmBody at = topology_application(
      get_thm(fol_evaluate(z, fol_body(all, false)))->f, boolean.Impl);
  Symbol h = term(boolean.And, g, at.x);
  Theorem inUnion =
      fol_rewrite(ear_match(logic_and_right(logic_assume(h)), set_in(z, sl)),
                  set_bigunion_membership(z, L));
  Symbol edge = fol_witness(get_thm(inUnion)->y, true);
  Theorem parts = fol_exists_eliminate(inUnion), edgeIn = logic_and_left(parts),
          onEdge = logic_and_right(parts),
          ud = topology_opened(require_finite_family_union(topology_state), k,
                               f);
  ThmBody iu = topology_application(get_thm(ud)->f, sets.Iunion);
  Theorem exists = fol_rewrite(
      fol_rewrite(edgeIn, proof_congruence(sets.In, proof_refl(edge), ud)),
      set_iunion_membership(edge, iu.x, iu.y));
  Symbol i = fol_witness(get_thm(exists)->y, true);
  Theorem witness = fol_exists_eliminate(exists), ik = logic_and_left(witness),
          ei = logic_and_right(witness);
  Symbol fi = term(require_graph_apply(topology_state), f, i);
  ei = ear_match(ei, set_in(edge, fi));
  Theorem zi = ear_into_support(z, edge, fi, onEdge, ei),
          ni = topology_walk_set_apply(
              "nat-member", k, i,
              bool_implications_conjoin(logic_weaken(h, kn), ik)),
          oi = ear_ordinal(i, ni), ok = ear_ordinal(k, logic_weaken(h, kn)),
          on = ear_ordinal(n, logic_weaken(h, nn)),
          tn = logic_and_left(fol_rewrite(
              on, topology_opened(require_ordinal(topology_state), n, n))),
          inN = set_theory_transitive_member(
              n, k, i,
              fol_rewrite(tn, set_definition(sets.IsTransitiveSet, n, n)),
              logic_weaken(h, kInN), ik),
          ib = topology_walk_successor_member(
              n, i, logic_weaken(h, nn),
              logic_or_intro(inN, eq_value(i, n), false)),
          oldBound, newBound;
  topology_finite_index_bounds(n, k, logic_weaken(h, nn), logic_weaken(h, kInN),
                               &oldBound, &newBound);
  ib = ear_rewrite(
      ib, topology_guarded_argument(
              sets.In, topology_walk_next_as_successor(n, logic_weaken(h, nn)),
              i, true));
  Theorem comparison =
              topology_walk_set_apply("ordinal-successor-comparison", i, k,
                                      bool_implications_conjoin(oi, ok)),
          gap = ear_rewrite(ik, logic_eq_symmetry(comparison)),
          niFixed = topology_walk_next_as_successor(i, ni),
          nkFixed = topology_walk_next_as_successor(k, logic_weaken(h, kn));
  gap = ear_rewrite(
      gap, logic_eq_symmetry(logic_eq_congruence(sets.In, niFixed, nkFixed)));
  Theorem apart = fol_apply_bounded(
              fol_all_eliminate(logic_weaken(h, separated),
                                term(boolean.Pair, i, nk)),
              bool_implications_conjoin(
                  ib, bool_implications_conjoin(newBound, gap)),
              NULL),
          absent = set_disjoint_member(
              set_bigunion(fi), sr, z,
              ear_match(apart, set_disjoint(set_bigunion(fi), sr)), zi),
          result = fol_rewrite_reverse(
              fol_all_intro(all, logic_curry(ear_match(absent, at.y))), def);
  (void)domain;
  (void)G;
  return result;
}
PROFILE_STATIC_PROOF(grid_chain_nontrapping, (void), ()) {
  const char *deps[] = {"grid-three-family-nontrapping",
                        "grid-two-connected-shared-edge",
                        "finite-predicate-chain",
                        "edge-set-support-union",
                        "plane-complement-antitone",
                        "path-component-monotone",
                        "bounded-subset"};
  for (unsigned i = 0; i < sizeof(deps) / sizeof(*deps); ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  const char *setsDeps[] = {"nat-member", "ordinal-zero-order",
                            "ordinal-successor-comparison",
                            "successor-membership"};
  for (unsigned i = 0; i < 4; ++i)
    require_set_theory_theorem(topology_state,
                               set_theory_challenge(setsDeps[i]));
  (void)set_iunion_insert(X, Y, X);
  (void)set_iunion_empty(X);
  (void)fun_graph_value(topology_state, X, Y, X);
  SurroundScopes scopes;
  surround_scopes(&scopes);
  FolFold walkAlias;
  fol_unfold_begin(&walkAlias, require_walk_start(topology_state));
  FolFold folds[3];
  FolOperator ops[] = {{require_finite_family_union(topology_state), 0, 2},
                       {require_grid_chain_state(topology_state), 0, 2},
                       {require_function_graph(topology_state), 2, 2}};
  fol_operators_begin(folds, 3, ops);
  ThmBody law = conn_law("grid-chain-nontrapping");
  Symbol g = law.x, n = unary(boolean.P0, X), f = unary(boolean.P1, X),
         G = unary(boolean.P0, Y), p = unary(boolean.P1, Y),
         succ = require_successor(topology_state),
         next = require_natural_successor(topology_state),
         apply = require_graph_apply(topology_state), domain = unary(succ, n),
         data = term(boolean.Pair, f, term(boolean.Pair, G, p)),
         body = chain_invariant(context.Bvar0, ctx_lift(data)),
         labels = term(require_function_graph(topology_state), domain, body);
  Theorem rest = logic_assume(g),
          nn = ear_match(logic_and_left(rest),
                         unary(require_natural(topology_state), n));
  rest = logic_and_right(rest);
  Theorem each = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem shared = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem separated = logic_and_left(rest);
  rest = logic_and_right(rest);
  Theorem base = logic_and_left(rest), neighbors = logic_and_right(rest),
          zeroBound = topology_natural_zero_successor(n, nn),
          conn0 = chain_family_at(f, boolean.False, G, each, zeroBound);
  Symbol f0 = term(apply, f, boolean.False),
         U0 = chain_union(unary(succ, boolean.False), f),
         outside0 =
             unary(require_plane_complement(topology_state), set_bigunion(f0));
  Theorem initialExt[2];
  Symbol zeroTest = eq_value(n, boolean.False);
  for (unsigned isNonzero = 0; isNonzero < 2; ++isNonzero) {
    Symbol h = term(boolean.And, g,
                    isNonzero ? unary(boolean.Not, zeroTest) : zeroTest);
    if (!isNonzero)
      initialExt[0] = fol_apply_bounded(logic_weaken(h, base),
                                        logic_and_right(logic_assume(h)), NULL);
    else {
      Theorem ordinal = ear_ordinal(n, logic_weaken(h, nn)),
              order =
                  topology_walk_set_apply("ordinal-zero-order", n, n, ordinal),
              inN = ear_rewrite(logic_and_right(logic_assume(h)),
                                logic_eq_symmetry(order)),
              pairExt = fol_apply_bounded(
                  fol_all_eliminate(logic_weaken(h, neighbors), boolean.False),
                  inN, NULL);
      Symbol f1 = term(apply, f, unary(next, boolean.False)),
             pair = set_union2(f0, f1);
      pairExt = topology_matched(
          pairExt,
          term(boolean.And,
               set_in(p, unary(require_plane_complement(topology_state),
                               set_bigunion(pair))),
               unary(boolean.Not,
                     unary(require_plane_bounded(topology_state),
                           term(require_path_component(topology_state), p,
                                unary(require_plane_complement(topology_state),
                                      set_bigunion(pair)))))));
      Theorem sub = logic_from_truth(h, union_inclusion(f0, f1, false)),
              off = chain_outside_subset(p, f0, pair, sub,
                                         logic_and_left(pairExt)),
              unbounded =
                  surround_unbounded(p, set_bigunion(f0), set_bigunion(pair),
                                     prune_support_subset(f0, pair, sub),
                                     logic_and_right(pairExt));
      initialExt[1] = bool_implications_conjoin(off, unbounded);
    }
    initialExt[isNonzero] = topology_matched(
        initialExt[isNonzero],
        term(boolean.And, set_in(p, outside0),
             unary(boolean.Not,
                   unary(require_plane_bounded(topology_state),
                         term(require_path_component(topology_state), p,
                              outside0)))));
  }
  Theorem ext0 = logic_or_cases(
              logic_from_truth(g, proof_symm(bool_or_complement(zeroTest))),
              initialExt[0], initialExt[1]),
          u0 = topology_chain(chain_union_step(boolean.False, f),
                              proof_congruence(sets.Union2, chain_union_zero(f),
                                               proof_refl(f0)));
  u0 = topology_chain(u0, set_union_empty(f0));
  Theorem invariant0 = bool_implications_conjoin(conn0, ext0);
  Symbol invariantBody = term(
      boolean.And,
      term(require_grid_two_connected(topology_state), context.Bvar0,
           ctx_lift(G)),
      term(boolean.And,
           set_in(ctx_lift(p), unary(require_plane_complement(topology_state),
                                     set_bigunion(context.Bvar0))),
           unary(boolean.Not,
                 unary(require_plane_bounded(topology_state),
                       term(require_path_component(topology_state), ctx_lift(p),
                            unary(require_plane_complement(topology_state),
                                  set_bigunion(context.Bvar0)))))));
  invariant0 = ear_rewrite(
      invariant0, fol_object_congruence(topology_exact_under(g, proof_symm(u0)),
                                        invariantBody));
  invariant0 = fol_rewrite_reverse(
      invariant0, topology_opened(require_grid_chain_state(topology_state),
                                  boolean.False, data));
  Theorem label0 =
      chain_state_label(domain, body, boolean.False, data, zeroBound);
  Theorem start = ear_rewrite(invariant0, logic_eq_symmetry(label0));
  Symbol chainChallenge = definition_require(
      topology_state, &jordan_challenge("finite-predicate-chain")->recipe);
  ThmBody chainLaw = topology_application(
              get_thm(topology_opened(chainChallenge, n, labels))->f,
              boolean.Impl),
          tail = topology_application(chainLaw.x, boolean.And),
          last = topology_application(tail.y, boolean.And);
  Symbol all = last.y, k = fol_witness(all, false);
  ThmBody step = topology_application(
              get_thm(fol_evaluate(k, fol_body(all, false)))->f, boolean.Impl),
          ih = topology_application(step.y, boolean.Impl);
  Symbol h = term(boolean.And, g, step.x), local = term(boolean.And, h, ih.x),
         nk = unary(next, k), sk = unary(succ, k), L = chain_union(k, f),
         B = term(apply, f, k), R = term(apply, f, nk),
         old = chain_union(sk, f), now = chain_union(unary(succ, nk), f),
         joined = set_union2(old, R), whole = set_union2(L, set_union2(B, R));
  Theorem inN = ear_match(logic_weaken(local, logic_and_right(logic_assume(h))),
                          set_in(k, n)),
          kn = topology_walk_set_apply(
              "nat-member", n, k,
              bool_implications_conjoin(logic_weaken(local, nn), inN)),
          kb, nb;
  topology_finite_index_bounds(n, k, logic_weaken(local, nn), inN, &kb, &nb);
  Theorem label = chain_state_label(domain, body, k, data, kb),
          previous = ear_rewrite(
              fol_rewrite_reverse(logic_and_right(logic_assume(local)),
                                  ite_round_definition(term(apply, labels, k))),
              label),
          opened = fol_rewrite(
              previous, topology_opened(
                            require_grid_chain_state(topology_state), k, data)),
          connOld = logic_and_left(opened), extOld = logic_and_right(opened),
          connB = chain_family_at(f, k, G, logic_weaken(local, each), kb),
          connR = chain_family_at(f, nk, G, logic_weaken(local, each), nb),
          sharedBR = fol_apply_bounded(
              fol_all_eliminate(logic_weaken(local, shared), k), inN, NULL),
          pairExt = fol_apply_bounded(
              fol_all_eliminate(logic_weaken(local, neighbors), k), inN, NULL),
          oldEq = topology_exact_under(local, chain_union_step(k, f));
  /* The shared B--R edge also belongs to the prefix--R intersection. */
  Symbol meet = set_intersect2(B, R), e = set_nonempty_witness(meet);
  Theorem em = bool_implication_transitive(
              ear_match(sharedBR,
                        unary(boolean.Not, eq_value(meet, boolean.False))),
              set_nonempty_member(meet)),
          both = fol_rewrite(em, set_intersection_membership(e, B, R)),
          bOld =
              ear_rewrite(logic_from_truth(local, union_inclusion(L, B, true)),
                          topology_guarded_argument(
                              sets.Subset, logic_eq_symmetry(oldEq), B, true)),
          eOld = topology_subset_member(e, B, old, bOld, logic_and_left(both)),
          eMeet = fol_rewrite_reverse(
              bool_implications_conjoin(eOld, logic_and_right(both)),
              set_intersection_membership(e, old, R)),
          sharedOld = set_member_nonempty(set_intersect2(old, R), e, eMeet),
          connNew = topology_implication(
              "grid-two-connected-shared-edge", term(boolean.Pair, old, R), G,
              bool_implications_conjoin(
                  bool_implications_conjoin(connOld, connR), sharedOld));
  Theorem wholeEq = topology_guarded_argument(sets.Union2, oldEq, R, false);
  wholeEq = topology_equal_chain(
      wholeEq,
      topology_exact_under(local, set_lattice_associative(true, L, B, R)));
  connNew = ear_rewrite(connNew, topology_guarded_argument(
                                     require_grid_two_connected(topology_state),
                                     wholeEq, G, false));
  Theorem oldExterior = ear_rewrite(
              extOld,
              fol_object_congruence(
                  oldEq, topology_application(invariantBody, boolean.And).y)),
          disjoint =
              chain_prefix_disjoint(n, f, k, G, logic_weaken(local, nn), kn,
                                    inN, logic_weaken(local, separated)),
          extNew = topology_implication(
              "grid-three-family-nontrapping",
              term(boolean.Pair, L, term(boolean.Pair, B, R)),
              term(boolean.Pair, G, p),
              bool_implications_conjoin(
                  connNew,
                  bool_implications_conjoin(
                      connB, bool_implications_conjoin(
                                 disjoint, bool_implications_conjoin(
                                               oldExterior, pairExt)))));
  Theorem newEq = topology_exact_under(local, chain_union_step(nk, f)),
          nextEq = topology_walk_next_as_successor(k, kn);
  newEq = topology_equal_chain(
      newEq,
      topology_guarded_argument(
          sets.Union2,
          topology_guarded_argument(require_finite_family_union(topology_state),
                                    nextEq, f, false),
          R, false));
  newEq = topology_equal_chain(newEq, wholeEq);
  Theorem invariant = ear_rewrite(
      bool_implications_conjoin(connNew, extNew),
      fol_object_congruence(logic_eq_symmetry(newEq), invariantBody));
  invariant = fol_rewrite_reverse(
      invariant,
      topology_opened(require_grid_chain_state(topology_state), nk, data));
  Theorem nextLabel = chain_state_label(domain, body, nk, data, nb),
          advance = ear_rewrite(invariant, logic_eq_symmetry(nextLabel)),
          steps = fol_all_intro(
              all, logic_curry(logic_curry(
                       ear_match(fol_rewrite(advance, ite_round_definition(term(
                                                          apply, labels, nk))),
                                 ih.y))));
  Theorem end = topology_implication(
              "finite-predicate-chain", n, labels,
              bool_implications_conjoin(
                  nn, bool_implications_conjoin(start, steps))),
          endBound = topology_ordinal_self_successor_member(n, g),
          endLabel = chain_state_label(domain, body, n, data, endBound);
  end = ear_rewrite(end, endLabel);
  Theorem finalState = fol_rewrite(
              end, topology_opened(require_grid_chain_state(topology_state), n,
                                   data)),
          result = logic_and_right(finalState);
  Theorem totalDef = topology_exact_under(
      g,
      topology_opened(require_finite_family_union(topology_state), domain, f));
  result = ear_rewrite(
      result,
      fol_object_congruence(
          totalDef, topology_application(invariantBody, boolean.And).y));
  result = ear_match(result, law.y);
  (void)U0;
  (void)outside0;
  (void)now;
  (void)joined;
  (void)whole;
  fol_operators_end(folds, 3);
  fol_fold_end(&walkAlias);
  surround_end(&scopes);
  return result;
}

static Symbol chain_connected_state(Symbol k,Symbol f,Symbol grid) {
  return term(require_grid_two_connected(topology_state),chain_union(unary(require_successor(topology_state),k),f),grid);
}
static Theorem chain_connected_label(Symbol domain,Symbol body,Symbol k,Symbol f,Symbol grid,Theorem member) {
  Symbol state=chain_connected_state(k,f,grid);
  Theorem value=topology_finite_label_value(domain,body,k,member);
  value=logic_eq_congruence(conditional.RoundBool,value,value);
  Theorem rounded=topology_chain(ite_round_definition(state),proof_symm(logic_proposition(state)));
  return topology_equal_chain(value,topology_exact_under(get_thm(member)->x,rounded));
}
static Theorem grid_chain_connected(void) {
  const char *deps[]={"grid-two-connected-shared-edge","finite-predicate-chain"};
  for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *setdeps[]={"nat-member","ordinal-successor-comparison","successor-membership"};
  for(unsigned i=0;i<3;++i)require_set_theory_theorem(topology_state,set_theory_challenge(setdeps[i]));
  (void)set_iunion_insert(X,Y,X);(void)set_iunion_empty(X);(void)fun_graph_value(topology_state,X,Y,X);
  ConnScopes scopes;conn_scopes(&scopes);FolFold folds[5];
  FolOperator ops[]={{require_finite_family_union(topology_state),0,2},{require_function_graph(topology_state),2,2},{require_successor(topology_state),0,1},{require_intersection(topology_state),0,2},{sets.Union2,0,2}};fol_operators_begin(folds,5,ops);
  ThmBody law=conn_law("grid-chain-connected");Symbol g=law.x,n=boolean.P0,f=boolean.P1,G=Y,conn=require_grid_two_connected(topology_state),succ=require_successor(topology_state),next=require_natural_successor(topology_state),apply=require_graph_apply(topology_state),domain=unary(succ,n);
  Theorem given=logic_assume(g),nn=logic_and_left(given),each=logic_and_left(logic_and_right(given)),shared=logic_and_right(logic_and_right(given));
  Symbol body=chain_connected_state(context.Bvar0,ctx_lift(f),ctx_lift(G)),labels=term(require_function_graph(topology_state),domain,body),f0=term(apply,f,boolean.False);
  Theorem zeroBound=topology_natural_zero_successor(n,nn),initial=chain_family_at(f,boolean.False,G,each,zeroBound);
  Theorem zeroEq=topology_chain(chain_union_step(boolean.False,f),proof_congruence(sets.Union2,chain_union_zero(f),proof_refl(f0)));
  zeroEq=topology_chain(zeroEq,set_union_empty(f0));
  initial=fol_rewrite_reverse(initial,proof_congruence(conn,zeroEq,proof_refl(G)));
  Theorem label=chain_connected_label(domain,body,boolean.False,f,G,zeroBound);
  Theorem start=fol_eq_rewrite_bounded(initial,logic_eq_symmetry(label),NULL);
  Symbol c=definition_require(topology_state,&jordan_challenge("finite-predicate-chain")->recipe);
  ThmBody chainLaw=topology_application(get_thm(topology_opened(c,n,labels))->f,boolean.Impl);
  Symbol all=topology_application(topology_application(chainLaw.x,boolean.And).y,boolean.And).y,k=fol_witness(all,false);
  ThmBody step=topology_application(get_thm(fol_evaluate(k,fol_body(all,false)))->f,boolean.Impl),ih=topology_application(step.y,boolean.Impl);
  Symbol h=term(boolean.And,g,step.x),local=term(boolean.And,h,ih.x),nk=unary(next,k),old=chain_union(unary(succ,k),f),L=chain_union(k,f),B=term(apply,f,k),R=term(apply,f,nk);
  Theorem inN=topology_matched(logic_extract(local,step.x),set_in(k,n)),kn=topology_walk_set_apply("nat-member",n,k,bool_implications_conjoin(logic_weaken(local,nn),inN)),kb,nb;
  topology_finite_index_bounds(n,k,logic_weaken(local,nn),inN,&kb,&nb);
  label=chain_connected_label(domain,body,k,f,G,kb);
  Theorem previous=fol_eq_rewrite_bounded(fol_rewrite_reverse(logic_and_right(logic_assume(local)),ite_round_definition(term(apply,labels,k))),label,NULL);
  Theorem right=chain_family_at(f,nk,G,logic_weaken(local,each),nb);
  Theorem sharedBR=fol_apply_bounded(fol_all_eliminate(logic_weaken(local,shared),k),inN,NULL);
  Symbol meet=set_intersect2(B,R),e=set_nonempty_witness(meet);
  Theorem em=bool_implication_transitive(topology_matched(sharedBR,unary(boolean.Not,eq_value(meet,boolean.False))),set_nonempty_member(meet));
  Theorem both=fol_rewrite(em,set_intersection_membership(e,B,R));
  Theorem subset=fol_rewrite_reverse(logic_from_truth(local,union_inclusion(L,B,true)),proof_congruence(sets.Subset,proof_refl(B),chain_union_step(k,f)));
  Theorem inOld=topology_subset_member(e,B,old,subset,logic_and_left(both));
  Theorem inMeet=fol_rewrite_reverse(bool_implications_conjoin(inOld,logic_and_right(both)),set_intersection_membership(e,old,R));
  Theorem overlap=set_member_nonempty(set_intersect2(old,R),e,inMeet);
  Theorem joined=topology_implication("grid-two-connected-shared-edge",term(boolean.Pair,old,R),G,bool_implications_conjoin(bool_implications_conjoin(previous,right),overlap));
  Theorem newEq=topology_exact_under(local,chain_union_step(nk,f));
  newEq=topology_equal_chain(newEq,topology_guarded_argument(sets.Union2,topology_guarded_argument(require_finite_family_union(topology_state),topology_walk_next_as_successor(k,kn),f,false),R,false));
  Theorem state=fol_eq_rewrite_bounded(joined,topology_guarded_argument(conn,logic_eq_symmetry(newEq),G,false),NULL);
  Theorem nextLabel=chain_connected_label(domain,body,nk,f,G,nb),advance=fol_eq_rewrite_bounded(state,logic_eq_symmetry(nextLabel),NULL);
  advance=fol_rewrite(advance,ite_round_definition(term(apply,labels,nk)));
  Theorem steps=fol_all_intro(all,logic_curry(logic_curry(topology_matched(advance,ih.y))));
  Theorem end=topology_implication("finite-predicate-chain",n,labels,bool_implications_conjoin(nn,bool_implications_conjoin(start,steps)));
  label=chain_connected_label(domain,body,n,f,G,topology_ordinal_self_successor_member(n,g));
  Theorem result=fol_eq_rewrite_bounded(end,label,NULL);
  result=topology_matched(result,law.y);
  fol_operators_end(folds,5);conn_end(&scopes);return result;
}
