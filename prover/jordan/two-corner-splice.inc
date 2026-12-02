typedef struct {
  Symbol carrier, oldFace, newFace, cuts, input;
  Theorem facts, firstMember, secondMember, oldPerm, newPerm, finite;
} FaceExchange;

static Symbol face_orbit(Symbol d, Symbol p, Symbol x) {
  return term(require_finite_orbit(topology_state),pair(d,p),x);
}

static Theorem swap_law(const FaceExchange *t, const char *name, Symbol args, Theorem input) {
  Theorem formula = four_color_finitary_fact(topology_state,name,t->input,args);
  return use_map_law(formula,input);
}

static Theorem guarded_apply(Theorem implication, Theorem input) {
  ThmBody shape = topology_application(get_thm(implication)->y,boolean.Impl);
  return logic_apply(implication,topology_matched(input,shape.x));
}

static FaceExchange face_exchange_view(FiniteMapView before, FiniteMapView after,
                                       Symbol cuts, Theorem members, Theorem swap) {
  Symbol d = before.carrier, p = before.face, q = after.face;
  Theorem typed = conjoin(before.finite,conjoin(before.facePerm,after.facePerm));
  return (FaceExchange){d,p,q,cuts,pair(d,pair(p,q)),conjoin(typed,conjoin(members,swap)),
      logic_and_left(members),logic_and_left(logic_and_right(members)),before.facePerm,after.facePerm,before.finite};
}

static Theorem two_corner_member_of_union(const FaceExchange *first, Symbol dart, Symbol a, Symbol b,
                                          bool second, Theorem source, Theorem merged) {
  Symbol d = first->carrier, p = first->oldFace;
  Symbol A = face_orbit(d,p,a), B = face_orbit(d,p,b);
  Theorem choice = logic_or_intro(source,set_in(dart,second ? A : B),second);
  Theorem member = fol_rewrite_reverse(choice,set_union2_membership(dart,A,B));
  return rewrite(member,topology_guarded_argument(sets.In,logic_eq_symmetry(merged),dart,true));
}

static Theorem two_corner_shared_orbit(const FaceExchange *first, const FaceExchange *second,
                                       Theorem regions, Theorem merged) {
  Symbol a = fst(first->cuts), b = snd(first->cuts), c = fst(second->cuts), h = snd(second->cuts);
  Symbol d = first->carrier, mid = pair(d,first->newFace);
  Theorem onLeft = two_corner_member_of_union(first,c,a,b,false,logic_and_left(regions),merged);
  Theorem onRight = two_corner_member_of_union(first,h,a,b,true,logic_and_left(logic_and_right(regions)),merged);
  Theorem leftLaw = four_color_finitary_fact(topology_state,"orbit-equal",mid,pair(a,c));
  Theorem rightLaw = four_color_finitary_fact(topology_state,"orbit-equal",mid,pair(a,h));
  Theorem left = use_map_law(leftLaw,conjoin(first->finite,conjoin(first->newPerm,onLeft)));
  Theorem right = use_map_law(rightLaw,conjoin(first->finite,conjoin(first->newPerm,onRight)));
  return topology_equal_chain(logic_eq_symmetry(left),right);
}

static Theorem two_corner_untouched(const FaceExchange *first, const FaceExchange *second,
                                    Symbol all, Symbol guard) {
  Symbol dart = fol_witness(all,false), d = first->carrier;
  ThmBody outer = topology_application(get_thm(fol_evaluate(dart,fol_body(all,false)))->f,boolean.Impl);
  ThmBody row = topology_application(outer.y,boolean.Impl);
  Symbol h = both(both(guard,outer.x),row.x);
  Theorem conditions = logic_and_right(logic_assume(h));
  Theorem member = topology_matched(logic_extract(h,outer.x),set_in(dart,d));
  Theorem rule = swap_law(first,"permutation-swap-unaffected",pair(first->cuts,dart),
                          conjoin(logic_weaken(h,first->facts),member));
  Theorem left = guarded_apply(logic_and_left(rule),logic_and_left(conditions));
  rule = swap_law(second,"permutation-swap-unaffected",pair(second->cuts,dart),
                  conjoin(logic_weaken(h,second->facts),member));
  Symbol c = fst(second->cuts), k = snd(second->cuts), key = context.Bvar0;
  Symbol newTest = neg(term(boolean.Or,set_in(ctx_lift(c),key),set_in(ctx_lift(k),key)));
  Theorem stillAvoided = rewrite(logic_and_right(conditions),fol_object_congruence(left,newTest));
  Theorem right = guarded_apply(logic_and_left(rule),stillAvoided);
  Theorem equation = logic_eq_symmetry(topology_equal_chain(left,right));
  return fol_all_intro(all,logic_curry(logic_curry(topology_matched(equation,row.y))));
}

static Theorem two_corner_face_splice(void) {
  DefinitionState *s = topology_state;
  require_topology_theorem(s,jordan_challenge("face-corner-exchange"));
  const char *laws[] = {"permutation-swap-merged-orbit","permutation-swap-orbits",
                        "permutation-swap-count","orbit-equal","permutation-swap-unaffected"};
  for (unsigned i = 0; i < sizeof laws / sizeof *laws; ++i)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(laws[i]));
  FolFold uniform[12];
  topology_uniform_scopes(uniform);
  FolOperator operators[] = {{require_permutation_on(s),0,2},{require_graph_apply(s),0,2},
                             {require_is_finite_map(s),0,1},{require_finite(s),0,1},
                             {require_permutation_successor_swap(s),0,2},{require_finite_orbit(s),0,2},
                             {require_orbit_family(s),0,2},{require_nat_cardinality(s),0,1}};
  FolFold folds[sizeof operators / sizeof *operators];
  fol_operators_begin(folds,sizeof operators / sizeof *operators,operators);
  Symbol challenge = definition_require(s,&jordan_challenge("two-corner-face-splice")->recipe);
  ThmBody law = topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Symbol g = law.x, d = fst(X), e = fst(snd(X));
  Symbol cuts0 = pair(fst(fst(Y)),snd(fst(Y))), cuts1 = pair(fst(snd(Y)),snd(snd(Y)));
  Theorem given = logic_assume(g), origValid = logic_and_left(given), tail = logic_and_right(given);
  Theorem atFirst = logic_and_left(tail), rest = logic_and_right(tail);
  Theorem atSecond = logic_and_left(rest), regionFacts = logic_and_right(rest);
  Theorem firstExists = topology_implication("face-corner-exchange",X,cuts0,conjoin(origValid,atFirst));
  Symbol nf1 = fol_witness(get_thm(firstExists)->y,true);
  Symbol m1 = pair(d,pair(e,pair(fst(nf1),snd(nf1))));
  Theorem first = fol_exists_eliminate(firstExists), m1Valid = logic_and_left(first);
  Theorem secondExists = topology_implication("face-corner-exchange",m1,cuts1,conjoin(m1Valid,atSecond));
  Symbol nf2 = fol_witness(get_thm(secondExists)->y,true);
  Symbol m2 = pair(d,pair(e,pair(fst(nf2),snd(nf2))));
  Theorem second = fol_exists_eliminate(secondExists), m2Valid = logic_and_left(second);
  Theorem firstChanges = logic_and_right(first), secondChanges = logic_and_right(second);
  FiniteMapView m[3] = {finite_map_view(X,origValid),finite_map_view(m1,m1Valid),finite_map_view(m2,m2Valid)};
  FaceExchange before = face_exchange_view(m[0],m[1],cuts0,atFirst,logic_and_left(firstChanges));
  FaceExchange after = face_exchange_view(m[1],m[2],cuts1,atSecond,logic_and_left(secondChanges));
  Theorem distinct = logic_and_right(logic_and_right(regionFacts));
  Theorem merged = swap_law(&before,"permutation-swap-merged-orbit",cuts0,conjoin(before.facts,distinct));
  Theorem same = two_corner_shared_orbit(&before,&after,regionFacts,merged);
  Theorem splitRule = swap_law(&after,"permutation-swap-orbits",cuts1,after.facts);
  Theorem split = guarded_apply(logic_and_left(splitRule),same);
  Theorem count1 = swap_law(&before,"permutation-swap-count",cuts0,before.facts);
  Theorem count2 = swap_law(&after,"permutation-swap-count",cuts1,after.facts);
  Theorem decrease = guarded_apply(logic_and_right(count1),distinct);
  Theorem increase = guarded_apply(logic_and_left(count2),same);
  Theorem count = topology_equal_chain(logic_eq_symmetry(increase),decrease);
  Symbol witness = pair(nf1,nf2), datum = get_thm(fol_evaluate(witness,fol_body(law.y,true)))->f;
  ThmBody out = topology_application(datum,boolean.And);
  Symbol all = out.y;
  for (unsigned i = 0; i < 3; ++i) all = topology_application(all,boolean.And).y;
  Theorem untouched = two_corner_untouched(&before,&after,all,g);
  Theorem assembly = conjoin(m1Valid,conjoin(m2Valid,conjoin(firstChanges,secondChanges)));
  Theorem orbits = conjoin(merged,conjoin(split,conjoin(count,untouched)));
  Theorem result = fol_exists_intro(law.y,witness,topology_matched(conjoin(assembly,orbits),datum));
  fol_operators_end(folds,sizeof operators / sizeof *operators);
  topology_uniform_end(uniform);
  return result;
}
