typedef struct {
  Symbol fixed, original, edges, active, stateOp;
  Theorem finite, embedded, contained, twoConnected, activeSimple, edgeFinite;
} EarBlock;

static Symbol block_candidate(const EarBlock *b, Symbol witness, bool nested) {
  Symbol edges = nested ? ctx_lift(b->edges) : b->edges;
  Symbol fixed = nested ? ctx_lift(b->fixed) : b->fixed;
  Symbol kept = fst(witness);
  return both(set_subset(kept,edges),both(neg(eq_value(kept,boolean.False)),
      term(b->stateOp,pair(fixed,kept),snd(witness))));
}

static Theorem block_state(const EarBlock *b, Symbol kept, Symbol state, Theorem contents) {
  Theorem definition = topology_opened(b->stateOp,pair(b->fixed,kept),state);
  return fol_rewrite_reverse(topology_matched(contents,get_thm(definition)->f),definition);
}

static Theorem block_start(const EarBlock *b, Symbol predicate, Theorem originalSimple) {
  Symbol g = get_thm(originalSimple)->x;
  Theorem find = topology_implication("drawn-two-connected-cycle-ear",b->active,b->active,
      conjoin(b->activeSimple,b->twoConnected));
  Symbol cycle = fol_witness(get_thm(find)->y,true), edge = fst(cycle), path = snd(cycle);
  Symbol singleton = set_singleton(edge), word = unary(require_drawn_path_edges(topology_state),path);
  Symbol kept = set_union2(singleton,word);
  Theorem props = fol_exists_eliminate(find);
  Theorem lift = topology_implication("drawn-ear-supergraph",pair(b->original,b->edges),pair(singleton,path),
      conjoin(originalSimple,conjoin(b->contained,logic_and_right(props))));
  Theorem inBlock = logic_and_left(props);
  Theorem original = sub_at(edge,b->edges,snd(b->original),b->contained,inBlock);
  Theorem found = topology_implication("drawn-cycle-face-state",b->fixed,cycle,
      conjoin(b->finite,conjoin(b->embedded,conjoin(original,logic_and_left(lift)))));
  Symbol state = fol_witness(get_thm(found)->y,true);
  Theorem contents = fol_exists_eliminate(found);
  Theorem singleBound = apply(inBlock,set_singleton_subset_member(edge,b->edges));
  Theorem bounds = apply(conjoin(singleBound,logic_and_right(lift)),set_union_subset(singleton,word,b->edges));
  Theorem own = fol_rewrite_reverse(eq_under(g,edge),set_singleton_membership(edge,edge));
  Theorem fits = fol_rewrite_reverse(logic_or_intro(own,set_in(edge,word),false),set_union2_membership(edge,singleton,word));
  Theorem nonempty = set_member_nonempty(kept,edge,fits);
  Symbol witness = pair(kept,state);
  Theorem facts = conjoin(bounds,conjoin(nonempty,block_state(b,kept,state,contents)));
  return fol_exists_intro(quant_exists(predicate),witness,topology_matched(facts,block_candidate(b,witness,false)));
}

static Symbol block_face_family(Symbol state) {
  DefinitionState *s = topology_state;
  Symbol map = fst(state);
  return term(require_orbit_family(s),fst(map),snd(snd(snd(map))));
}

static Theorem block_count_after(Symbol kept, Symbol added, Symbol old, Symbol next, Symbol path,
                                 Theorem before, Theorem counts, Theorem pathProof, Symbol graph) {
  DefinitionState *s = topology_state;
  DrawnPath p = path_index_view(pair(graph,path),pathProof);
  Symbol g = get_thm(counts)->x, n = p.n, last = step_index(n), one = boolean.True, two = sets.Two;
  Symbol nc = require_nat_cardinality(s), add = require_integer_add(s), enlarged = set_union2(kept,added);
  Symbol oldFaces = block_face_family(old), newFaces = block_face_family(next);
  Symbol v = unary(nc,set_bigunion(kept)), e = unary(nc,kept), f = unary(nc,oldFaces), k = context.Bvar0;
  Symbol afterV = unary(nc,set_bigunion(enlarged)), afterE = unary(nc,enlarged), afterF = unary(nc,newFaces);
  Theorem edgeAndFace = logic_and_right(counts);
  Theorem naturalF = logic_from_truth(g,topology_cardinal_truth("nat-cardinality-natural",oldFaces,oldFaces));
  Theorem face = topology_equal_chain(logic_and_right(edgeAndFace),arithmetic_natural_successor_add(s,naturalF));
  Theorem vert = topology_equal_chain(logic_and_left(counts),logic_eq_symmetry(ear_int_add_natural(v,n,p.natural)));
  Theorem nth = topology_walk_next_as_successor(n,p.natural);
  Theorem lastNat = rewrite(p.indexNatural,fol_predicate_congruence(logic_eq_symmetry(nth),unary(require_natural(s),k)));
  Theorem edge = topology_equal_chain(logic_and_left(edgeAndFace),logic_eq_symmetry(ear_int_add_natural(e,last,lastNat)));
  Theorem step = topology_equal_chain(nth,arithmetic_natural_successor_add(s,p.natural));
  Theorem first = fol_object_congruence(logic_eq_congruence(boolean.Pair,vert,face),term(add,fst(k),snd(k)));
  Symbol sum = term(add,term(add,v,n),term(add,f,one)), grouped = term(add,term(add,v,f),term(add,n,one));
  Theorem regroup = topology_exact_under(g,integer_additive_equation(s,sum,grouped));
  Theorem useLast = topology_guarded_argument(add,logic_eq_symmetry(step),term(add,v,f),true);
  Theorem useEuler = topology_guarded_argument(add,before,last,false);
  Symbol start = term(add,term(add,e,two),last), end = term(add,term(add,e,last),two);
  Theorem commute = topology_exact_under(g,integer_additive_equation(s,start,end));
  Theorem after = topology_guarded_argument(add,logic_eq_symmetry(edge),two,false);
  Theorem result = topology_equal_chain(first,topology_equal_chain(regroup,topology_equal_chain(useLast,useEuler)));
  result = topology_equal_chain(result,topology_equal_chain(commute,after));
  return topology_matched(result,eq_value(term(add,afterV,afterF),term(add,afterE,two)));
}

static Theorem block_added_edge(const DrawnPath *p, Symbol path, Symbol *edge) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(p->natural)->x, zero = boolean.False;
  Theorem opening = topology_opened(require_drawn_path_edges(s),path,path);
  Symbol body = topology_application(get_thm(opening)->f,sets.Image).y;
  *edge = set_upair(at(p->seq,zero),at(p->seq,step_index(zero)));
  Theorem index = topology_natural_zero_successor(p->n,p->natural);
  Theorem membership = set_image_membership(*edge,p->indices,body);
  Theorem witness = fol_exists_intro(get_thm(membership)->f,zero,conjoin(index,eq_under(g,*edge)));
  Theorem inImage = fol_rewrite_reverse(witness,membership);
  return fol_rewrite_reverse(inImage,proof_congruence(sets.In,proof_refl(*edge),opening));
}

static Theorem block_remainder_decreases(const EarBlock *b, Symbol kept, Symbol added, Symbol edge,
                                         Theorem addedMember, Theorem within, Theorem apart) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(apart)->x, joined = set_union2(kept,added), r = b->edges;
  Symbol old = set_difference(r,kept), newer = set_difference(r,joined);
  Symbol x = set_subset_witness(newer,old), h = both(g,set_in(x,newer));
  Theorem member = fol_rewrite(logic_and_right(logic_assume(h)),set_difference_membership(x,r,joined));
  Symbol q = both(h,set_in(x,kept));
  Theorem inJoin = fol_rewrite_reverse(logic_or_intro(logic_and_right(logic_assume(q)),set_in(x,added),false),
      set_union2_membership(x,kept,added));
  Theorem away = topology_negate_after_contradiction(refute(inJoin,logic_weaken(q,logic_and_right(member))));
  Theorem oldMember = fol_rewrite_reverse(conjoin(logic_and_left(member),away),set_difference_membership(x,r,kept));
  Theorem bound = set_subset_intro(newer,old,logic_curry(oldMember));
  Theorem inR = sub_at(edge,added,r,within,addedMember);
  Theorem disjoint = fol_rewrite(apart,set_disjoint_symmetric(kept,added));
  Theorem fresh = dir_no_point(added,kept,edge,disjoint,addedMember);
  Theorem oldPoint = fol_rewrite_reverse(conjoin(inR,fresh),set_difference_membership(edge,r,kept));
  h = both(g,eq_value(newer,old));
  Theorem onNew = replace_set(edge,logic_weaken(h,oldPoint),logic_eq_symmetry(logic_and_right(logic_assume(h))));
  Theorem offJoin = logic_and_right(fol_rewrite(onNew,set_difference_membership(edge,r,joined)));
  Theorem onJoin = fol_rewrite_reverse(logic_or_intro(logic_weaken(h,addedMember),set_in(edge,kept),true),
      set_union2_membership(edge,kept,added));
  Theorem proper = topology_negate_after_contradiction(refute(onJoin,offJoin));
  Theorem remFinite = ear_cardinal("finite-subset",old,r,
      conjoin(logic_weaken(g,b->edgeFinite),logic_from_truth(g,set_difference_subset(r,kept))));
  Theorem newFinite = ear_cardinal("finite-subset",newer,old,conjoin(remFinite,bound));
  Theorem smaller = ear_cardinal("finite-proper-subset-cardinality",newer,old,conjoin(remFinite,conjoin(bound,proper)));
  Theorem oldCount = ear_cardinal("finite-cardinality",old,old,remFinite);
  Theorem newCount = ear_cardinal("finite-cardinality",newer,newer,newFinite);
  Symbol card = require_cardinality(s);
  Theorem oldAlias = topology_guarded_argument(sets.In,logic_eq_symmetry(oldCount),unary(card,newer),true);
  Theorem newAlias = topology_guarded_argument(sets.In,logic_eq_symmetry(newCount),unary(require_nat_cardinality(s),old),false);
  return rewrite(rewrite(smaller,oldAlias),newAlias);
}

static Theorem block_improvement(const EarBlock *b, Symbol witness, Symbol goal, Theorem candidate, Theorem minimal,
                                 Theorem originalSimple, Theorem proper) {
  DefinitionState *s = topology_state;
  Symbol g = get_thm(proper)->x, kept = fst(witness), old = snd(witness), r = b->edges;
  Theorem bound = logic_weaken(g,logic_and_left(candidate)), traits = logic_weaken(g,logic_and_right(candidate));
  Theorem nonempty = logic_and_left(traits), oldState = logic_and_right(traits);
  Theorem find = topology_implication("drawn-ear-exists",b->active,kept,
      conjoin(logic_weaken(g,b->activeSimple),conjoin(logic_weaken(g,b->twoConnected),
          conjoin(bound,conjoin(nonempty,proper)))));
  Symbol path = fol_witness(get_thm(find)->y,true), added = unary(require_drawn_path_edges(s),path);
  Symbol joined = set_union2(kept,added);
  Theorem existing = fol_exists_eliminate(find);
  Theorem lift = topology_implication("drawn-ear-supergraph",pair(b->original,r),pair(kept,path),
      conjoin(logic_weaken(g,originalSimple),conjoin(logic_weaken(g,b->contained),existing)));
  Theorem ear = logic_and_left(lift), use = logic_and_right(lift);
  Theorem original = fol_rewrite(oldState,topology_opened(b->stateOp,pair(b->fixed,kept),old));
  Theorem requirements = conjoin(logic_weaken(g,b->finite),conjoin(logic_weaken(g,b->embedded),
      conjoin(logic_and_left(original),ear)));
  Theorem insertion = topology_implication("drawn-ear-insertion",pair(pair(b->fixed,kept),old),path,requirements);
  Symbol record = fol_witness(get_thm(insertion)->y,true), next = fst(record);
  Theorem output = fol_exists_eliminate(insertion), counts = output;
  for (unsigned j = 0; j < 5; ++j)
    counts = logic_and_right(counts);
  Theorem raw = fol_rewrite(ear,topology_opened(require_drawn_ear(s),pair(b->original,kept),path));
  Theorem pathProof = logic_and_left(raw), disjoint = logic_and_left(logic_and_right(raw));
  Theorem newCount = block_count_after(kept,added,old,next,path,logic_and_right(original),counts,pathProof,b->original);
  Theorem nextInvariant = block_state(b,joined,next,conjoin(logic_and_left(output),newCount));
  Theorem nextBounds = apply(conjoin(bound,use),set_union_subset(kept,added,r));
  DrawnPath p = path_index_view(pair(b->original,path),pathProof);
  Symbol edge;
  Theorem inAdded = block_added_edge(&p,path,&edge);
  Theorem inJoined = fol_rewrite_reverse(logic_or_intro(inAdded,set_in(edge,kept),true),set_union2_membership(edge,kept,added));
  Theorem newNonempty = set_member_nonempty(joined,edge,inJoined);
  Theorem smaller = block_remainder_decreases(b,kept,added,edge,inAdded,use,disjoint);
  Symbol nextWitness = pair(joined,next);
  Theorem nextCandidate = conjoin(nextBounds,conjoin(newNonempty,nextInvariant));
  Theorem denied = guarded_all_at(minimal,nextWitness,nextCandidate);
  return logic_contradiction(smaller,topology_matched(denied,neg(get_thm(smaller)->y)),goal);
}

static Theorem drawn_two_connected_face_state(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"graph-active-edge-subgraph","drawn-two-connected-cycle-ear","drawn-ear-supergraph",
    "drawn-cycle-face-state","drawn-ear-exists","drawn-ear-insertion"};
  const char *cards[] = {"finite-powerset","finite-subset","finite-cardinality","finite-proper-subset-cardinality",
    "nat-cardinality-natural"};
  for (unsigned j = 0; j < sizeof names / sizeof *names; ++j)
    require_topology_theorem(s,jordan_challenge(names[j]));
  for (unsigned j = 0; j < sizeof cards / sizeof *cards; ++j)
    require_cardinal_theorem(s,cardinal_challenge(cards[j]));
  require_set_theory_theorem(s,set_theory_challenge("minimum-value"));
  require_arithmetic_theorem(s,arithmetic_challenge("int-add-natural"));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator operators[] = {{require_finite_graph(s),0,1},{require_simple_graph(s),0,1},{require_graph_edge_on(s),0,2},
    {require_finite(s),0,1},{require_graph_two_connected(s),0,1},{require_drawn_ear(s),0,2},
    {require_drawn_path_edges(s),0,1},{require_drawn_face_walk_state(s),0,2},{require_drawn_euler_face_state(s),0,2},
    {require_orbit_family(s),0,2},{require_nat_cardinality(s),0,1},{require_cardinality(s),0,1},
    {require_integer_add(s),0,2},{require_integer_nat_add(s),0,2},{sets.Image,2,2},{sets.Disjoint,0,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-two-connected-face-state");
  Symbol g = statement.x, graph = fst(X), r = Y, activeVertices = set_bigunion(r), op = require_drawn_euler_face_state(s);
  Theorem input = logic_assume(g), data = logic_and_right(input), scope = logic_and_right(data);
  EarBlock b = {.fixed=X,.original=graph,.edges=r,.active=pair(activeVertices,r),.stateOp=op,
    .finite=logic_and_left(input),.embedded=logic_and_left(data),
    .contained=logic_and_left(scope),.twoConnected=logic_and_right(scope)};
  Theorem raw = fol_rewrite(b.finite,topology_opened(require_finite_graph(s),graph,graph));
  Theorem originalSimple = logic_and_left(raw);
  Theorem typed = topology_implication("graph-active-edge-subgraph",graph,r,conjoin(originalSimple,b.contained));
  b.activeSimple = logic_and_left(typed);
  EarSize finiteBlock = {.graph={.graph=graph,.vertices=fst(graph),.edges=snd(graph),.simple=originalSimple},
    .kept=r,.oldVertices=activeVertices,.retained=b.contained};
  Theorem unused;
  ear_old_finite(&finiteBlock,logic_and_right(raw),&b.edgeFinite,&unused);
  Symbol k = context.Bvar0, predicate = block_candidate(&b,k,true);
  Symbol value = unary(require_nat_cardinality(s),set_difference(ctx_lift(r),fst(k)));
  Theorem seed = block_start(&b,predicate,originalSimple);
  Theorem choice = topology_walk_set_apply("minimum-value",predicate,value,seed);
  Symbol witness = fol_witness(get_thm(choice)->y,true), kept = fst(witness), state = snd(witness);
  Theorem result = fol_exists_eliminate(choice), minimal = logic_and_right(result);
  Theorem candidate = topology_matched(logic_and_left(result),block_candidate(&b,witness,false));
  Symbol same = eq_value(kept,r), yes = both(g,same), no = both(g,neg(same));
  Theorem ready = logic_and_right(logic_and_right(candidate));
  Theorem enlarged = rewrite(logic_weaken(yes,ready),fol_predicate_congruence(logic_and_right(logic_assume(yes)),
      term(op,pair(ctx_lift(X),k),ctx_lift(state))));
  Theorem does = fol_exists_intro(statement.y,state,enlarged);
  Theorem none = block_improvement(&b,witness,statement.y,candidate,minimal,originalSimple,logic_and_right(logic_assume(no)));
  Theorem cases = logic_from_truth(g,proof_symm(bool_or_complement(same)));
  Theorem out = logic_or_cases(cases,does,none);
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  drawn_end(&scopes);
  return out;
}
