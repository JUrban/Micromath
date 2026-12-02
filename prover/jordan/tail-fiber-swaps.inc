typedef struct {
  Symbol d, block[2], p[3], cut[2][2], tail[2], guard;
  Theorem finite, perms[3], cross, disjoint, inBlock[2][2], typed[2][2], apart[2], rows[2], moves[2], tags[2], tagApart;
} TailSwaps;

static Symbol tail_fiber_body(Symbol tail) {
  return eq_value(fst(context.Bvar0),ctx_lift(tail));
}

static Symbol tail_fiber(Symbol domain, Symbol tail) {
  return set_select(domain,tail_fiber_body(tail));
}

static Theorem tail_membership(Symbol domain, Symbol tail, Symbol dart) {
  Symbol body = tail_fiber_body(tail);
  Theorem chosen = fol_evaluate(dart,body);
  return topology_chain(set_select_membership(dart,domain,body),
      proof_congruence(boolean.And,proof_refl(set_in(dart,domain)),chosen));
}

static Theorem tail_in(Symbol domain, Symbol tail, Symbol d, Theorem contains, Theorem tag) {
  Theorem formula = tail_membership(domain,tail,d);
  return fol_rewrite_reverse(topology_matched(conjoin(contains,tag),get_thm(formula)->f),formula);
}

static Theorem tail_block_at(const TailSwaps *v, unsigned s, Symbol x, Theorem member) {
  Theorem atPoint = fol_all_eliminate(logic_weaken(get_thm(member)->x,v->rows[s]),x);
  return fol_apply_bounded(atPoint,member,NULL);
}

static Theorem tail_join_member(const TailSwaps *v, unsigned k, Symbol q, Theorem m) {
  Symbol g = get_thm(m)->x;
  Theorem bound = logic_from_truth(g,proof_equation(set_union_inclusion(v->block[0],v->block[1],k != 0)));
  return topology_subset_member(q,v->block[k],v->d,bound,m);
}

static Theorem tail_change_guard(const TailSwaps *v, unsigned stage, Symbol g) {
  Theorem typed = conjoin(v->finite,conjoin(v->perms[stage],v->perms[stage+1]));
  Theorem ends = conjoin(v->typed[stage][0],conjoin(v->typed[stage][1],v->apart[stage]));
  return logic_weaken(g,conjoin(typed,conjoin(ends,v->moves[stage])));
}

static Theorem tail_step_law(const TailSwaps *v, const char *name, unsigned stage, Symbol data, Theorem facts) {
  return cut_finitary(name,pair(v->d,pair(v->p[stage],v->p[stage+1])),data,facts);
}

static Theorem tail_swap_keep(const TailSwaps *v, unsigned stage, Symbol x, Theorem member, Theorem first, Theorem second) {
  Symbol g = get_thm(member)->x, a = v->cut[stage][0], b = v->cut[stage][1], orbit = face_orbit(v->d,v->p[stage],x);
  Symbol guards = neg(term(boolean.Or,set_in(a,orbit),set_in(b,orbit)));
  Theorem neither = fol_rewrite_reverse(conjoin(first,second),bool_not_or(set_in(a,orbit),set_in(b,orbit)));
  Theorem forward = tail_step_law(v,"permutation-swap-unaffected",stage,pair(pair(a,b),x),
                                   conjoin(tail_change_guard(v,stage,g),member));
  return guarded_apply(logic_and_left(forward),topology_matched(neither,guards));
}

static Theorem tail_not_in(Symbol domain, Symbol tag, Symbol x, Theorem unequal) {
  Symbol g = get_thm(unequal)->x, test = set_in(x,tail_fiber(domain,tag)), h = both(g,test);
  Theorem facts = fol_rewrite(logic_and_right(logic_assume(h)),tail_membership(domain,tag,x));
  Theorem exact = topology_matched(logic_and_right(facts),eq_value(fst(x),tag));
  Theorem no = topology_matched(logic_weaken(h,unequal),neg(get_thm(exact)->y));
  return topology_negate_after_contradiction(logic_contradiction(exact,no,boolean.False));
}

static Theorem tail_nonmember(const TailSwaps *v, unsigned swap, unsigned side, Symbol root, Symbol domain,
                               Theorem oldEq, Theorem offTag) {
  Symbol x = v->cut[swap][side], tag = fst(root);
  Theorem absent = tail_not_in(domain,tag,x,offTag);
  return stitch_nonmember_eq(x,absent,logic_eq_symmetry(oldEq));
}

static Theorem tail_tag_transport(const TailSwaps *v, unsigned s, unsigned k, Theorem apart) {
  Symbol g = get_thm(apart)->x, point = v->cut[s][k];
  if (!k)
    return apart;
  Theorem eq = logic_weaken(g,v->tags[s]);
  Symbol target = topology_application(get_thm(apart)->y,boolean.Not).x;
  Symbol other = topology_application(target,equality_axioms.Eq).y;
  Theorem change = fol_object_congruence(eq,neg(eq_value(context.Bvar0,ctx_lift(other))));
  return topology_matched(rewrite(apart,change),neg(eq_value(fst(point),other)));
}

static Theorem tail_cover_union(const TailSwaps *v, Symbol tail, Symbol g) {
  Symbol target = tail_fiber(v->d,tail), fiber[] = {tail_fiber(v->block[0],tail),tail_fiber(v->block[1],tail)};
  Symbol joined = set_union2(fiber[0],fiber[1]);
  Theorem sub[2];
  for (unsigned side = 0; side < 2; ++side) {
    Symbol source = side ? target : joined, dest = side ? joined : target;
    Symbol x = set_subset_witness(source,dest), h = both(g,set_in(x,source));
    Theorem input = logic_and_right(logic_assume(h));
    Theorem branches[2], choices, tag = 0;
    if (side) {
      Theorem typed = fol_rewrite(input,tail_membership(v->d,tail,x));
      tag = logic_and_right(typed);
      choices = fol_rewrite(logic_and_left(typed),set_union2_membership(x,v->block[0],v->block[1]));
    } else {
      choices = fol_rewrite(input,set_union2_membership(x,fiber[0],fiber[1]));
    }
    for (unsigned k = 0; k < 2; ++k) {
      Symbol set = side ? v->block[k] : fiber[k], j = both(h,set_in(x,set));
      Theorem given = logic_and_right(logic_assume(j));
      if (side) {
        Theorem first = tail_in(v->block[k],tail,x,given,logic_weaken(j,tag));
        Theorem disj = logic_or_intro(first,set_in(x,fiber[1-k]),k != 0);
        branches[k] = fol_rewrite_reverse(disj,set_union2_membership(x,fiber[0],fiber[1]));
      } else {
        Theorem at = fol_rewrite(given,tail_membership(v->block[k],tail,x));
        branches[k] = tail_in(v->d,tail,x,tail_join_member(v,k,x,logic_and_left(at)),logic_and_right(at));
      }
    }
    sub[side] = set_subset_intro(source,dest,logic_curry(logic_or_cases(choices,branches[0],branches[1])));
  }
  return fol_rewrite(conjoin(sub[0],sub[1]),set_extensionality(joined,target));
}

static Theorem tail_port_not_equal(const TailSwaps *v, unsigned k, Theorem a, Theorem b) {
  Symbol left = v->cut[k][0], right = v->cut[k][1], h = both(v->guard,eq_value(left,right));
  Theorem apart = stitch_disjoint_member(v->block[0],v->block[1],left,v->disjoint,a);
  Theorem equality = logic_eq_symmetry(logic_and_right(logic_assume(h)));
  Theorem same = rewrite(logic_weaken(h,b),topology_guarded_argument(sets.In,equality,v->block[1],false));
  Theorem contradiction = logic_contradiction(same,topology_matched(logic_weaken(h,apart),neg(get_thm(same)->y)),boolean.False);
  return topology_negate_after_contradiction(contradiction);
}

static Theorem tail_merge_at(const TailSwaps *v, unsigned stage, Theorem aEq, Theorem bEq) {
  Symbol g = v->guard, a = v->cut[stage][0], b = v->cut[stage][1], t = fst(a);
  Symbol cover = face_orbit(v->d,v->p[stage],b), old = face_orbit(v->d,v->p[stage],a);
  Symbol h = both(g,eq_value(old,cover));
  Theorem own = cut_finitary("orbit-self",pair(v->d,v->p[stage]),a,logic_weaken(h,v->typed[stage][0]));
  Theorem inside = stitch_member_eq(a,own,logic_and_right(logic_assume(h)));
  inside = stitch_member_eq(a,inside,logic_weaken(h,bEq));
  Theorem typed = fol_rewrite(inside,tail_membership(v->block[1],fst(b),a));
  Symbol other = v->block[1];
  Theorem original = stitch_member_eq(a,own,logic_weaken(h,aEq));
  Theorem left = fol_rewrite(original,tail_membership(v->block[0],t,a));
  Theorem no = stitch_disjoint_member(v->block[0],other,a,logic_weaken(h,v->disjoint),logic_and_left(left));
  Theorem inequality = topology_negate_after_contradiction(logic_contradiction(logic_and_left(typed),no,boolean.False));
  Theorem merged = tail_step_law(v,"permutation-swap-merged-orbit",stage,pair(a,b),
      conjoin(tail_change_guard(v,stage,g),inequality));
  Theorem shift = fol_object_congruence(logic_eq_symmetry(v->tags[stage]),tail_fiber(ctx_lift(other),context.Bvar0));
  Theorem second = topology_equal_chain(bEq,shift);
  Theorem fiber = fol_object_congruence(logic_eq_congruence(boolean.Pair,aEq,second),set_union2(fst(context.Bvar0),snd(context.Bvar0)));
  return topology_equal_chain(merged,topology_equal_chain(fiber,tail_cover_union(v,t,g)));
}

static Theorem tail_known_port(const TailSwaps *v, unsigned at) {
  Symbol root = v->cut[at][0];
  Theorem original[2];
  for (unsigned k = 0; k < 2; ++k)
    original[k] = tail_block_at(v,k,v->cut[at][k],v->inBlock[at][k]);
  Symbol first = v->tail[0], second = v->tail[1];
  if (!at) {
    Theorem merged = tail_merge_at(v,0,original[0],original[1]);
    Theorem flip = fol_rewrite(v->tagApart,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(first,second)));
    Theorem apart[2];
    for (unsigned k = 0; k < 2; ++k)
      apart[k] = tail_nonmember(v,1,k,root,v->d,merged,tail_tag_transport(v,1,k,flip));
    Theorem stable = tail_swap_keep(v,1,root,v->typed[0][0],apart[0],apart[1]);
    return topology_equal_chain(logic_eq_symmetry(stable),merged);
  }
  for (unsigned k = 0; k < 2; ++k) {
    Symbol point = v->cut[1][k];
    Theorem apart = v->tagApart;
    if (k) {
      Theorem eq = v->tags[1];
      apart = rewrite(apart,fol_object_congruence(eq,neg(eq_value(ctx_lift(first),context.Bvar0))));
    }
    Theorem absent[2];
    for (unsigned j = 0; j < 2; ++j)
      absent[j] = tail_nonmember(v,0,j,point,v->block[k],original[k],tail_tag_transport(v,0,j,apart));
    Theorem stable = tail_swap_keep(v,0,point,v->typed[1][k],absent[0],absent[1]);
    original[k] = topology_equal_chain(logic_eq_symmetry(stable),original[k]);
  }
  return tail_merge_at(v,1,original[0],original[1]);
}

static Theorem tail_outside_full(const TailSwaps *v, unsigned block, Symbol x, Theorem inBlock,
                                 const Theorem *absent, unsigned count) {
  Symbol g = get_thm(inBlock)->x, d = v->d, tag = fst(x), smaller = v->block[block];
  Symbol large = tail_fiber(d,tag), small = tail_fiber(smaller,tag);
  Symbol y = set_subset_witness(small,large), h = both(g,set_in(y,small));
  Theorem fields = fol_rewrite(logic_and_right(logic_assume(h)),tail_membership(smaller,tag,y));
  Theorem live = tail_join_member(v,block,y,logic_and_left(fields));
  Theorem upper = tail_in(d,tag,y,live,logic_and_right(fields));
  upper = set_subset_intro(small,large,logic_curry(upper));
  y = set_subset_witness(large,small);
  h = both(g,set_in(y,large));
  Theorem data = fol_rewrite(logic_and_right(logic_assume(h)),tail_membership(d,tag,y));
  Theorem disj = fol_rewrite(logic_and_left(data),set_union2_membership(y,v->block[0],v->block[1]));
  Symbol same = both(h,set_in(y,smaller)), other = both(h,set_in(y,v->block[1-block]));
  Theorem genuine = tail_in(smaller,tag,y,logic_and_right(logic_assume(same)),logic_weaken(same,logic_and_right(data)));
  Theorem first = logic_weaken(other,inBlock), second = logic_and_right(logic_assume(other));
  Theorem mates = block ? conjoin(second,first) : conjoin(first,second);
  Symbol pairOfDarts = block ? pair(y,x) : pair(x,y);
  Theorem statement = fol_all_eliminate(logic_weaken(other,v->cross),pairOfDarts);
  Theorem requirement = fol_apply_bounded(statement,mates,NULL);
  Theorem sameTag = logic_weaken(other,logic_and_right(data));
  Theorem caught = guarded_apply(requirement,block ? sameTag : logic_eq_symmetry(sameTag));
  Symbol firstTag = eq_value(tag,v->tail[0]), secondTag = count == 2 ? eq_value(tag,v->tail[1]) : 0;
  Symbol test = count == 2 ? term(boolean.Or,firstTag,secondTag) : firstTag;
  if (block) {
    Symbol b = context.Bvar0;
    Symbol match = eq_value(b,ctx_lift(v->tail[0]));
    Symbol body = count == 2 ? term(boolean.Or,match,eq_value(b,ctx_lift(v->tail[1]))) : match;
    caught = rewrite(caught,fol_object_congruence(sameTag,body));
  }
  caught = topology_matched(caught,test);
  Theorem denied = logic_weaken(other,absent[0]);
  if (count == 2)
    denied = fol_rewrite_reverse(conjoin(denied,logic_weaken(other,absent[1])),bool_not_or(firstTag,secondTag));
  Theorem contradict = logic_contradiction(caught,topology_matched(denied,neg(test)),set_in(y,small));
  Theorem back = block ? logic_or_cases(disj,contradict,genuine) : logic_or_cases(disj,genuine,contradict);
  Theorem lower = set_subset_intro(large,small,logic_curry(back));
  return fol_rewrite(conjoin(upper,lower),set_extensionality(small,large));
}

static Theorem tail_unchanged_root(const TailSwaps *v, unsigned block, Symbol x, Theorem root, Theorem whole,
                                   const Theorem *no, unsigned count) {
  Symbol t = fst(x);
  Theorem exact = tail_block_at(v,block,x,root), current = exact;
  for (unsigned j = 0; j < count; ++j) {
    Theorem apart = fol_rewrite(no[j],proof_diagonal_congruence(boolean.Not,eq_symmetric_values(t,v->tail[j])));
    Theorem fromA = tail_nonmember(v,j,0,x,v->block[block],current,apart);
    Theorem fromB = tail_nonmember(v,j,1,x,v->block[block],current,tail_tag_transport(v,j,1,apart));
    Theorem keep = tail_swap_keep(v,j,x,whole,fromA,fromB);
    current = topology_equal_chain(logic_eq_symmetry(keep),current);
  }
  Theorem full = tail_outside_full(v,block,x,root,no,count);
  return topology_equal_chain(current,full);
}

static Theorem tail_from_port(const TailSwaps *v, unsigned j, unsigned last, Symbol x, Theorem member, Theorem relation, Theorem port) {
  Symbol g = get_thm(member)->x, d = v->d, tag = v->tail[j], root = v->cut[j][0], args = pair(d,v->p[last]);
  Theorem known = logic_weaken(g,port), fields = tail_in(d,tag,x,member,relation);
  Theorem inOrbit = stitch_member_eq(x,fields,logic_eq_symmetry(known));
  Theorem guard = conjoin(logic_weaken(g,v->finite),conjoin(logic_weaken(g,v->perms[last]),inOrbit));
  Theorem selected = cut_finitary("orbit-equal",args,pair(root,x),guard);
  Theorem sameFiber = fol_object_congruence(logic_eq_symmetry(relation),tail_fiber(ctx_lift(d),context.Bvar0));
  return topology_equal_chain(logic_eq_symmetry(selected),topology_equal_chain(known,sameFiber));
}

static Theorem tail_all_orbits(const TailSwaps *v, Symbol all, const Theorem ports[2]) {
  Symbol g = v->guard, x = fol_witness(all,false), t = fst(x), a = eq_value(t,v->tail[0]), b = eq_value(t,v->tail[1]);
  ThmBody shape = topology_application(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,shape.x), first = both(h,a), later = both(h,neg(a));
  Symbol second = both(later,b), ordinary = both(later,neg(b));
  Theorem member = topology_matched(logic_and_right(logic_assume(h)),set_in(x,v->d));
  Theorem chooseA = tail_from_port(v,0,2,x,logic_weaken(first,member),logic_and_right(logic_assume(first)),ports[0]);
  Theorem chooseB = tail_from_port(v,1,2,x,logic_weaken(second,member),logic_and_right(logic_assume(second)),ports[1]);
  Symbol claim = eq_value(face_orbit(v->d,v->p[2],x),tail_fiber(v->d,t));
  chooseA = topology_matched(chooseA,claim);
  chooseB = topology_matched(chooseB,claim);
  Theorem byBlock = fol_rewrite(logic_weaken(ordinary,member),set_union2_membership(x,v->block[0],v->block[1]));
  Theorem cases[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol guard = both(ordinary,set_in(x,v->block[k]));
    Theorem typed = logic_and_right(logic_assume(guard));
    Theorem absent[] = {logic_extract(guard,neg(a)),logic_extract(guard,neg(b))};
    cases[k] = topology_matched(tail_unchanged_root(v,k,x,typed,logic_weaken(guard,member),absent,2),claim);
  }
  Theorem other = logic_or_cases(byBlock,cases[0],cases[1]);
  Theorem alternative = logic_or_cases(logic_from_truth(later,proof_symm(bool_or_complement(b))),chooseB,other);
  Theorem exhaustive = logic_or_cases(logic_from_truth(h,proof_symm(bool_or_complement(a))),chooseA,alternative);
  return fol_all_intro(all,logic_curry(topology_matched(exhaustive,shape.y)));
}

static Theorem two_tail_fiber_swaps(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"permutation-swap-unaffected","permutation-swap-merged-orbit","orbit-self","orbit-equal"};
  for (unsigned i = 0; i < sizeof names / sizeof *names; ++i)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(names[i]));
  FolFold uniform[12];
  topology_uniform_scopes(uniform);
  FolOperator operators[] = {{require_permutation_on(s),0,2},{require_graph_apply(s),0,2},{require_finite(s),0,1},
    {require_finite_orbit(s),0,2},{require_permutation_successor_swap(s),0,2},{sets.Disjoint,0,2}};
  FolFold folds[sizeof operators / sizeof *operators];
  fol_operators_begin(folds,sizeof operators / sizeof *operators,operators);
  Symbol challenge = definition_require(s,&jordan_challenge("two-tail-fiber-swaps")->recipe);
  ThmBody law = topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Symbol g = law.x, l = fst(fst(X)), r = snd(fst(X)), p = snd(X), a = fst(Y), b = snd(Y);
  TailSwaps v = {.d=set_union2(l,r),.block={l,r},.p={fst(p),fst(snd(p)),snd(snd(p))},
                 .cut={{fst(a),snd(a)},{fst(b),snd(b)}},.tail={fst(fst(a)),fst(fst(b))},.guard=g};
  Theorem given = logic_assume(g), types = logic_and_left(given), data = logic_and_right(given);
  v.finite = logic_and_left(types);
  Theorem perms = logic_and_right(types);
  v.perms[0] = logic_and_left(perms);
  v.perms[1] = logic_and_left(logic_and_right(perms));
  v.perms[2] = logic_and_right(logic_and_right(perms));
  Theorem moves = logic_and_left(data), props = logic_and_right(data), blocks = logic_and_left(props);
  v.moves[0] = logic_and_left(moves);
  v.moves[1] = logic_and_right(moves);
  v.disjoint = logic_and_left(blocks);
  Theorem members = logic_and_right(blocks), pairOfMembers[] = {logic_and_left(members),logic_and_right(members)};
  for (unsigned j = 0; j < 2; ++j) {
    v.inBlock[j][0] = logic_and_left(pairOfMembers[j]);
    v.inBlock[j][1] = logic_and_right(pairOfMembers[j]);
    v.apart[j] = tail_port_not_equal(&v,j,v.inBlock[j][0],v.inBlock[j][1]);
    for (unsigned k = 0; k < 2; ++k)
      v.typed[j][k] = tail_join_member(&v,k,v.cut[j][k],v.inBlock[j][k]);
  }
  Theorem tail = logic_and_right(props), tags = logic_and_left(tail), despite = logic_and_right(tail);
  v.tags[0] = logic_and_left(tags);
  v.tags[1] = logic_and_left(logic_and_right(tags));
  v.tagApart = logic_and_right(logic_and_right(tags));
  v.cross = logic_and_left(despite);
  Theorem rows = logic_and_right(despite);
  v.rows[0] = logic_and_left(rows);
  v.rows[1] = logic_and_right(rows);
  Theorem ports[] = {tail_known_port(&v,0),tail_known_port(&v,1)};
  Theorem result = tail_all_orbits(&v,law.y,ports);
  fol_operators_end(folds,sizeof operators / sizeof *operators);
  topology_uniform_end(uniform);
  return result;
}

static Theorem single_tail_fiber_swap(void) {
  DefinitionState *s = topology_state;
  const char *names[] = {"permutation-swap-unaffected","permutation-swap-merged-orbit","orbit-self","orbit-equal"};
  for (unsigned j = 0; j < sizeof names / sizeof *names; ++j)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(names[j]));
  FolOperator operators[] = {{require_permutation_on(s),0,2},{require_graph_apply(s),0,2},{require_finite(s),0,1},
    {require_finite_orbit(s),0,2},{require_permutation_successor_swap(s),0,2},{sets.Disjoint,0,2},{require_select(s),2,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  Symbol challenge = definition_require(s,&jordan_challenge("single-tail-fiber-swap")->recipe);
  ThmBody law = topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Symbol g = law.x, l = fst(fst(X)), r = snd(fst(X)), p = snd(X), a = fst(Y), b = snd(Y), tag = fst(a);
  TailSwaps v = {.d=set_union2(l,r),.block={l,r},.p={fst(p),snd(p)},.cut={{a,b}},.tail={tag},.guard=g};
  Theorem input = logic_assume(g), types = logic_and_left(input), change = logic_and_right(input);
  v.finite = logic_and_left(types);
  v.perms[0] = logic_and_left(logic_and_right(types));
  v.perms[1] = logic_and_right(logic_and_right(types));
  v.moves[0] = logic_and_left(change);
  Theorem local = logic_and_right(change), block = logic_and_left(local), rows = logic_and_right(local);
  v.disjoint = logic_and_left(block);
  v.tags[0] = logic_and_left(rows);
  Theorem fibers = logic_and_right(rows);
  v.cross = logic_and_left(fibers);
  v.inBlock[0][0] = logic_and_left(logic_and_right(block));
  v.inBlock[0][1] = logic_and_right(logic_and_right(block));
  v.apart[0] = tail_port_not_equal(&v,0,v.inBlock[0][0],v.inBlock[0][1]);
  Theorem atCuts[2];
  for (unsigned j = 0; j < 2; ++j) {
    v.rows[j] = j ? logic_and_right(logic_and_right(fibers)) : logic_and_left(logic_and_right(fibers));
    v.typed[0][j] = tail_join_member(&v,j,v.cut[0][j],v.inBlock[0][j]);
    atCuts[j] = tail_block_at(&v,j,v.cut[0][j],v.inBlock[0][j]);
  }
  Theorem merged = tail_merge_at(&v,0,atCuts[0],atCuts[1]);
  Symbol all = law.y, x = fol_witness(all,false), on = eq_value(fst(x),tag);
  ThmBody shape = topology_application(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,shape.x), first = both(h,on), rest = both(h,neg(on));
  Theorem member = topology_matched(logic_and_right(logic_assume(h)),set_in(x,v.d));
  Theorem port = tail_from_port(&v,0,1,x,logic_weaken(first,member),logic_and_right(logic_assume(first)),merged);
  Theorem byBlock = fol_rewrite(logic_weaken(rest,member),set_union2_membership(x,l,r)), cases[2];
  for (unsigned j = 0; j < 2; ++j) {
    Symbol k = both(rest,set_in(x,v.block[j]));
    Theorem absent[] = {logic_extract(k,neg(on))};
    cases[j] = topology_matched(tail_unchanged_root(&v,j,x,logic_and_right(logic_assume(k)),
        logic_weaken(k,member),absent,1),shape.y);
  }
  Theorem other = logic_or_cases(byBlock,cases[0],cases[1]);
  Theorem row = logic_or_cases(logic_from_truth(h,proof_symm(bool_or_complement(on))),topology_matched(port,shape.y),other);
  Theorem result = fol_all_intro(all,logic_curry(row));
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  return result;
}
