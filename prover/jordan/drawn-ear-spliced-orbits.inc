typedef struct {
  Symbol map, d, e, n, f;
  Theorem valid, finite, fields[3];
} EarMap;

static EarMap ear_map_view(Symbol map, Theorem proof) {
  Symbol valid = require_is_finite_map(topology_state), d = fst(map), e = fst(snd(map));
  Symbol n = fst(snd(snd(map))), f = snd(snd(snd(map)));
  Theorem details = fol_rewrite(proof,topology_opened(valid,map,map));
  Theorem first = logic_and_right(details), rest = logic_and_right(first);
  return (EarMap){map,d,e,n,f,proof,logic_and_left(details),
                  {logic_and_left(first),logic_and_left(rest),logic_and_left(logic_and_right(rest))}};
}

typedef struct {
  OldFace face;
  PathCarrier path;
  EarMap old, ear, before, mid, after;
  Symbol corner[4], virtualOld, virtualEar, cutOriginal;
  Theorem earRows, steps, turns, earFull, carrier, disjoint, members[4], inBlock[4], distinct[4][4],
          blockRow[2], oldOrbit[2], earOrbit[2], unionOrbits, virtualOldPerm, virtualEarPerm, virtualSwaps[2],
          originalCutPerm, originalCutSwap, facesBefore, untouched, faceCount, joinedFaceCount;
} DrawnSplice;

static Symbol map_orbit(Symbol d, Symbol p, Symbol a) {
  return term(require_finite_orbit(topology_state),pair(d,p),a);
}

static Theorem ear_block_subset(const DrawnSplice *s, unsigned k, Symbol g) {
  return logic_from_truth(g,proof_equation(set_union_inclusion(s->old.d,s->ear.d,k != 0)));
}

static Theorem ear_block_member(const DrawnSplice *s, unsigned k, Symbol dart, Theorem member) {
  Symbol g = get_thm(member)->x, d = k ? s->ear.d : s->old.d;
  return sub_at(dart,d,s->before.d,ear_block_subset(s,k,g),member);
}

static Theorem ear_not_in_block(const DrawnSplice *s, unsigned k, Symbol dart, Theorem member) {
  Symbol g = get_thm(member)->x;
  Theorem no = logic_weaken(g,s->disjoint);
  if (k)
    no = fol_rewrite(no,set_disjoint_symmetric(s->old.d,s->ear.d));
  return dir_no_point(k ? s->ear.d : s->old.d,k ? s->old.d : s->ear.d,dart,no,member);
}

static Theorem ear_cross_distinct(const DrawnSplice *s, unsigned i, unsigned j) {
  Symbol g = get_thm(s->members[i])->x, x = s->corner[i], y = s->corner[j], eq = eq_value(x,y);
  Symbol h = both(g,eq);
  Theorem notThere = ear_not_in_block(s,i%2,x,logic_weaken(h,s->inBlock[i]));
  Symbol dest = i%2 ? s->old.d : s->ear.d;
  Theorem there = rewrite(logic_weaken(h,s->inBlock[j]),topology_guarded_argument(sets.In,
      logic_eq_symmetry(logic_and_right(logic_assume(h))),dest,false));
  return topology_negate_after_contradiction(refute(there,notThere));
}

static Theorem two_path_ends_differ(const PathCarrier *p, Symbol guard) {
  const DrawnPath *w = &p->path;
  Symbol zero = boolean.False, last = step_index(w->n);
  Theorem zeroIn = topology_natural_zero_successor(w->indices,w->indexNatural);
  Theorem lastIn = topology_ordinal_self_successor_member(w->indices,guard);
  Theorem asSet = topology_walk_next_as_successor(w->n,w->natural);
  lastIn = rewrite(lastIn,topology_guarded_argument(sets.In,logic_eq_symmetry(asSet),w->vertices,false));
  Theorem noZero = logic_from_truth(guard,topology_walk_set_truth("successor-nonzero",w->n,w->n));
  Theorem nonzero = rewrite(noZero,fol_object_congruence(logic_eq_symmetry(asSet),neg(eq_value(context.Bvar0,boolean.False))));
  return different_vertices(w,zero,last,zeroIn,lastIn,neg_eq_flip(last,zero,nonzero));
}

static void ear_splice_points(DrawnSplice *s, Symbol dA, Symbol dB, Theorem oldA, Theorem oldB, Theorem ends) {
  const DrawnPath *p = &s->path.path;
  Symbol g = get_thm(oldA)->x, zero = boolean.False, n = p->n;
  s->corner[0] = dA;
  s->corner[1] = directed_path_dart(p->seq,zero,true);
  s->corner[2] = dB;
  s->corner[3] = directed_path_dart(p->seq,n,false);
  Theorem zeroIn = topology_natural_zero_successor(n,p->natural), nIn = topology_ordinal_self_successor_member(n,g);
  s->inBlock[0] = old_face_dart(&s->face,dA,oldA);
  s->inBlock[1] = path_dart_extend_index(&s->path,s->corner[1],zero,true,zeroIn,eq_under(g,s->corner[1]));
  s->inBlock[2] = old_face_dart(&s->face,dB,oldB);
  s->inBlock[3] = path_dart_extend_index(&s->path,s->corner[3],n,false,nIn,eq_under(g,s->corner[3]));
  for (unsigned i = 0; i < 4; ++i)
    s->members[i] = ear_block_member(s,i%2,s->corner[i],s->inBlock[i]);
  Symbol h = both(g,eq_value(dA,dB));
  Theorem eq = fol_object_congruence(logic_and_right(logic_assume(h)),snd(context.Bvar0));
  Theorem head = topology_equal_chain(logic_eq_symmetry(logic_weaken(h,logic_and_left(ends))),
      topology_equal_chain(eq,logic_weaken(h,logic_and_right(ends))));
  s->distinct[0][2] = topology_negate_after_contradiction(refute(head,logic_weaken(h,two_path_ends_differ(&s->path,g))));
  Theorem pieces = topology_implication("drawn-path-direction-supports",s->path.input,s->face.drawing.embedding,s->path.pathProof);
  Theorem apart = logic_and_right(logic_and_left(pieces));
  Symbol forward = path_direction_set(p,false), reverse = path_direction_set(p,true);
  Theorem forwardEnd = path_direction_member(p,s->corner[3],n,false,nIn,eq_under(g,s->corner[3]));
  Theorem reverseEnd = path_direction_member(p,s->corner[1],zero,true,zeroIn,eq_under(g,s->corner[1]));
  h = both(g,eq_value(s->corner[1],s->corner[3]));
  Theorem off = dir_no_point(forward,reverse,s->corner[3],apart,logic_weaken(h,forwardEnd));
  Theorem bothDirs = rewrite(logic_weaken(h,reverseEnd),topology_guarded_argument(sets.In,
      logic_and_right(logic_assume(h)),reverse,false));
  s->distinct[1][3] = topology_negate_after_contradiction(refute(bothDirs,off));
  for (unsigned i = 0; i < 4; ++i) {
    for (unsigned j = i+1; j < 4; ++j) {
      if (i%2 != j%2)
        s->distinct[i][j] = ear_cross_distinct(s,i,j);
      s->distinct[j][i] = neg_eq_flip(s->corner[i],s->corner[j],s->distinct[i][j]);
    }
  }
}

static void ear_attach_maps(DrawnSplice *s, Theorem finite, Theorem earRecord, Theorem cutFacts) {
  DefinitionState *st = topology_state;
  Symbol g = get_thm(finite)->x, path = snd(s->path.input), graph = fst(s->path.input);
  Symbol kept = s->face.kept, verts = s->face.drawing.vertices, oldMap = s->old.map;
  Theorem pathProof = logic_and_left(earRecord), addedApart = logic_and_left(logic_and_right(earRecord));
  Symbol added = unary(require_drawn_path_edges(st),path), de = drawn_dart_set(verts,added);
  s->path = (PathCarrier){pair(graph,path),de,added,verts,path_index_view(pair(graph,path),pathProof),pathProof};
  Theorem contour = topology_implication("drawn-path-contour",graph,path,conjoin(finite,pathProof));
  Symbol witness = fol_witness(get_thm(contour)->y,true), map = pair(de,pair(fst(witness),pair(fst(snd(witness)),snd(snd(witness)))));
  Theorem proof = fol_exists_eliminate(contour), fields = logic_and_right(proof);
  s->ear = ear_map_view(map,logic_and_left(proof));
  s->earRows = logic_and_left(fields);
  Theorem movements = logic_and_right(fields);
  s->steps = logic_and_left(movements);
  s->turns = logic_and_left(logic_and_right(movements));
  s->earFull = logic_and_right(logic_and_right(movements));
  Theorem canonical = logic_from_truth(g,topology_truth("drawn-darts-edge-partition",verts,pair(kept,added)));
  Theorem lifted = logic_and_right(canonical);
  Theorem canonDisjoint = logic_apply(lifted,topology_matched(addedApart,topology_application(get_thm(lifted)->y,boolean.Impl).x));
  Theorem replace = logic_eq_symmetry(s->face.carrier);
  s->disjoint = rewrite(canonDisjoint,topology_guarded_argument(sets.Disjoint,replace,de,false));
  Symbol dl = set_union2(s->old.d,de), e = set_union2(s->old.e,s->ear.e), n = set_union2(s->old.n,s->ear.n), f = set_union2(s->old.f,s->ear.f);
  Symbol unionMap = pair(dl,pair(e,pair(n,f)));
  Theorem change = topology_guarded_argument(sets.Union2,s->face.carrier,de,false);
  s->carrier = topology_equal_chain(change,logic_eq_symmetry(logic_and_left(canonical)));
  Theorem combine = topology_implication("disjoint-finite-map-union",oldMap,map,conjoin(s->old.valid,conjoin(s->ear.valid,s->disjoint)));
  s->before = ear_map_view(unionMap,logic_and_left(combine));
  Theorem values = logic_and_right(combine);
  s->blockRow[0] = logic_and_left(values);
  s->blockRow[1] = logic_and_right(values);
  s->originalCutPerm = logic_and_left(cutFacts);
  s->originalCutSwap = logic_and_right(cutFacts);
}

static void ear_join_maps(DrawnSplice *s, Symbol problem, Symbol chosen, Theorem environment,
                          Theorem faceMember, Theorem cutFacts) {
  DefinitionState *st = topology_state;
  Symbol path = snd(s->path.input), graph = fst(s->path.input);
  Theorem finite = logic_and_left(environment), data = logic_and_right(environment);
  Theorem embed = logic_and_left(data), rest = logic_and_right(data);
  Theorem oldState = logic_and_left(rest), ear = logic_and_right(rest);
  s->face = old_face_view(problem,chosen,embed,oldState,faceMember);
  Symbol oldMap = fst(snd(problem));
  Theorem oldRecord = fol_rewrite(oldState,topology_opened(require_drawn_face_walk_state(st),fst(problem),snd(problem)));
  s->old = ear_map_view(oldMap,logic_and_left(logic_and_right(oldRecord)));
  Symbol givenEar = require_drawn_ear(st), kept = s->face.kept;
  Theorem earRecord = fol_rewrite(ear,topology_opened(givenEar,pair(graph,kept),path));
  ear_attach_maps(s,finite,earRecord,cutFacts);
}

static Theorem ear_orbit_in_junction(const DrawnSplice *s, unsigned k, Symbol dart, Theorem member) {
  Theorem side = k ? logic_and_right(s->unionOrbits) : logic_and_left(s->unionOrbits);
  return guarded_all_at(logic_and_right(side),dart,member);
}

static Theorem ear_enclosing_orbit(const DrawnSplice *s, Symbol dart, Theorem member) {
  const EarMap *ear = &s->ear;
  Symbol g = get_thm(member)->x, root = directed_path_dart(s->path.path.seq,boolean.False,false);
  Theorem inOrbit = replace_set(dart,member,logic_eq_symmetry(logic_weaken(g,s->earFull)));
  Theorem typed = conjoin(logic_weaken(g,ear->finite),conjoin(logic_weaken(g,ear->fields[2]),inOrbit));
  Theorem original = node_named_law("orbit-equal",pair(ear->d,ear->f),pair(root,dart),typed);
  return topology_equal_chain(ear_orbit_in_junction(s,1,dart,member),topology_equal_chain(logic_eq_symmetry(original),logic_weaken(g,s->earFull)));
}

static Theorem ear_joint_orbits(DrawnSplice *s, Theorem onFace[2]) {
  Symbol g = get_thm(s->before.valid)->x;
  Theorem disjoint = s->disjoint;
  Symbol a = pair(s->old.d,s->old.f), b = pair(s->ear.d,s->ear.f);
  Theorem rows = topology_implication("disjoint-permutation-union-orbits",a,b,
                                     conjoin(disjoint,conjoin(s->old.fields[2],s->ear.fields[2])));
  s->unionOrbits = logic_and_left(rows);
  s->joinedFaceCount = logic_and_right(rows);
  for (unsigned i = 0; i < 2; ++i) {
    Symbol old = s->corner[2*i], ear = s->corner[2*i+1];
    Theorem f = old_face_root(&s->face,old,onFace[i]);
    s->oldOrbit[i] = topology_equal_chain(ear_orbit_in_junction(s,0,old,s->inBlock[2*i]),logic_eq_symmetry(f));
    s->earOrbit[i] = ear_enclosing_orbit(s,ear,s->inBlock[2*i+1]);
  }
  Symbol x = s->corner[0], y = s->corner[1], d = s->before.d, f = s->before.f;
  Symbol o = map_orbit(d,f,x), e = map_orbit(d,f,y);
  Symbol h = both(g,eq_value(o,e));
  Theorem reg = topology_equal_chain(logic_eq_symmetry(logic_weaken(h,s->oldOrbit[0])),
      topology_equal_chain(logic_and_right(logic_assume(h)),logic_weaken(h,s->earOrbit[0])));
  Theorem inEar = replace_set(x,logic_weaken(h,onFace[0]),reg);
  Theorem notEar = ear_not_in_block(s,0,x,logic_weaken(h,s->inBlock[0]));
  return topology_negate_after_contradiction(refute(inEar,notEar));
}

static Theorem ear_two_swaps(DrawnSplice *s, Theorem apart, Theorem onFace[2]) {
  Symbol a = s->corner[0], alpha = s->corner[1], b = s->corner[2], beta = s->corner[3];
  Theorem sameOld = topology_equal_chain(s->oldOrbit[0],logic_eq_symmetry(s->oldOrbit[1]));
  Theorem sameEar = topology_equal_chain(s->earOrbit[0],logic_eq_symmetry(s->earOrbit[1]));
  s->facesBefore = conjoin(sameOld,conjoin(sameEar,apart));
  Theorem inOld = replace_set(b,onFace[1],logic_eq_symmetry(s->oldOrbit[0]));
  Theorem inNew = replace_set(beta,s->inBlock[3],logic_eq_symmetry(s->earOrbit[0]));
  Theorem pairs[2];
  for (unsigned k = 0; k < 2; ++k)
    pairs[k] = conjoin(s->members[2*k],conjoin(s->members[2*k+1],s->distinct[2*k][2*k+1]));
  Theorem layout = conjoin(inOld,conjoin(inNew,apart));
  Theorem changes = topology_implication("two-corner-face-splice",s->before.map,pair(pair(a,alpha),pair(b,beta)),
      conjoin(s->before.valid,conjoin(pairs[0],conjoin(pairs[1],layout))));
  Symbol witness = fol_witness(get_thm(changes)->y,true), m = fst(witness), n = snd(witness);
  Symbol base = pair(s->before.d,s->before.e);
  Symbol mid = pair(fst(base),pair(snd(base),pair(fst(m),snd(m))));
  Symbol final = pair(fst(base),pair(snd(base),pair(fst(n),snd(n))));
  Theorem done = fol_exists_eliminate(changes), rows = logic_and_left(done), rest = logic_and_right(rows);
  s->mid = ear_map_view(mid,logic_and_left(rows));
  s->after = ear_map_view(final,logic_and_left(rest));
  Theorem counts = logic_and_right(logic_and_right(logic_and_right(done)));
  s->faceCount = logic_and_left(counts);
  s->untouched = logic_and_right(counts);
  return logic_and_right(rest);
}

static Theorem ear_virtual_cuts(DrawnSplice *s, Theorem swaps) {
  Symbol p = s->before.f, r = s->mid.f, q = s->after.f, d = s->before.d;
  Symbol *x = s->corner, four = pair(x[0],pair(x[1],pair(x[2],x[3])));
  Theorem first = logic_and_left(swaps), second = logic_and_right(swaps);
  Theorem faceMoves = conjoin(logic_and_left(first),logic_and_left(second));
  Theorem members = conjoin(s->members[0],conjoin(s->members[1],conjoin(s->members[2],s->members[3])));
  Theorem distinct = conjoin(s->distinct[0][1],conjoin(s->distinct[0][2],conjoin(s->distinct[0][3],
      conjoin(s->distinct[1][2],conjoin(s->distinct[1][3],s->distinct[2][3])))));
  Theorem known = conjoin(s->before.fields[2],conjoin(faceMoves,conjoin(members,distinct)));
  Theorem outer = conjoin(s->before.finite,conjoin(s->after.fields[2],s->facesBefore));
  Theorem selected = topology_implication("four-cut-stitch-orbits",pair(d,pair(p,pair(r,q))),four,conjoin(known,outer));
  Symbol cut = fol_witness(get_thm(selected)->y,true);
  s->virtualOld = fst(cut);
  s->virtualEar = snd(cut);
  Theorem proof = fol_exists_eliminate(selected), types = logic_and_left(proof), last = logic_and_right(types);
  s->virtualOldPerm = logic_and_left(types);
  s->virtualEarPerm = logic_and_left(last);
  s->virtualSwaps[0] = logic_and_left(logic_and_right(last));
  s->virtualSwaps[1] = logic_and_right(logic_and_right(last));
  return logic_and_right(proof);
}

static Symbol ear_same_steps(Symbol smaller, Symbol before, Symbol after) {
  Symbol b = context.Bvar0;
  return quant_all_implies(set_in(b,ctx_lift(smaller)),eq_value(at(ctx_lift(before),b),at(ctx_lift(after),b)));
}

static Theorem ear_face_values(const DrawnSplice *s, unsigned side, Symbol dart, Theorem member) {
  return logic_and_right(logic_and_right(guarded_all_at(s->blockRow[side],dart,member)));
}

static Theorem ear_outside_cut(const DrawnSplice *s, Symbol dart, unsigned cut, Theorem member) {
  Symbol g = get_thm(member)->x, other = s->corner[cut], h = both(g,eq_value(dart,other));
  Theorem no = ear_not_in_block(s,cut%2,other,logic_weaken(h,s->inBlock[cut]));
  Symbol target = cut%2 ? s->old.d : s->ear.d;
  Theorem inBoth = rewrite(logic_weaken(h,member),topology_guarded_argument(sets.In,logic_and_right(logic_assume(h)),target,false));
  return topology_negate_after_contradiction(refute(inBoth,no));
}

static Theorem ear_rebased_steps(const DrawnSplice *s, unsigned side) {
  Symbol d = side ? s->ear.d : s->old.d, f = side ? s->ear.f : s->old.f;
  Symbol before = s->before.f, q = s->virtualOld, root = s->before.d, g = get_thm(s->before.valid)->x;
  Symbol cuts = pair(s->corner[0],s->corner[2]), all = ear_same_steps(d,side ? q : before,f);
  Symbol dart = fol_witness(all,false);
  ThmBody shape = topology_application(get_thm(fol_evaluate(dart,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,shape.x);
  Theorem typed = topology_matched(logic_and_right(logic_assume(h)),set_in(dart,d));
  Theorem steps = ear_face_values(s,side,dart,typed);
  if (side) {
    Theorem cutInputs = conjoin(s->members[0],conjoin(s->members[2],s->distinct[0][2]));
    Theorem switches = topology_implication("successor-swap-values",pair(root,pair(before,q)),cuts,
        conjoin(s->virtualSwaps[0],cutInputs));
    Theorem others = logic_and_right(logic_and_right(switches));
    Theorem live = ear_block_member(s,side,dart,typed);
    Theorem lookup = guarded_all_at(others,dart,live);
    Theorem off = conjoin(ear_outside_cut(s,dart,0,typed),ear_outside_cut(s,dart,2,typed));
    Theorem preserved = logic_apply(lookup,topology_matched(off,topology_application(get_thm(lookup)->y,boolean.Impl).x));
    steps = topology_equal_chain(preserved,steps);
  }
  return fol_all_intro(all,logic_curry(topology_matched(steps,shape.y)));
}

static Theorem ear_restricted_orbit(const DrawnSplice *s, unsigned side, Symbol x, Theorem point, Theorem rows) {
  DefinitionState *st = topology_state;
  Symbol g = get_thm(point)->x, c = side ? s->ear.d : s->old.d, p = side ? s->ear.f : s->cutOriginal;
  Symbol d = s->before.d, q = s->virtualOld, clo = require_closed_under(st);
  Theorem perm = side ? s->ear.fields[2] : s->originalCutPerm;
  Theorem initial = node_named_law("permutation-closed-carrier",c,p,logic_weaken(g,perm));
  Theorem onBig = node_named_law("permutation-closed-carrier",d,q,logic_weaken(g,s->virtualOldPerm));
  Theorem definition = topology_opened(clo,c,q);
  Symbol all = get_thm(definition)->f, z = fol_witness(all,false);
  ThmBody shape = topology_application(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,shape.x);
  Theorem typed = logic_and_right(logic_assume(h));
  Theorem lookup = guarded_all_at(rows,z,typed), old = fol_rewrite(initial,topology_opened(clo,c,p));
  Theorem inC = guarded_all_at(old,z,typed);
  Theorem updated = rewrite(inC,topology_guarded_argument(sets.In,logic_eq_symmetry(lookup),c,false));
  Theorem small = fol_rewrite_reverse(fol_all_intro(all,logic_curry(topology_matched(updated,shape.y))),definition);
  Theorem guards = conjoin(onBig,conjoin(ear_block_subset(s,side,g),conjoin(small,conjoin(logic_weaken(g,rows),point))));
  return node_named_law("orbit-closed-agreement",pair(pair(d,q),pair(c,p)),x,guards);
}

static Theorem ear_cut_face_agreement(const DrawnSplice *s, Theorem original) {
  Symbol d = s->before.d, f = s->before.f, q = s->virtualOld, a = s->corner[0], b = s->corner[2];
  Symbol left = pair(d,pair(f,q)), right = pair(s->old.d,pair(s->old.f,s->cutOriginal));
  Symbol g = get_thm(original)->x;
  Theorem guards = conjoin(ear_block_subset(s,0,g),conjoin(conjoin(s->inBlock[0],s->inBlock[2]),
      conjoin(conjoin(s->virtualSwaps[0],s->originalCutSwap),original)));
  return topology_implication("successor-swap-block-agreement",pair(left,right),pair(a,b),guards);
}

static Theorem ear_virtual_steps(const DrawnSplice *s, Symbol all, Theorem same) {
  Symbol g = get_thm(same)->x, i = fol_witness(all,false), seq = s->path.path.seq, n = s->path.path.n, j = step_index(i);
  ThmBody row = topology_application(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Theorem premise = logic_and_right(logic_assume(both(g,row.x)));
  Theorem bound = topology_matched(premise,set_in(i,n));
  Theorem original = guarded_all_at(s->steps,i,bound), iIn, jIn;
  topology_finite_index_bounds(n,i,logic_weaken(get_thm(bound)->x,s->path.path.natural),bound,&iIn,&jIn);
  Symbol staged[] = {directed_path_dart(seq,i,false),directed_path_dart(seq,j,true)};
  Theorem roots[] = {path_dart_extend_index(&s->path,staged[0],i,false,iIn,eq_under(get_thm(iIn)->x,staged[0])),
    path_dart_extend_index(&s->path,staged[1],j,true,jIn,eq_under(get_thm(jIn)->x,staged[1]))};
  Theorem first = topology_equal_chain(guarded_all_at(same,staged[0],roots[0]),logic_and_left(original));
  Theorem second = topology_equal_chain(guarded_all_at(same,staged[1],roots[1]),logic_and_right(original));
  return fol_all_intro(all,logic_curry(topology_matched(conjoin(first,second),row.y)));
}

static Theorem ear_virtual_directions(const DrawnSplice *s, Theorem same) {
  Symbol w = s->path.input, d = s->before.d, q = s->virtualOld, r = s->virtualEar;
  Symbol a = s->corner[1], b = s->corner[3], args = pair(d,pair(q,r));
  Theorem alpha = ear_restricted_orbit(s,1,a,s->inBlock[1],same);
  Theorem chained = topology_equal_chain(alpha,topology_equal_chain(logic_eq_symmetry(ear_orbit_in_junction(s,1,a,s->inBlock[1])),s->earOrbit[0]));
  Theorem open = topology_truth("drawn-path-direction-orbits",w,args);
  Symbol premise = topology_application(get_thm(open)->f,boolean.Impl).x;
  for (unsigned i = 0; i < 4; ++i) premise = topology_application(premise,boolean.And).y;
  Symbol every = topology_application(premise,boolean.And).x;
  Theorem forward = topology_equal_chain(guarded_all_at(same,a,s->inBlock[1]),logic_and_left(s->turns));
  Theorem reverse = topology_equal_chain(guarded_all_at(same,b,s->inBlock[3]),logic_and_right(s->turns));
  Theorem steps = ear_virtual_steps(s,every,same);
  Theorem types = conjoin(s->before.finite,conjoin(s->virtualOldPerm,s->virtualEarPerm));
  Theorem data = conjoin(s->path.pathProof,conjoin(types,conjoin(s->virtualSwaps[1],conjoin(chained,conjoin(steps,conjoin(forward,reverse))))));
  return apply(data,open);
}

static Theorem ear_orbit_replacement(const DrawnSplice *s, Theorem exact) {
  Theorem oldRows = ear_cut_face_agreement(s,ear_rebased_steps(s,0));
  Theorem earRows = ear_rebased_steps(s,1);
  Theorem sides = ear_virtual_directions(s,earRows);
  Symbol x = context.Bvar0, a = s->corner[0], b = s->corner[2];
  Theorem cutA = ear_restricted_orbit(s,0,b,s->inBlock[2],oldRows);
  Theorem cutB = ear_restricted_orbit(s,0,a,s->inBlock[0],oldRows);
  Symbol join = set_union2(fst(x),snd(x));
  Theorem forward = fol_object_congruence(logic_eq_congruence(boolean.Pair,cutA,logic_and_right(sides)),join);
  Theorem reverse = fol_object_congruence(logic_eq_congruence(boolean.Pair,cutB,logic_and_left(sides)),join);
  return conjoin(topology_equal_chain(logic_and_right(exact),forward),topology_equal_chain(logic_and_left(exact),reverse));
}

static Theorem ear_other_orbit(const DrawnSplice *s, Symbol all) {
  DefinitionState *st = topology_state;
  Symbol g = get_thm(s->before.valid)->x, dart = fol_witness(all,false), face = s->face.face;
  ThmBody shape = topology_application(get_thm(fol_evaluate(dart,fol_body(all,false)))->f,boolean.Impl);
  ThmBody row = topology_application(shape.y,boolean.Impl);
  Symbol h = both(both(g,shape.x),row.x), d = s->old.d, p = s->old.f;
  Theorem small = topology_matched(logic_extract(h,shape.x),set_in(dart,d));
  Theorem same = ear_orbit_in_junction(s,0,dart,small);
  Symbol orbit = map_orbit(d,p,dart), cut = s->corner[0], atCut = map_orbit(d,p,cut);
  Theorem cutOld = ear_orbit_in_junction(s,0,cut,logic_weaken(h,s->inBlock[0]));
  Theorem selected = topology_equal_chain(logic_eq_symmetry(cutOld),logic_weaken(h,s->oldOrbit[0]));
  Symbol g1 = both(h,eq_value(orbit,atCut)), g2 = both(h,set_disjoint(orbit,atCut));
  Theorem self = node_named_law("orbit-self",pair(d,p),dart,small);
  Theorem impossible = replace_set(dart,logic_weaken(g1,self),topology_equal_chain(logic_and_right(logic_assume(g1)),logic_weaken(g1,selected)));
  Theorem no = topology_matched(logic_extract(g1,row.x),neg(get_thm(impossible)->y));
  Theorem first = logic_contradiction(impossible,no,set_disjoint(orbit,atCut));
  Theorem distinction = node_named_law("orbit-disjoint-or-equal",pair(d,p),pair(dart,cut),
        conjoin(logic_weaken(h,s->old.finite),logic_weaken(h,s->old.fields[2])));
  distinction = topology_matched(distinction,term(boolean.Or,eq_value(orbit,atCut),set_disjoint(orbit,atCut)));
  Theorem disjoint = logic_or_cases(distinction,first,logic_and_right(logic_assume(g2)));
  disjoint = rewrite(disjoint,topology_guarded_argument(sets.Disjoint,selected,orbit,true));
  disjoint = fol_rewrite(disjoint,set_disjoint_symmetric(orbit,face));
  Theorem avoid[4];
  Theorem bounded = logic_from_truth(h,four_color_finitary_fact(st,"orbit-subset",pair(d,p),dart));
  for (unsigned i = 0; i < 4; ++i) {
    Symbol x = s->corner[i];
    Theorem absent;
    if (i%2) {
      Theorem offD = ear_not_in_block(s,1,x,logic_weaken(h,s->inBlock[i]));
      Symbol k = both(h,set_in(x,orbit));
      Theorem test = sub_at(x,orbit,d,bounded,logic_and_right(logic_assume(k)));
      absent = topology_negate_after_contradiction(refute(test,logic_weaken(k,offD)));
    } else {
      Theorem member = node_named_law("orbit-self",pair(s->before.d,s->before.f),x,logic_weaken(h,s->members[i]));
      Theorem oldMember = replace_set(x,member,logic_weaken(h,s->oldOrbit[i/2]));
      absent = dir_no_point(face,orbit,x,disjoint,oldMember);
    }
    avoid[i] = rewrite(absent,fol_object_congruence(logic_eq_symmetry(same),neg(set_in(ctx_lift(x),context.Bvar0))));
  }
  Symbol before = map_orbit(s->before.d,s->before.f,dart);
  Theorem left = fol_rewrite_reverse(conjoin(avoid[0],avoid[1]),bool_not_or(set_in(s->corner[0],before),set_in(s->corner[1],before)));
  Theorem right = fol_rewrite_reverse(conjoin(avoid[2],avoid[3]),bool_not_or(set_in(s->corner[2],before),set_in(s->corner[3],before)));
  Theorem global = guarded_all_at(s->untouched,dart,ear_block_member(s,0,dart,small));
  Theorem unchanged = logic_apply(global,topology_matched(conjoin(left,right),topology_application(get_thm(global)->y,boolean.Impl).x));
  Theorem eq = topology_equal_chain(unchanged,same);
  return fol_all_intro(all,logic_curry(logic_curry(topology_matched(eq,row.y))));
}

#include "drawn-ear-incidence.inc"

static Theorem drawn_ear_splice(bool incidence) {
  DefinitionState *s = topology_state;
  const char *names[] = {"drawn-path-contour","drawn-path-darts","drawn-darts-edge-partition","drawn-path-direction-supports",
    "disjoint-finite-map-union","disjoint-permutation-union-orbits","two-corner-face-splice","four-cut-stitch-orbits",
    "successor-swap-values","successor-swap-block-agreement","drawn-path-direction-orbits"};
  const char *finite[] = {"orbit-self","orbit-subset","orbit-equal","orbit-disjoint-or-equal","permutation-closed-carrier","orbit-closed-agreement"};
  for (unsigned i = 0; i < sizeof names / sizeof *names; ++i)
    require_topology_theorem(s,jordan_challenge(names[i]));
  for (unsigned i = 0; i < sizeof finite / sizeof *finite; ++i)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(finite[i]));
  if (incidence) {
    require_topology_theorem(s,jordan_challenge("two-tail-fiber-swaps"));
    const char *cardinals[] = {"finite-singleton","finite-cardinality","cardinality-singleton","nat-cardinality-natural"};
    for (unsigned i = 0; i < sizeof cardinals / sizeof *cardinals; ++i)
      require_cardinal_theorem(s,cardinal_challenge(cardinals[i]));
  }
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator operators[] = {{require_drawn_darts(s),0,2},{require_drawn_path_edges(s),0,1},{require_drawn_face_walk_state(s),0,2},
    {require_finite_graph(s),0,1},{require_drawn_ear(s),0,2},{require_finite(s),0,1},{require_is_finite_map(s),0,1},
    {require_permutation_on(s),0,2},{require_finite_orbit(s),0,2},{require_orbit_family(s),0,2},{require_closed_under(s),0,2},
    {require_permutation_successor_swap(s),0,2},{require_nat_cardinality(s),0,1},{require_integer_add(s),0,2},
    {require_cardinality(s),0,1},{sets.Disjoint,0,2},{sets.Image,2,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law(incidence ? "drawn-ear-spliced-map" : "drawn-ear-spliced-orbits");
  Symbol g = statement.x, graph = fst(fst(fst(X))), path = fst(Y), selected = fst(snd(Y)), details = snd(snd(Y));
  Symbol a = fst(fst(details)), b = snd(fst(details));
  Theorem input = logic_assume(g), raw = logic_and_right(input), s1 = logic_and_right(raw), s2 = logic_and_right(s1);
  Theorem rest = logic_and_right(s2), selection = logic_and_left(rest), end = logic_and_right(rest);
  Theorem corners = logic_and_left(end), cut = logic_and_right(end);
  Theorem embedding = logic_and_left(raw), state = logic_and_left(s1), ear = logic_and_left(s2);
  DrawnSplice sp = {.path={.input=pair(graph,path)},.cutOriginal=snd(details)};
  Theorem environment = conjoin(logic_and_left(input),conjoin(embedding,conjoin(state,ear)));
  ear_join_maps(&sp,X,selected,environment,selection,cut);
  Theorem e = logic_and_right(corners), aIn = logic_and_left(corners), bIn = logic_and_left(e);
  ear_splice_points(&sp,a,b,aIn,bIn,logic_and_right(logic_and_right(e)));
  Theorem onFace[] = {aIn,bIn};
  Theorem apart = ear_joint_orbits(&sp,onFace);
  Theorem swapped = ear_two_swaps(&sp,apart,onFace);
  Theorem exact = ear_virtual_cuts(&sp,swapped), shapes = ear_orbit_replacement(&sp,exact);
  Symbol witness = pair(sp.after.map,pair(sp.ear.map,pair(sp.mid.n,sp.mid.f)));
  Symbol goal = get_thm(fol_evaluate(witness,fol_body(statement.y,true)))->f;
  Symbol tail = incidence ? topology_application(goal,boolean.And).x : goal;
  for (unsigned i = 0; i < 4; ++i) tail = topology_application(tail,boolean.And).y;
  Symbol unaffected = topology_application(tail,boolean.And).y;
  Theorem unchanged = ear_other_orbit(&sp,unaffected);
  Symbol joined = set_union2(sp.old.d,sp.ear.d), reversal = set_union2(sp.old.e,sp.ear.e);
  Theorem identities = conjoin(eq_under(g,sp.ear.d),conjoin(eq_under(g,joined),conjoin(sp.carrier,eq_under(g,reversal))));
  Theorem types = conjoin(sp.after.valid,conjoin(sp.mid.valid,conjoin(sp.ear.valid,identities)));
  Theorem first = logic_and_left(swapped), second = logic_and_right(swapped);
  Theorem faces = conjoin(logic_and_left(first),logic_and_left(second)), nodes = conjoin(logic_and_right(first),logic_and_right(second));
  Theorem shapeCounts = conjoin(logic_and_left(shapes),conjoin(logic_and_right(shapes),sp.faceCount));
  Theorem output = conjoin(types,conjoin(sp.earRows,conjoin(faces,conjoin(nodes,conjoin(shapeCounts,unchanged)))));
  if (incidence) {
    Theorem rawEar = fol_rewrite(ear,topology_opened(require_drawn_ear(s),pair(graph,sp.face.kept),path));
    Theorem interior = logic_and_right(logic_and_right(logic_and_right(rawEar)));
    Symbol rows = topology_application(topology_application(goal,boolean.And).y,boolean.And).x;
    Theorem preserved = ear_final_incidence(&sp,rows,swapped,logic_and_right(logic_and_right(e)),interior);
    output = conjoin(output,conjoin(preserved,ear_face_increase(&sp)));
  }
  Theorem result = fol_exists_intro(statement.y,witness,topology_matched(output,goal));
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  drawn_end(&scopes);
  return result;
}

static Theorem drawn_ear_spliced_orbits(void) { return drawn_ear_splice(false); }
static Theorem drawn_ear_spliced_map(void) { return drawn_ear_splice(true); }
