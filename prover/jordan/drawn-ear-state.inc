typedef struct {
  DrawnSplice splice;
  Symbol retained, enlarged, added, labels, oldFaces, faces, face, side, ambient, after, trace;
  Symbol q, corner[2], piece[2], dir[2], child[2], region[2], loop[2], labelBody, nextLabels;
  Theorem input, chosen, retainedSubset, partition, apartPieces, missingTail[2], interior, dartEq, joinedD, earD;
  Theorem incidences, count, unchangedOrbits, childOrbits[2], childMembers[2], apartFaces;
  Theorem directions, apartDarts, oldGeometry, oldCover, oldInjective, oldDomain;
  Theorem childGeometry[2], childNonempty[2], regionCover, apartRegions, roots, outsideSubset, traceEq;
} EarState;

static const EarMap *ear_old_map(const EarState *s) { return &s->splice.old; }
static const EarMap *ear_new_map(const EarState *s) { return &s->splice.after; }

/* The point belongs to the orbit having a specified live root. */
static Theorem ear_orbit_root(const EarMap *map, Symbol x, Theorem live) {
  return node_named_law("orbit-self",pair(map->d,map->f),x,live);
}

static Theorem ear_orbit_at_member(const EarMap *map, Symbol root, Symbol x, Theorem member) {
  Symbol h = get_thm(member)->x;
  return node_named_law("orbit-equal",pair(map->d,map->f),pair(root,x),
      conjoin(logic_weaken(h,map->finite),conjoin(logic_weaken(h,map->fields[2]),member)));
}

static Theorem ear_family_dart(const EarMap *map, Symbol face, Theorem belongs, Symbol *root, Theorem *live) {
  Symbol family = require_orbit_family(topology_state);
  Theorem definition = topology_opened(family,map->d,map->f);
  Symbol body = topology_application(get_thm(definition)->f,sets.Image).y;
  Theorem raw = fol_rewrite(belongs,proof_congruence(sets.In,proof_refl(face),definition));
  Theorem exists = fol_rewrite(raw,set_image_membership(face,map->d,body));
  *root = fol_witness(get_thm(exists)->y,true);
  Theorem record = fol_exists_eliminate(exists);
  *live = topology_matched(logic_and_left(record),set_in(*root,map->d));
  return topology_matched(logic_and_right(record),eq_value(face,map_orbit(map->d,map->f,*root)));
}

static Theorem ear_child_entry(const EarState *s, unsigned k, Symbol x, Theorem inChild) {
  const EarMap *m = ear_new_map(s);
  Symbol h = get_thm(inChild)->x, root = s->corner[1-k];
  Theorem known = replace_set(x,inChild,logic_eq_symmetry(logic_weaken(h,s->childOrbits[k])));
  Theorem equal = ear_orbit_at_member(m,root,x,known);
  return topology_equal_chain(logic_eq_symmetry(equal),logic_weaken(h,s->childOrbits[k]));
}

static Theorem ear_child_avoided(const EarState *s, unsigned k, Symbol x, Theorem inOld, Theorem missesOld) {
  Symbol g = get_thm(inOld)->x, a = s->piece[k], b = s->dir[k], h = both(g,set_in(x,s->child[k]));
  Theorem cases = fol_rewrite(logic_and_right(logic_assume(h)),set_union2_membership(x,a,b));
  Symbol ha = both(h,set_in(x,a)), hb = both(h,set_in(x,b));
  Theorem bound = cut_piece_subset(s->piece[k],s->piece[1-k],k != 0,logic_weaken(ha,s->partition));
  Theorem inFace = sub_at(x,a,s->face,bound,logic_and_right(logic_assume(ha)));
  /* A single directed block sits in the union of both blocks. */
  Symbol canonical = s->splice.path.carrier, carrier = s->splice.ear.d;
  Theorem dirBound = cut_piece_subset(s->dir[k],s->dir[1-k],k == 0,logic_weaken(hb,logic_and_left(s->directions)));
  Theorem onEar = replace_set(x,sub_at(x,b,canonical,dirBound,logic_and_right(logic_assume(hb))),logic_eq_symmetry(logic_weaken(hb,s->earD)));
  Theorem off = dir_no_point(s->splice.old.d,carrier,x,logic_weaken(hb,s->apartDarts),logic_weaken(hb,inOld));
  return topology_negate_after_contradiction(logic_or_cases(cases,refute(inFace,logic_weaken(ha,missesOld)),refute(onEar,off)));
}

/* The three cases describe the orbit at any live root after insertion. */
static Theorem ear_root_cases(const EarState *s, Symbol x, Theorem live) {
  const EarMap *m = ear_new_map(s), *old = ear_old_map(s);
  Symbol d = old->d, e = s->splice.ear.d, g = get_thm(live)->x;
  Symbol value = map_orbit(m->d,m->f,x), former = map_orbit(old->d,old->f,x);
  Symbol a = eq_value(value,s->child[0]), b = eq_value(value,s->child[1]),
         c = both(set_in(x,d),both(neg(set_in(x,s->face)),eq_value(value,former)));
  Symbol child = term(boolean.Or,a,b);
  Theorem joined = replace_set(x,live,logic_weaken(g,s->joinedD));
  Theorem options = fol_rewrite(joined,set_union2_membership(x,d,e));
  Symbol h = both(g,set_in(x,d)), k = both(g,set_in(x,e));
  Symbol inFace = set_in(x,s->face), yes = both(h,inFace), no = both(h,neg(inFace));
  Theorem branches[2];
  for (unsigned j = 0; j < 2; ++j) {
    Symbol q = j ? k : yes;
    Theorem membership = logic_and_right(logic_assume(q));
    Symbol p0 = j ? s->dir[0] : s->piece[0], p1 = j ? s->dir[1] : s->piece[1];
    Theorem equality = j ? topology_equal_chain(logic_and_left(s->directions),logic_eq_symmetry(s->earD)) : s->partition;
    if (j) {
      Theorem comm = topology_exact_under(g,set_lattice_commutative(true,p0,p1));
      equality = topology_equal_chain(comm,logic_weaken(g,equality));
    }
    membership = replace_set(x,membership,logic_eq_symmetry(logic_weaken(q,equality)));
    Theorem split = fol_rewrite(membership,set_union2_membership(x,p0,p1)), cases[2];
    for (unsigned i = 0; i < 2; ++i) {
      Symbol r = both(q,set_in(x,i ? p1 : p0));
      Theorem entry = logic_and_right(logic_assume(r));
      entry = logic_or_intro(entry,set_in(x,j ? s->piece[i] : s->dir[i]),j != 0);
      entry = fol_rewrite_reverse(entry,set_union2_membership(x,s->piece[i],s->dir[i]));
      cases[i] = logic_or_intro(ear_child_entry(s,i,x,entry),i ? a : b,i != 0);
    }
    branches[j] = logic_or_intro(logic_or_cases(split,cases[0],cases[1]),c,false);
  }
  Theorem base = logic_extract(no,set_in(x,d)), avoids = logic_and_right(logic_assume(no));
  Theorem row = guarded_all_at(s->unchangedOrbits,x,base);
  Theorem same = logic_apply(row,topology_matched(avoids,topology_application(get_thm(row)->y,boolean.Impl).x));
  Theorem oldCase = logic_or_intro(topology_matched(conjoin(base,conjoin(avoids,same)),c),child,true);
  Theorem oldBranches = logic_or_cases(logic_from_truth(h,proof_symm(bool_or_complement(inFace))),branches[0],oldCase);
  return logic_or_cases(options,oldBranches,branches[1]);
}

static Theorem ear_old_orbit_does_not_meet(const EarState *s, Symbol x, Theorem xIn,
                                           Theorem atX, Theorem different) {
  Symbol g = get_thm(xIn)->x, h = both(g,set_in(x,s->face));
  Theorem first = old_face_root(&s->splice.face,x,logic_and_right(logic_assume(h)));
  Theorem contradiction = topology_equal_chain(logic_weaken(h,atX),logic_eq_symmetry(first));
  return topology_negate_after_contradiction(refute(contradiction,logic_weaken(h,different)));
}

static Theorem ear_old_family_entry(const EarState *s, Symbol face, Theorem member, Theorem different,
                                    Theorem *neqA, Theorem *neqB) {
  const EarMap *old = ear_old_map(s), *m = ear_new_map(s);
  Symbol g = get_thm(member)->x, root;
  Theorem onOld;
  Theorem atRoot = ear_family_dart(old,face,member,&root,&onOld);
  Theorem far = ear_old_orbit_does_not_meet(s,root,onOld,atRoot,different);
  Theorem row = guarded_all_at(s->unchangedOrbits,root,onOld);
  Theorem unchanged = logic_apply(row,topology_matched(far,topology_application(get_thm(row)->y,boolean.Impl).x));
  Theorem start = fol_rewrite_reverse(logic_or_intro(onOld,set_in(root,s->splice.ear.d),false),
      set_union2_membership(root,old->d,s->splice.ear.d));
  Theorem live = replace_set(root,start,logic_eq_symmetry(logic_weaken(g,s->joinedD)));
  Theorem key = topology_equal_chain(atRoot,logic_eq_symmetry(unchanged));
  Theorem rootFace = replace_set(root,ear_orbit_root(old,root,onOld),logic_eq_symmetry(atRoot));
  Theorem apart[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol h = both(g,eq_value(face,s->child[k]));
    Theorem mapped = replace_set(root,logic_weaken(h,rootFace),logic_and_right(logic_assume(h)));
    Theorem deny = ear_child_avoided(s,k,root,logic_weaken(h,onOld),logic_weaken(h,far));
    apart[k] = topology_negate_after_contradiction(refute(mapped,deny));
  }
  *neqA = apart[0];
  *neqB = apart[1];
  return ear_face_family_entry(m,root,face,live,key);
}

static Theorem ear_classify_face(const EarState *s, Symbol face, Theorem belongs) {
  const EarMap *m = ear_new_map(s);
  Symbol g = get_thm(belongs)->x, root;
  Theorem live;
  Theorem atRoot = ear_family_dart(m,face,belongs,&root,&live);
  Theorem cases = ear_root_cases(s,root,live);
  Symbol code = get_thm(cases)->y;
  ThmBody options = topology_application(code,boolean.Or), inner = topology_application(options.x,boolean.Or);
  Symbol a = eq_value(face,s->child[0]), b = eq_value(face,s->child[1]),
         c = both(set_in(face,s->oldFaces),neg(eq_value(face,s->face)));
  Symbol children = term(boolean.Or,a,b), tags[] = {inner.x,inner.y};
  Theorem childCase[2];
  Symbol selected = both(g,options.x);
  for (unsigned i = 0; i < 2; ++i) {
    Symbol h = both(selected,tags[i]);
    Theorem value = topology_equal_chain(logic_weaken(h,atRoot),logic_and_right(logic_assume(h)));
    childCase[i] = logic_or_intro(value,i ? a : b,i != 0);
  }
  Theorem aChild = logic_or_intro(logic_or_cases(logic_and_right(logic_assume(selected)),childCase[0],childCase[1]),c,false);
  Symbol h = both(g,options.y);
  Theorem old = logic_and_right(logic_assume(h)), latter = logic_and_right(old);
  Theorem atOld = topology_equal_chain(logic_weaken(h,atRoot),logic_and_right(latter));
  Theorem prior = ear_face_family_entry(ear_old_map(s),root,face,logic_and_left(old),atOld);
  Symbol k = both(h,eq_value(face,s->face));
  Theorem before = ear_orbit_root(ear_old_map(s),root,logic_weaken(k,logic_and_left(old)));
  before = replace_set(root,before,logic_eq_symmetry(logic_weaken(k,atOld)));
  Theorem onFace = replace_set(root,before,logic_and_right(logic_assume(k)));
  Theorem different = topology_negate_after_contradiction(refute(onFace,logic_weaken(k,logic_and_left(latter))));
  Theorem previous = logic_or_intro(conjoin(prior,different),children,true);
  return logic_or_cases(cases,aChild,previous);
}

static Theorem ear_old_face_from_tests(const EarState *s, Symbol face, Theorem belongs, Theorem noA, Theorem noB) {
  Theorem classify = ear_classify_face(s,face,belongs);
  Symbol g = get_thm(classify)->x;
  ThmBody first = topology_application(get_thm(classify)->y,boolean.Or);
  ThmBody inside = topology_application(first.x,boolean.Or);
  Symbol h = both(g,first.x), left = both(h,inside.x), right = both(h,inside.y);
  Theorem a = logic_contradiction(logic_and_right(logic_assume(left)),logic_weaken(left,noA),first.y);
  Theorem b = logic_contradiction(logic_and_right(logic_assume(right)),logic_weaken(right,noB),first.y);
  Theorem impossible = logic_or_cases(logic_and_right(logic_assume(h)),a,b);
  return logic_or_cases(classify,impossible,logic_and_right(logic_assume(both(g,first.y))));
}

/* A directional path dart has a tail index and an edge index. */
static Theorem ear_direction_tail(const DrawnPath *p, bool back, Symbol dart, Theorem member, Symbol *i,
                                  Symbol *j, Theorem *inVertices, Theorem *row) {
  Theorem details = path_direction_index(p,dart,back,member,i);
  *j = back ? step_index(*i) : *i;
  Theorem inIndex = logic_and_left(details), bound[2];
  Symbol g = get_thm(member)->x;
  topology_finite_index_bounds(p->indices,*i,logic_weaken(g,p->indexNatural),inIndex,&bound[0],&bound[1]);
  *inVertices = bound[back];
  *row = logic_and_right(details);
  Theorem tail = fol_object_congruence(*row,fst(context.Bvar0));
  return topology_matched(tail,eq_value(fst(dart),at(p->seq,*j)));
}

static Theorem ear_equal_tail_indices(const DrawnPath *p, Symbol a, Symbol b, Theorem aIn, Theorem bIn, Theorem equal) {
  Theorem proof = guarded_all_at(p->injective,pair(a,b),conjoin(aIn,bIn));
  return logic_apply(proof,topology_matched(equal,topology_application(get_thm(proof)->y,boolean.Impl).x));
}

static Theorem ear_direction_tail_injective(const DrawnPath *p, bool back, Symbol x, Symbol y,
                                            Theorem xIn, Theorem yIn, Theorem equal) {
  Symbol g = get_thm(equal)->x, i[2], j[2];
  Theorem live[2], row[2], tail[2];
  tail[0] = ear_direction_tail(p,back,x,xIn,&i[0],&j[0],&live[0],&row[0]);
  tail[1] = ear_direction_tail(p,back,y,yIn,&i[1],&j[1],&live[1],&row[1]);
  Theorem value = topology_equal_chain(logic_eq_symmetry(tail[0]),topology_equal_chain(equal,tail[1]));
  Theorem same = ear_equal_tail_indices(p,j[0],j[1],live[0],live[1],value);
  if (back) {
    Theorem asSet[2];
    for (unsigned k = 0; k < 2; ++k) {
      Symbol first;
      /* Use the predecessor at an actual edge index. */
      Theorem bound = path_direction_index(p,k ? y : x,true,k ? yIn : xIn,&first);
      asSet[k] = path_index_predecessor(p,first,j[k],logic_and_left(bound),eq_under(g,j[k]));
    }
    same = topology_equal_chain(logic_eq_symmetry(asSet[0]),
        topology_equal_chain(fol_object_congruence(same,set_bigunion(context.Bvar0)),asSet[1]));
  }
  Theorem together = fol_object_congruence(same,directed_path_dart(ctx_lift(p->seq),context.Bvar0,back));
  return topology_equal_chain(row[0],topology_equal_chain(together,logic_eq_symmetry(row[1])));
}

static Theorem ear_dir_misses_end(const DrawnPath *p, bool back, Symbol x, Theorem inDir) {
  Symbol g = get_thm(inDir)->x, i, j;
  Theorem live, row;
  Theorem tail = ear_direction_tail(p,back,x,inDir,&i,&j,&live,&row);
  Theorem facts = path_direction_index(p,x,back,inDir,&i);
  Symbol z = boolean.False, last = step_index(p->n), end = back ? z : last;
  Theorem indices, inEnd;
  if (back) {
    Theorem iNat = topology_walk_set_apply("nat-member",p->indices,i,conjoin(logic_weaken(g,p->indexNatural),logic_and_left(facts)));
    Theorem ordinal = topology_walk_next_as_successor(i,iNat);
    Theorem nonzero = logic_from_truth(g,topology_walk_set_truth("successor-nonzero",i,i));
    indices = rewrite(nonzero,fol_object_congruence(logic_eq_symmetry(ordinal),neg(eq_value(context.Bvar0,z))));
    inEnd = topology_natural_zero_successor(p->indices,logic_weaken(g,p->indexNatural));
  } else {
    Theorem neq = member_not_equal(i,p->indices,logic_and_left(facts));
    Theorem ordinal = topology_walk_next_as_successor(p->n,logic_weaken(g,p->natural));
    indices = rewrite(neq,fol_object_congruence(logic_eq_symmetry(ordinal),neg(eq_value(ctx_lift(i),context.Bvar0))));
    inEnd = topology_ordinal_self_successor_member(p->indices,g);
    inEnd = rewrite(inEnd,topology_guarded_argument(sets.In,logic_eq_symmetry(ordinal),p->vertices,false));
  }
  Theorem different = different_vertices(p,j,end,live,inEnd,indices);
  return rewrite(different,fol_object_congruence(logic_eq_symmetry(tail),
      neg(eq_value(context.Bvar0,ctx_lift(at(p->seq,end))))));
}

static Theorem ear_piece_dart(const EarState *s, unsigned child, Symbol x, Theorem member) {
  Symbol g = get_thm(member)->x;
  Theorem bound = cut_piece_subset(s->piece[child],s->piece[1-child],child != 0,logic_weaken(g,s->partition));
  return sub_at(x,s->piece[child],s->face,bound,member);
}

static Theorem ear_child_mixed_tails(const EarState *s, unsigned child, Symbol x, Symbol y,
                                     Theorem xPiece, Theorem yDir, Theorem equal, Symbol goal) {
  const DrawnPath *p = &s->splice.path.path;
  Symbol g = get_thm(equal)->x, zero = boolean.False, last = step_index(p->n);
  Symbol ends[] = {at(p->seq,zero),at(p->seq,last)};
  Theorem tags[] = {eq_under(g,ends[0]),eq_under(g,ends[1])};
  Theorem xOld = old_face_dart(&s->splice.face,x,ear_piece_dart(s,child,x,xPiece));
  Symbol carrier = s->splice.path.carrier;
  Theorem bound = cut_piece_subset(s->dir[child],s->dir[1-child],child == 0,logic_weaken(g,logic_and_left(s->directions)));
  Theorem yEar = sub_at(y,s->dir[child],carrier,bound,yDir);
  Theorem same = ear_shared_tail_end(&s->splice,x,y,conjoin(xOld,yEar),equal,s->interior,tags);
  Theorem no[2];
  no[1-child] = guarded_all_at(s->missingTail[child],x,xPiece);
  Theorem absent = ear_dir_misses_end(p,child == 0,y,yDir);
  no[child] = rewrite(absent,fol_object_congruence(logic_eq_symmetry(equal),
      neg(eq_value(context.Bvar0,ctx_lift(ends[child])))));
  Theorem cases[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol h = both(g,eq_value(fst(x),ends[k]));
    cases[k] = logic_contradiction(logic_and_right(logic_assume(h)),logic_weaken(h,no[k]),goal);
  }
  return logic_or_cases(same,cases[0],cases[1]);
}

static Theorem ear_child_simple(const EarState *s, unsigned child, Symbol x, Symbol y,
                                Theorem xIn, Theorem yIn, Theorem equal) {
  Symbol g = get_thm(equal)->x, a = s->piece[child], b = s->dir[child], goal = eq_value(x,y);
  Theorem xCases = fol_rewrite(xIn,set_union2_membership(x,a,b)), yCases = fol_rewrite(yIn,set_union2_membership(y,a,b));
  Symbol blocks[] = {a,b};
  Theorem ordered[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol h = both(g,set_in(x,blocks[i]));
    Theorem combinations[2];
    for (unsigned j = 0; j < 2; ++j) {
      Symbol k = both(h,set_in(y,blocks[j]));
      Theorem xLocal = logic_extract(k,set_in(x,blocks[i])), yLocal = logic_and_right(logic_assume(k));
      Theorem tailEq = logic_weaken(k,equal);
      if (i == j) {
        combinations[j] = i ? ear_direction_tail_injective(&s->splice.path.path,child == 0,x,y,xLocal,yLocal,tailEq)
          : old_face_tail_injective(&s->splice.face,x,y,ear_piece_dart(s,child,x,xLocal),ear_piece_dart(s,child,y,yLocal),tailEq);
      } else {
        combinations[j] = i ? ear_child_mixed_tails(s,child,y,x,yLocal,xLocal,logic_eq_symmetry(tailEq),goal)
          : ear_child_mixed_tails(s,child,x,y,xLocal,yLocal,tailEq,goal);
      }
    }
    ordered[i] = logic_or_cases(logic_weaken(h,yCases),combinations[0],combinations[1]);
  }
  return logic_or_cases(xCases,ordered[0],ordered[1]);
}

static Theorem ear_simple_tails(const EarState *s, Symbol all) {
  Symbol w = fol_witness(all,false), x = fst(w), y = snd(w), g = get_thm(s->input)->x;
  const EarMap *m = ear_new_map(s), *old = ear_old_map(s);
  Symbol prev = map_orbit(old->d,old->f,x), next = map_orbit(m->d,m->f,x);
  ThmBody row = topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  ThmBody equal = topology_application(row.y,boolean.Impl);
  Symbol h = both(both(g,row.x),equal.x);
  Theorem given = topology_matched(logic_extract(h,row.x),both(set_in(x,m->d),set_in(y,next)));
  Theorem xLive = logic_and_left(given), yLive = logic_and_right(given);
  Theorem same = topology_matched(logic_and_right(logic_assume(h)),eq_value(fst(x),fst(y)));
  Theorem root = ear_orbit_root(m,x,xLive), options = ear_root_cases(s,x,xLive);
  ThmBody cases = topology_application(get_thm(options)->y,boolean.Or), children = topology_application(cases.x,boolean.Or);
  Symbol k = both(h,cases.x), shapes[] = {children.x,children.y};
  Theorem childProof[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol guard = both(k,shapes[i]);
    Theorem eq = logic_and_right(logic_assume(guard));
    Theorem xChild = replace_set(x,logic_weaken(guard,root),eq);
    Theorem yChild = replace_set(y,logic_weaken(guard,yLive),eq);
    childProof[i] = ear_child_simple(s,i,x,y,xChild,yChild,logic_weaken(guard,same));
  }
  Theorem cut = logic_or_cases(logic_and_right(logic_assume(k)),childProof[0],childProof[1]);
  Symbol b = both(h,cases.y);
  Theorem before = logic_and_right(logic_assume(b)), oldOrbit = logic_and_right(logic_and_right(before));
  Theorem yOld = topology_matched(replace_set(y,logic_weaken(b,yLive),oldOrbit),set_in(y,prev));
  Theorem original = guarded_all_at(s->splice.face.simpleTails,w,conjoin(logic_and_left(before),yOld));
  Theorem implication = logic_apply(original,topology_matched(logic_weaken(b,same),topology_application(get_thm(original)->y,boolean.Impl).x));
  Theorem pointwise = logic_or_cases(options,cut,implication);
  return fol_all_intro(all,logic_curry(logic_curry(topology_matched(pointwise,equal.y))));
}

typedef struct {
  Symbol test[2], guard[3];
} EarLabelCases;

static EarLabelCases ear_label_cases(const EarState *s, Symbol face, Symbol g) {
  Symbol a = eq_value(face,s->child[0]), b = eq_value(face,s->child[1]), h = both(g,neg(a));
  return (EarLabelCases){{a,b},{both(g,a),both(h,b),both(h,neg(b))}};
}

static Theorem ear_close_label_cases(EarLabelCases c, Symbol g, const Theorem proofs[3]) {
  Theorem next = logic_from_truth(both(g,neg(c.test[0])),proof_symm(bool_or_complement(c.test[1])));
  Theorem left = logic_from_truth(g,proof_symm(bool_or_complement(c.test[0])));
  return logic_or_cases(left,proofs[0],logic_or_cases(next,proofs[1],proofs[2]));
}

static Theorem ear_old_cancellation(const EarState *s, Symbol x, Symbol y, Theorem xIn, Theorem yIn, Theorem equal) {
  DefinitionState *st = topology_state;
  Symbol g = get_thm(equal)->x, op = require_function_domain(st), graph = s->labels;
  Theorem value = logic_weaken(g,s->oldDomain);
  Theorem a = replace_set(x,xIn,logic_eq_symmetry(value)), b = replace_set(y,yIn,logic_eq_symmetry(value));
  FolFold scopes[4];
  Symbol unfold[] = {op,require_graph_apply(st),require_function(st),require_injective_function(st)};
  for (unsigned i = 0; i < 4; ++i)
    fol_unfold_begin(scopes+i,unfold[i]);
  Theorem law = fun_injective_values(graph,x,y);
  Theorem result = apply(conjoin(logic_weaken(g,s->oldInjective),conjoin(conjoin(a,b),equal)),law);
  for (unsigned i = 4; i > 0; --i)
    fol_fold_end(scopes+i-1);
  return result;
}

static Theorem ear_old_region_avoids(const EarState *s, Symbol face, Symbol point, Theorem faceIn,
                                     Theorem different, Theorem pointIn) {
  Symbol g = get_thm(pointIn)->x, h = both(g,set_in(point,s->side));
  Theorem prior = guarded_all_at(s->oldGeometry,face,logic_weaken(h,faceIn));
  Theorem selected = guarded_all_at(s->oldGeometry,s->face,logic_weaken(h,logic_and_left(s->chosen)));
  Theorem p = guarded_all_at(logic_and_left(logic_and_right(prior)),point,logic_weaken(h,pointIn));
  Theorem q = guarded_all_at(logic_and_left(logic_and_right(selected)),point,logic_and_right(logic_assume(h)));
  Theorem equal = topology_equal_chain(logic_eq_symmetry(logic_and_right(p)),logic_and_right(q));
  Theorem same = ear_old_cancellation(s,face,s->face,logic_weaken(h,faceIn),logic_weaken(h,logic_and_left(s->chosen)),equal);
  return topology_negate_after_contradiction(refute(same,logic_weaken(h,different)));
}

static Theorem ear_child_in_side(const EarState *s, unsigned k, Symbol x, Theorem inChild) {
  Symbol g = get_thm(inChild)->x;
  Theorem inUnion = fol_rewrite_reverse(logic_or_intro(inChild,set_in(x,s->region[1-k]),k != 0),
      set_union2_membership(x,s->region[0],s->region[1]));
  Theorem inDiff = replace_set(x,inUnion,logic_weaken(g,s->regionCover));
  return logic_and_left(fol_rewrite(inDiff,set_difference_membership(x,s->side,s->trace)));
}

static Theorem ear_regions_distinct(const EarState *s, unsigned k, unsigned j, Symbol guard) {
  Symbol a = s->region[k], b = s->region[j], h = both(guard,eq_value(a,b)), x = set_nonempty_witness(a);
  Theorem live = apply(logic_weaken(h,s->childNonempty[k]),set_nonempty_member(a));
  Theorem near = replace_set(x,live,logic_and_right(logic_assume(h)));
  Theorem disjoint = logic_weaken(h,s->apartRegions);
  if (k)
    disjoint = fol_rewrite(disjoint,set_disjoint_symmetric(b,a));
  Theorem off = dir_no_point(a,b,x,disjoint,live);
  return topology_negate_after_contradiction(refute(near,off));
}

static Theorem ear_child_region_differs(const EarState *s, unsigned k, Symbol face, Theorem old) {
  Symbol g = get_thm(old)->x, a = s->region[k], b = at(s->labels,face), h = both(g,eq_value(a,b)), x = set_nonempty_witness(a);
  Theorem live = apply(logic_weaken(h,s->childNonempty[k]),set_nonempty_member(a));
  Theorem previously = replace_set(x,live,logic_and_right(logic_assume(h)));
  Theorem first = logic_weaken(h,logic_and_left(old)), different = logic_weaken(h,logic_and_right(old));
  Theorem exclude = ear_old_region_avoids(s,face,x,first,different,previously);
  return topology_negate_after_contradiction(refute(ear_child_in_side(s,k,x,live),exclude));
}

/* The label graph has the enlarged orbit family as its exact domain. */
static Symbol ear_label_term(const EarState *s, Symbol face, bool lift) {
  Symbol a = lift ? ctx_lift(s->child[0]) : s->child[0], b = lift ? ctx_lift(s->child[1]) : s->child[1];
  Symbol u = lift ? ctx_lift(s->region[0]) : s->region[0], v = lift ? ctx_lift(s->region[1]) : s->region[1];
  Symbol old = lift ? ctx_lift(s->labels) : s->labels;
  return ite(eq_value(face,a),u,ite(eq_value(face,b),v,at(old,face)));
}

static Theorem ear_label_choice(const EarState *s, Symbol face, unsigned k, Theorem a, Theorem b) {
  Symbol g = get_thm(a)->x, c = eq_value(face,s->child[0]), d = eq_value(face,s->child[1]);
  Symbol u = s->region[0], v = s->region[1], old = at(s->labels,face);
  Theorem left = topology_paste_selection(c,u,ite(d,v,old),k == 0);
  Theorem selected = bool_implication_transitive(a,left);
  if (k == 0)
    return selected;
  Theorem right = topology_paste_selection(d,v,old,k == 1);
  return topology_equal_chain(selected,bool_implication_transitive(logic_weaken(g,b),right));
}

static Theorem ear_label_value(const EarState *s, Symbol face, Theorem live, unsigned k, Theorem a, Theorem b) {
  Theorem value = topology_finite_label_value(s->faces,s->labelBody,face,live);
  return topology_equal_chain(value,ear_label_choice(s,face,k,a,b));
}

static Theorem ear_label_needle(const EarState *s, Symbol face, unsigned k, Theorem value) {
  Symbol g = get_thm(value)->x, tag = eq_value(face,s->child[0]);
  if (!k)
    return value;
  Symbol h = both(g,tag);
  Theorem impossible = topology_equal_chain(logic_eq_symmetry(logic_weaken(h,value)),logic_and_right(logic_assume(h)));
  Theorem reverse = neg_eq_flip(s->child[0],s->child[1],logic_weaken(h,s->apartFaces));
  return topology_negate_after_contradiction(refute(impossible,reverse));
}

static Theorem ear_label_injective(const EarState *s) {
  DefinitionState *st = topology_state;
  Symbol g = get_thm(s->input)->x;
  Symbol all = fun_graph_injectivity_predicate(s->faces,s->labelBody), w = fol_witness(all,false), x = fst(w), y = snd(w);
  ThmBody row = topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  ThmBody equal = topology_application(row.y,boolean.Impl);
  Symbol h = both(both(g,row.x),equal.x);
  EarLabelCases xs = ear_label_cases(s,x,h);
  Theorem key = logic_and_right(logic_assume(h));
  Theorem members = topology_matched(logic_extract(h,row.x),both(set_in(x,s->faces),set_in(y,s->faces)));
  Theorem outcomes[3];
  for (unsigned i = 0; i < 3; ++i) {
    Symbol k = xs.guard[i];
    Theorem xa = logic_extract(k,i ? neg(xs.test[0]) : xs.test[0]);
    Theorem xb = i ? logic_and_right(logic_assume(k)) : xa;
    Theorem xValue = ear_label_choice(s,x,i,xa,xb);
    Theorem oldX = i == 2 ? ear_old_face_from_tests(s,x,logic_weaken(k,logic_and_left(members)),xa,xb) : 0;
    EarLabelCases ys = ear_label_cases(s,y,k);
    Theorem branches[3];
    for (unsigned j = 0; j < 3; ++j) {
      Symbol guard = ys.guard[j];
      Theorem ya = logic_extract(guard,j ? neg(ys.test[0]) : ys.test[0]);
      Theorem yb = j ? logic_and_right(logic_assume(guard)) : ya;
      Theorem yValue = ear_label_choice(s,y,j,ya,yb);
      if (i == j && i < 2) {
        Theorem xEq = logic_weaken(guard,i ? xb : xa);
        Theorem yEq = j ? yb : ya;
        branches[j] = topology_equal_chain(xEq,logic_eq_symmetry(yEq));
      } else {
        Theorem regions = topology_equal_chain(logic_eq_symmetry(logic_weaken(guard,xValue)),
            topology_equal_chain(logic_weaken(guard,key),yValue));
        Theorem oldY = j == 2 ? ear_old_face_from_tests(s,y,logic_weaken(guard,logic_and_right(members)),ya,yb) : 0;
        if (i == 2 && j == 2)
          branches[j] = ear_old_cancellation(s,x,y,logic_weaken(guard,logic_and_left(oldX)),logic_and_left(oldY),regions);
        else {
          Theorem distinct = i < 2 && j < 2 ? ear_regions_distinct(s,i,j,guard)
              : i < 2 ? ear_child_region_differs(s,i,y,oldY) : ear_child_region_differs(s,j,x,logic_weaken(guard,oldX));
          branches[j] = logic_contradiction(i == 2 ? logic_eq_symmetry(regions) : regions,distinct,eq_value(x,y));
        }
      }
    }
    outcomes[i] = ear_close_label_cases(ys,k,branches);
  }
  Theorem pointwise = ear_close_label_cases(xs,h,outcomes);
  Theorem universal = fol_all_intro(all,logic_curry(logic_curry(topology_matched(pointwise,equal.y))));
  FolFold scopes[2];
  fol_unfold_begin(scopes,require_function(st));
  fol_unfold_begin(scopes+1,require_injective_function(st));
  Theorem result = bool_implication_transitive(universal,fun_graph_injective(st,s->faces,s->labelBody));
  result = topology_matched(result,unary(require_injective_function(st),s->nextLabels));
  fol_fold_end(scopes+1);
  fol_fold_end(scopes);
  return result;
}

static Theorem ear_old_roots(const EarState *s, Symbol region, Symbol face, Theorem old, Theorem roots,
                             Symbol all) {
  Symbol g = get_thm(old)->x, point = fol_witness(all,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(point,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x);
  Theorem live = topology_matched(logic_and_right(logic_assume(h)),set_in(point,region));
  Theorem before = guarded_all_at(roots,point,live);
  Theorem outside = logic_and_left(before);
  Theorem avoided = ear_old_region_avoids(s,face,point,logic_weaken(h,logic_and_left(old)),
      logic_weaken(h,logic_and_right(old)),live);
  Theorem same = guarded_all_at(s->roots,point,conjoin(outside,avoided));
  Theorem equal = topology_equal_chain(same,logic_and_right(before));
  Theorem subset = logic_from_truth(h,topology_truth("path-component-subset",point,s->after));
  Theorem actual = replace_set(point,live,logic_eq_symmetry(equal));
  Theorem member = sub_at(point,path_component_at(point,s->after),s->after,subset,actual);
  return fol_all_intro(all,logic_curry(topology_matched(conjoin(member,equal),row.y)));
}

static Theorem ear_label_geometry(const EarState *s, Symbol all) {
  Symbol g = get_thm(s->input)->x, face = fol_witness(all,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(face,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x), drawing = s->splice.face.drawing.embedding;
  Theorem live = topology_matched(logic_and_right(logic_assume(h)),set_in(face,s->faces));
  EarLabelCases cases = ear_label_cases(s,face,h);
  ThmBody components = topology_application(row.y,boolean.And), tail = topology_application(components.y,boolean.And);
  ThmBody last = topology_application(tail.y,boolean.And);
  Theorem proofs[3];
  for (unsigned i = 0; i < 3; ++i) {
    Symbol k = cases.guard[i];
    Theorem a = logic_extract(k,i ? neg(cases.test[0]) : cases.test[0]);
    Theorem b = i ? logic_and_right(logic_assume(k)) : a;
    Theorem value = ear_label_value(s,face,logic_weaken(k,live),i,a,b);
    Symbol region = at(s->nextLabels,face);
    if (i == 2) {
      Theorem old = ear_old_face_from_tests(s,face,logic_weaken(k,live),a,b);
      Theorem geo = guarded_all_at(s->oldGeometry,face,logic_and_left(old));
      Theorem past = logic_and_right(geo);
      Symbol oldRegion = at(s->labels,face);
      Symbol rs = quant_all_implies(set_in(context.Bvar0,ctx_lift(oldRegion)),
          both(set_in(context.Bvar0,ctx_lift(s->after)),eq_value(path_component_at(context.Bvar0,ctx_lift(s->after)),ctx_lift(oldRegion))));
      Theorem roots = ear_old_roots(s,oldRegion,face,old,logic_and_left(past),rs);
      Theorem results = conjoin(logic_and_left(geo),conjoin(roots,logic_and_right(past)));
      Symbol z = context.Bvar0, bound = drawn_dart_trace(drawing,face);
      Symbol law = both(neg(eq_value(z,boolean.False)),
          both(quant_all_implies(set_in(z,ctx_lift(z)),both(set_in(z,ctx_lift(ctx_lift(s->after))),
              eq_value(path_component_at(z,ctx_lift(ctx_lift(s->after))),ctx_lift(z)))),
              eq_value(closure(z),set_union2(z,ctx_lift(bound)))));
      Theorem properties = conjoin(logic_and_left(results),conjoin(logic_and_left(logic_and_right(results)),
          logic_and_left(logic_and_right(logic_and_right(results)))));
      properties = rewrite(properties,fol_predicate_congruence(logic_eq_symmetry(value),law));
      proofs[i] = conjoin(logic_and_left(properties),conjoin(logic_and_left(logic_and_right(properties)),
          conjoin(logic_and_right(logic_and_right(properties)),logic_and_right(logic_and_right(past)))));
    } else {
      Theorem faceEq = i ? b : a;
      Theorem trace = topology_guarded_argument(require_drawn_dart_trace_union(topology_state),faceEq,drawing,true);
      Theorem raw = logic_weaken(k,s->childGeometry[i]), right = logic_and_right(raw);
      Theorem formulas = logic_and_right(right);
      Symbol z = context.Bvar0, boundary = drawn_dart_trace(drawing,face);
      Theorem loopTrace = topology_equal_chain(logic_and_right(formulas),logic_eq_symmetry(trace));
      Theorem curve = fol_exists_intro(last.y,s->loop[i],topology_matched(conjoin(logic_and_left(formulas),loopTrace),
          get_thm(fol_evaluate(s->loop[i],fol_body(last.y,true)))->f));
      Theorem changes = logic_eq_congruence(boolean.Pair,logic_eq_symmetry(value),logic_eq_symmetry(trace));
      Symbol laws = eq_value(closure(fst(z)),set_union2(fst(z),snd(z)));
      Theorem closed = rewrite(logic_and_left(raw),fol_predicate_congruence(changes,laws));
      Theorem rooted = rewrite(logic_and_left(right),fol_predicate_congruence(logic_eq_symmetry(value),
          quant_all_implies(set_in(z,ctx_lift(z)),both(set_in(z,ctx_lift(ctx_lift(s->after))),
              eq_value(path_component_at(z,ctx_lift(ctx_lift(s->after))),ctx_lift(z))))));
      Theorem nonempty = rewrite(logic_weaken(k,s->childNonempty[i]),
          fol_predicate_congruence(logic_eq_symmetry(value),neg(eq_value(z,boolean.False))));
      (void)boundary;
      proofs[i] = conjoin(nonempty,conjoin(rooted,conjoin(closed,curve)));
    }
    (void)region;
    proofs[i] = topology_matched(proofs[i],row.y);
  }
  return fol_all_intro(all,logic_curry(ear_close_label_cases(cases,h,proofs)));
}

static Theorem ear_label_cover_entry(Symbol goal, Symbol point, Symbol face,
                                      Theorem member, Theorem label, Theorem value) {
  Theorem moved = replace_set(point,label,logic_eq_symmetry(value));
  return fol_exists_intro(goal,face,conjoin(member,moved));
}

static Theorem ear_cover(const EarState *s, Symbol all) {
  Symbol g = get_thm(s->input)->x, x = fol_witness(all,false), amb = s->after;
  ThmBody shape = topology_application(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,shape.x), side = set_in(x,s->side);
  Theorem live = topology_matched(logic_and_right(logic_assume(h)),set_in(x,amb));
  Theorem old = sub_at(x,amb,s->ambient,s->outsideSubset,live);
  Symbol oldTrace = term(require_drawn_edge_trace_union(topology_state),s->splice.face.drawing.embedding,s->retained);
  Symbol expanded = term(require_drawn_edge_trace_union(topology_state),
      s->splice.face.drawing.embedding,s->enlarged);
  Theorem offAll = logic_and_right(fol_rewrite(live,topology_complement_member(x,expanded)));
  Theorem offJoin = rewrite(offAll,fol_object_congruence(logic_weaken(h,s->traceEq),neg(set_in(ctx_lift(x),context.Bvar0))));
  Symbol hit = both(h,set_in(x,s->trace));
  Theorem on = fol_rewrite_reverse(logic_or_intro(logic_and_right(logic_assume(hit)),set_in(x,oldTrace),true),
      set_union2_membership(x,oldTrace,s->trace));
  Theorem away = topology_negate_after_contradiction(refute(on,logic_weaken(hit,offJoin)));
  Symbol yes = both(h,side), no = both(h,neg(side));
  Theorem rest = fol_rewrite_reverse(conjoin(logic_and_right(logic_assume(yes)),logic_weaken(yes,away)),
      set_difference_membership(x,s->side,s->trace));
  rest = replace_set(x,rest,logic_eq_symmetry(logic_weaken(yes,s->regionCover)));
  Theorem choices = fol_rewrite(rest,set_union2_membership(x,s->region[0],s->region[1])), new[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol k = both(yes,set_in(x,s->region[i])), face = s->child[i];
    Theorem membership = logic_weaken(k,s->childMembers[i]);
    Theorem self = eq_under(k,face), test = ear_label_needle(s,face,i,self);
    Theorem value = ear_label_value(s,face,membership,i,test,self);
    new[i] = ear_label_cover_entry(shape.y,x,face,membership,logic_and_right(logic_assume(k)),value);
  }
  Theorem now = logic_or_cases(choices,new[0],new[1]);
  Theorem past = guarded_all_at(s->oldCover,x,logic_weaken(no,old));
  Symbol face = fol_witness(get_thm(past)->y,true);
  Theorem facts = fol_exists_eliminate(past), region = logic_and_right(facts);
  Symbol k = both(no,eq_value(face,s->face));
  Theorem look = topology_guarded_argument(require_graph_apply(topology_state),logic_and_right(logic_assume(k)),s->labels,true);
  Theorem same = replace_set(x,logic_weaken(k,region),look);
  Theorem different = topology_negate_after_contradiction(refute(same,logic_extract(k,neg(side))));
  Theorem neqA,neqB;
  Theorem stays = ear_old_family_entry(s,face,logic_and_left(facts),different,&neqA,&neqB);
  Theorem value = ear_label_value(s,face,stays,2,neqA,neqB);
  Theorem before = ear_label_cover_entry(shape.y,x,face,stays,region,value);
  Theorem covered = logic_or_cases(logic_from_truth(h,proof_symm(bool_or_complement(side))),now,before);
  return fol_all_intro(all,logic_curry(topology_matched(covered,shape.y)));
}

static Theorem ear_preserve_labels(const EarState *s, Symbol all) {
  Symbol g = get_thm(s->input)->x, face = fol_witness(all,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(face,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x);
  Theorem fields = logic_and_right(logic_assume(h)), neqA, neqB;
  Theorem member = ear_old_family_entry(s,face,logic_and_left(fields),logic_and_right(fields),&neqA,&neqB);
  Theorem value = ear_label_value(s,face,member,2,neqA,neqB);
  return fol_all_intro(all,logic_curry(topology_matched(conjoin(member,value),row.y)));
}

static Theorem drawn_path_edge_support(const DrawnPath *p, Symbol path, Symbol added, Symbol edges, Symbol g) {
  Symbol x = set_subset_witness(added,edges), h = both(g,set_in(x,added));
  Theorem open = topology_opened(require_drawn_path_edges(topology_state),path,path);
  ThmBody image = topology_application(get_thm(open)->f,sets.Image);
  Theorem inImage = fol_rewrite(logic_and_right(logic_assume(h)),proof_congruence(sets.In,proof_refl(x),open));
  Theorem ex = fol_rewrite(inImage,set_image_membership(x,p->indices,image.y));
  Symbol i = fol_witness(get_thm(ex)->y,true);
  Theorem witness = fol_exists_eliminate(ex);
  Theorem original = guarded_all_at(p->edgeFacts,i,logic_and_left(witness));
  Theorem exact = rewrite(original,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(witness)),edges,false));
  return set_subset_intro(added,edges,logic_curry(exact));
}

static Theorem ear_edges_retained(const EarState *s) {
  const DrawnPath *p = &s->splice.path.path;
  Symbol g = get_thm(s->input)->x, added = s->added, edges = s->splice.face.drawing.edges;
  Theorem subset = drawn_path_edge_support(p,snd(s->splice.path.input),added,edges,g);
  return apply(conjoin(s->retainedSubset,subset),set_union_subset(s->retained,added,edges));
}

static void ear_ambient(EarState *s, Symbol embedding, Symbol path) {
  DefinitionState *st = topology_state;
  Symbol g = get_thm(s->input)->x, op = require_drawn_edge_trace_union(st);
  Symbol previous = term(op,embedding,s->retained), next = term(op,embedding,s->enlarged);
  s->trace = term(require_drawn_path_trace(st),embedding,path);
  s->ambient = outside(previous);
  s->after = outside(next);
  s->traceEq = logic_from_truth(g,topology_truth("drawn-ear-trace-extension",pair(embedding,s->retained),path));
  Theorem contains = logic_from_truth(g,proof_equation(set_union_inclusion(previous,s->trace,false)));
  contains = rewrite(contains,topology_guarded_argument(sets.Subset,logic_eq_symmetry(s->traceEq),previous,true));
  s->outsideSubset = topology_implication("plane-complement-antitone",previous,next,contains);
}

static void ear_label_data(EarState *s, Symbol problem, Symbol path, Theorem initial) {
  DefinitionState *st = topology_state;
  Symbol g = get_thm(initial)->x, data = fst(problem), fixed = fst(data), graph = fst(fixed), embedding = snd(fixed), old = snd(problem);
  Symbol map = fst(old), d = fst(map), f = snd(snd(snd(map))), family = require_orbit_family(st);
  Symbol edgesOp = require_drawn_path_edges(st), vertices = fst(graph), origPath = pair(graph,path);
  s->input = initial;
  s->retained = snd(data);
  s->added = unary(edgesOp,path);
  s->enlarged = set_union2(s->retained,s->added);
  s->labels = snd(old);
  s->oldFaces = term(family,d,f);
  ear_ambient(s,embedding,path);
  Theorem input = logic_and_right(initial), detail = logic_and_right(input);
  Theorem embed = logic_and_left(input), state = logic_and_left(detail), ear = logic_and_right(detail);
  Theorem oldState = fol_rewrite(state,topology_opened(require_drawn_face_walk_state(st),data,old));
  Theorem mapFacts = logic_and_right(oldState), rest = logic_and_right(mapFacts);
  Theorem oldLabelProof = logic_and_right(logic_and_right(logic_and_right(rest)));
  Theorem afterInjection = logic_and_right(oldLabelProof), oldProps = logic_and_right(afterInjection);
  s->oldInjective = logic_and_left(oldLabelProof);
  s->oldDomain = logic_and_left(afterInjection);
  s->oldGeometry = logic_and_left(oldProps);
  s->oldCover = logic_and_right(oldProps);
  s->retainedSubset = logic_and_left(oldState);
  s->splice.old = ear_map_view(map,logic_and_left(mapFacts));
  Theorem raw = fol_rewrite(ear,topology_opened(require_drawn_ear(st),pair(graph,s->retained),path));
  Theorem p = logic_and_left(raw), assertions = logic_and_right(raw);
  s->interior = logic_and_right(logic_and_right(assertions));
  s->splice.path = (PathCarrier){origPath,drawn_dart_set(vertices,s->added),s->added,vertices,path_index_view(origPath,p),p};
  Theorem result = topology_implication("drawn-ear-face-labels",problem,path,initial);
  Symbol witness = fol_witness(get_thm(result)->y,true), cut = fst(snd(witness)), args = snd(snd(witness));
  Symbol ap = fst(cut), children = fst(args), shapes = snd(args), arcs = snd(shapes), P = fst(shapes);
  s->face = fst(witness);
  s->side = at(s->labels,s->face);
  s->q = snd(cut);
  s->corner[0] = fst(ap);
  s->corner[1] = snd(ap);
  Theorem contents = fol_exists_eliminate(result), tail = logic_and_right(contents);
  s->chosen = logic_and_left(contents);
  Theorem corners = logic_and_left(tail), cuts = logic_and_right(tail);
  Theorem switches = logic_and_left(cuts), after = logic_and_right(cuts);
  Theorem partitions = logic_and_left(after), geometry = logic_and_right(logic_and_right(after));
  Theorem regions = logic_and_left(geometry), restGeo = logic_and_right(geometry);
  s->apartPieces = logic_and_left(partitions);
  s->partition = logic_and_left(logic_and_right(partitions));
  Theorem gaps = logic_and_right(logic_and_right(partitions));
  s->missingTail[0] = logic_and_left(gaps);
  s->missingTail[1] = logic_and_right(gaps);
  Theorem geo = logic_and_left(restGeo);
  s->childGeometry[0] = logic_and_left(geo);
  s->childGeometry[1] = logic_and_right(geo);
  s->roots = logic_and_right(restGeo);
  Theorem records = fol_rewrite(regions,topology_opened(require_two_plane_components(st),set_difference(s->side,s->trace),children));
  Theorem end = logic_and_right(logic_and_right(records));
  Theorem nonempty = logic_and_left(end), cover = logic_and_right(end);
  s->childNonempty[0] = logic_and_left(nonempty);
  s->childNonempty[1] = logic_and_right(nonempty);
  s->apartRegions = logic_and_left(cover);
  s->regionCover = logic_and_right(cover);
  s->splice.face = old_face_view(problem,s->face,embed,state,logic_and_left(s->chosen));
  Theorem pattern = conjoin(logic_and_left(s->chosen),conjoin(corners,switches));
  Theorem given = conjoin(logic_and_left(initial),conjoin(embed,conjoin(state,conjoin(ear,pattern))));
  Symbol spliceArgs = pair(path,pair(s->face,pair(ap,s->q)));
  Theorem spliced = topology_implication("drawn-ear-spliced-map",problem,spliceArgs,given);
  Symbol sp = fol_witness(get_thm(spliced)->y,true);
  Theorem answer = fol_exists_eliminate(spliced), out = logic_and_left(answer);
  Theorem typed = logic_and_left(out), types = logic_and_right(typed), typedEar = logic_and_right(types);
  const Symbol nextMap = fst(sp), earMap = fst(snd(sp));
  s->splice.after = ear_map_view(nextMap,logic_and_left(typed));
  s->splice.ear = ear_map_view(earMap,logic_and_left(typedEar));
  s->faces = term(family,s->splice.after.d,s->splice.after.f);
  Theorem carriers = logic_and_right(typedEar), joining = logic_and_right(carriers);
  s->earD = logic_and_left(carriers);
  s->joinedD = logic_and_left(joining);
  s->dartEq = logic_and_left(logic_and_right(joining));
  Theorem tailOut = logic_and_right(out);
  for (unsigned i = 0; i < 3; ++i) tailOut = logic_and_right(tailOut);
  Theorem orbits = logic_and_left(tailOut), incidence = logic_and_right(answer);
  s->unchangedOrbits = logic_and_right(tailOut);
  s->incidences = logic_and_left(incidence);
  s->count = logic_and_right(incidence);
  s->childOrbits[0] = logic_and_left(orbits);
  s->childOrbits[1] = logic_and_left(logic_and_right(orbits));
  Theorem canonical = logic_from_truth(g,topology_truth("drawn-darts-edge-partition",vertices,pair(s->retained,s->added)));
  Theorem disjoint = logic_and_right(canonical);
  Theorem apart = logic_apply(disjoint,topology_matched(logic_and_left(assertions),topology_application(get_thm(disjoint)->y,boolean.Impl).x));
  apart = rewrite(apart,topology_guarded_argument(sets.Disjoint,logic_eq_symmetry(s->splice.face.carrier),s->splice.path.carrier,false));
  s->apartDarts = rewrite(apart,topology_guarded_argument(sets.Disjoint,logic_eq_symmetry(s->earD),d,true));
  s->directions = logic_and_left(topology_implication("drawn-path-direction-supports",origPath,embedding,p));
  Theorem onFace[] = {logic_and_left(corners),logic_and_left(logic_and_right(corners))};
  Theorem onOld[2];
  for (unsigned i = 0; i < 2; ++i) {
    onOld[i] = old_face_dart(&s->splice.face,s->corner[i],onFace[i]);
    s->piece[i] = map_orbit(d,s->q,s->corner[1-i]);
    s->dir[i] = path_direction_set(&s->splice.path.path,i == 0);
    s->child[i] = set_union2(s->piece[i],s->dir[i]);
    s->region[i] = i ? snd(children) : fst(children);
    Symbol curve = i ? snd(arcs) : fst(arcs), earCurve = i ? P : unary(require_reversed_curve(st),P);
    s->loop[i] = term(require_concat_curve(st),curve,earCurve);
  }
  for (unsigned i = 0; i < 2; ++i) {
    Symbol x = s->corner[1-i], a = s->splice.ear.d;
    Theorem through = fol_rewrite_reverse(logic_or_intro(onOld[1-i],set_in(x,a),false),set_union2_membership(x,d,a));
    through = replace_set(x,through,logic_eq_symmetry(s->joinedD));
    s->childMembers[i] = ear_face_family_entry(ear_new_map(s),x,s->child[i],through,logic_eq_symmetry(s->childOrbits[i]));
  }
  Symbol x = s->corner[1], h = both(g,eq_value(s->child[0],s->child[1]));
  Theorem firstPiece = node_named_law("orbit-self",pair(d,s->q),x,logic_weaken(h,onOld[1]));
  Theorem firstChild = fol_rewrite_reverse(logic_or_intro(firstPiece,set_in(x,s->dir[0]),false),
      set_union2_membership(x,s->piece[0],s->dir[0]));
  Theorem bothChildren = replace_set(x,firstChild,logic_and_right(logic_assume(h)));
  Theorem options = fol_rewrite(bothChildren,set_union2_membership(x,s->piece[1],s->dir[1]));
  Symbol yes = both(h,set_in(x,s->piece[1])), no = both(h,set_in(x,s->dir[1]));
  Theorem away = dir_no_point(s->piece[0],s->piece[1],x,logic_weaken(yes,s->apartPieces),logic_weaken(yes,firstPiece));
  Theorem noPiece = refute(logic_and_right(logic_assume(yes)),away);
  Theorem dirBound = cut_piece_subset(s->dir[1],s->dir[0],false,logic_weaken(no,logic_and_left(s->directions)));
  Theorem inEar = sub_at(x,s->dir[1],s->splice.path.carrier,dirBound,logic_and_right(logic_assume(no)));
  Theorem typedEarD = replace_set(x,inEar,logic_eq_symmetry(logic_weaken(no,s->earD)));
  Theorem notEar = dir_no_point(d,s->splice.ear.d,x,logic_weaken(no,s->apartDarts),logic_weaken(no,onOld[1]));
  s->apartFaces = topology_negate_after_contradiction(logic_or_cases(options,noPiece,refute(typedEarD,notEar)));
  s->labelBody = ear_label_term(s,context.Bvar0,true);
  s->nextLabels = fun_graph(st,s->faces,s->labelBody);
}

static Theorem drawn_ear_insertion(void) {
  DefinitionState *s = topology_state;
  const char *topology[] = {"drawn-ear-face-labels","drawn-ear-spliced-map","drawn-ear-size-increments",
    "drawn-darts-edge-partition","drawn-path-direction-supports","drawn-ear-trace-extension","plane-complement-antitone",
    "path-component-subset","drawn-path-darts"};
  for (unsigned i = 0; i < sizeof topology / sizeof *topology; ++i)
    require_topology_theorem(s,jordan_challenge(topology[i]));
  const char *finitary[] = {"orbit-equal","orbit-self"};
  for (unsigned i = 0; i < sizeof finitary / sizeof *finitary; ++i)
    require_four_color_finitary_theorem(s,four_color_finitary_challenge(finitary[i]));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator operators[] = {{require_drawn_darts(s),0,2},{require_drawn_path_edges(s),0,1},{require_drawn_face_walk_state(s),0,2},
    {require_finite_graph(s),0,1},{require_drawn_ear(s),0,2},{require_finite(s),0,1},{require_is_finite_map(s),0,1},
    {require_permutation_on(s),0,2},{require_finite_orbit(s),0,2},{require_orbit_family(s),0,2},
    {require_permutation_successor_swap(s),0,2},{require_nat_cardinality(s),0,1},
    {require_drawn_edge_trace_union(s),0,2},{require_drawn_dart_trace_union(s),0,2},{require_path_component(s),0,2},
    {require_arc_decomposition(s),0,2},{require_two_plane_components(s),0,2},{require_plane_closed(s),0,1},{require_plane_open(s),0,1},
    {require_plane_connected(s),0,1},{require_plane_closure(s),0,1},{require_plane_complement(s),0,1},{require_concat_curve(s),0,2},
    {require_reversed_curve(s),0,1},{require_simple_closed_curve(s),0,1},{require_integer_nat_add(s),0,2},
    {sets.Disjoint,0,2},{sets.Image,2,2}};
  FolFold extra[sizeof operators / sizeof *operators];
  fol_operators_begin(extra,sizeof operators / sizeof *operators,operators);
  ThmBody statement = law("drawn-ear-insertion");
  Symbol g = statement.x, data = fst(X), fixed = fst(data);
  EarState state = {0};
  ear_label_data(&state,X,Y,logic_assume(g));
  EarState *e = &state;
  Symbol next = pair(ear_new_map(e)->map,e->nextLabels), fields = pair(pair(fixed,e->enlarged),next);
  Symbol witness = pair(next,pair(e->face,pair(e->piece[0],e->piece[1])));
  Symbol goal = get_thm(fol_evaluate(witness,fol_body(statement.y,true)))->f;
  ThmBody out = topology_application(goal,boolean.And), tail = topology_application(out.y,boolean.And);
  ThmBody oldParts = topology_application(tail.y,boolean.And), children = topology_application(oldParts.y,boolean.And);
  ThmBody final = topology_application(children.y,boolean.And);
  Theorem close = topology_opened(require_drawn_face_walk_state(s),fst(fields),snd(fields));
  Symbol inner = get_thm(close)->f;
  for (unsigned i = 0; i < 4; ++i) inner = topology_application(inner,boolean.And).y;
  ThmBody labelSpecs = topology_application(inner,boolean.And);
  Symbol remaining = topology_application(topology_application(labelSpecs.y,boolean.And).y,boolean.And).y;
  ThmBody geometry = topology_application(remaining,boolean.And);
  Theorem retained = ear_edges_retained(e);
  Theorem simple = ear_simple_tails(e,labelSpecs.x);
  Theorem injective = ear_label_injective(e);
  Theorem domain = logic_from_truth(g,proof_equation(fun_graph_domain(s,e->faces,e->labelBody)));
  Theorem domainShape = topology_opened(require_function_domain(s),e->nextLabels,e->nextLabels);
  domain = fol_rewrite_reverse(domain,proof_congruence(equality_axioms.Eq,domainShape,proof_refl(e->faces)));
  Theorem geo = ear_label_geometry(e,geometry.x), cover = ear_cover(e,geometry.y);
  Theorem labels = conjoin(injective,conjoin(domain,conjoin(geo,cover)));
  Theorem reusable = conjoin(retained,conjoin(ear_new_map(e)->valid,conjoin(e->dartEq,conjoin(e->incidences,conjoin(simple,labels)))));
  reusable = fol_rewrite_reverse(topology_matched(reusable,get_thm(close)->f),close);
  Theorem old = ear_preserve_labels(e,final.x);
  Theorem start = logic_assume(g);
  Theorem count = topology_implication("drawn-ear-size-increments",pair(fst(fixed),e->retained),Y,
      conjoin(logic_and_left(start),conjoin(e->retainedSubset,logic_and_right(logic_and_right(logic_and_right(start))))));
  Theorem counts = conjoin(logic_and_left(count),conjoin(logic_and_right(count),e->count));
  Theorem evidence = conjoin(reusable,conjoin(e->chosen,conjoin(conjoin(e->apartPieces,e->partition),
      conjoin(conjoin(e->childMembers[0],e->childMembers[1]),conjoin(old,counts)))));
  Theorem result = fol_exists_intro(statement.y,witness,topology_matched(evidence,goal));
  fol_operators_end(extra,sizeof operators / sizeof *operators);
  drawn_end(&scopes);
  return result;
}
