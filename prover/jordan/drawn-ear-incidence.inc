/* Each physical face swap is at matching heads. Its two exchanged outgoing
 * successors therefore have the same tail, at one endpoint of the ear. */
static Theorem ear_incidence_swap(const DrawnSplice *s, unsigned stage, Theorem swap) {
  unsigned i = 2*stage;
  Symbol d = s->before.d, a = s->corner[i], b = s->corner[i+1];
  Symbol p = stage ? s->mid.f : s->before.f, q = stage ? s->after.f : s->mid.f;
  return topology_implication("successor-swap-values",pair(d,pair(p,q)),pair(a,b),
      conjoin(swap,conjoin(s->members[i],conjoin(s->members[i+1],s->distinct[i][i+1]))));
}

static Theorem ear_incidence_stable(Symbol x, Theorem swaps, Theorem member,
                                     Theorem missingA, Theorem missingB) {
  Theorem rule = guarded_all_at(logic_and_right(logic_and_right(swaps)),x,member);
  Theorem applies = topology_matched(conjoin(missingA,missingB),topology_application(get_thm(rule)->y,boolean.Impl).x);
  return logic_apply(rule,applies);
}

static Theorem ear_joined_face_head(const DrawnSplice *s, Symbol x, Theorem member) {
  Symbol g = get_thm(member)->x, d0 = s->old.d, d1 = s->ear.d;
  Theorem cases = fol_rewrite(member,set_union2_membership(x,d0,d1)), proofs[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol h = both(g,set_in(x,k ? d1 : d0));
    Theorem live = logic_and_right(logic_assume(h));
    Theorem rows = guarded_all_at(k ? s->earRows : s->face.rows,x,live);
    Theorem head = logic_and_left(logic_and_right(rows));
    Theorem value = ear_face_values(s,k,x,live);
    proofs[k] = topology_equal_chain(fol_object_congruence(value,fst(context.Bvar0)),head);
  }
  return logic_or_cases(cases,proofs[0],proofs[1]);
}

static Theorem ear_face_head_after(const DrawnSplice *s, unsigned stages, Symbol x, const Theorem swaps[2],
                                  const Theorem heads[2], Theorem member) {
  if (!stages)
    return ear_joined_face_head(s,x,member);
  unsigned i = stages-1;
  Symbol g = get_thm(member)->x, a = s->corner[2*i], b = s->corner[2*i+1];
  Symbol f = i ? s->after.f : s->mid.f, atA = eq_value(x,a), atB = eq_value(x,b);
  Symbol ha = both(g,atA), offA = both(g,neg(atA)), hb = both(offA,atB), offBoth = both(offA,neg(atB));
  Symbol guards[] = {ha,hb}, cuts[] = {a,b};
  Theorem exact[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol h = guards[k];
    Theorem eq = logic_and_right(logic_assume(h));
    Theorem move = topology_guarded_argument(require_graph_apply(topology_state),eq,f,true);
    Theorem exchanged = logic_weaken(h,k ? logic_and_left(logic_and_right(swaps[i])) : logic_and_left(swaps[i]));
    Theorem previous = ear_face_head_after(s,i,cuts[1-k],swaps,heads,logic_weaken(h,s->members[2*i+1-k]));
    Theorem value = fol_object_congruence(topology_equal_chain(move,exchanged),fst(context.Bvar0));
    Theorem turn = logic_weaken(h,k ? heads[i] : logic_eq_symmetry(heads[i]));
    Theorem target = fol_object_congruence(logic_eq_symmetry(eq),snd(context.Bvar0));
    exact[k] = topology_equal_chain(value,topology_equal_chain(previous,topology_equal_chain(turn,target)));
  }
  Theorem live = logic_weaken(offBoth,member);
  Theorem noA = logic_extract(offBoth,neg(atA)), noB = logic_and_right(logic_assume(offBoth));
  Theorem other = ear_incidence_stable(x,swaps[i],live,noA,noB);
  Theorem head = ear_face_head_after(s,i,x,swaps,heads,live);
  Theorem unchanged = topology_equal_chain(fol_object_congruence(other,fst(context.Bvar0)),head);
  Theorem notFirst = logic_or_cases(logic_from_truth(offA,proof_symm(bool_or_complement(atB))),exact[1],unchanged);
  return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(atA))),exact[0],notFirst);
}

static Theorem ear_joined_reversal(const DrawnSplice *s, Symbol x, Theorem member) {
  Symbol g = get_thm(member)->x, d0 = s->old.d, d1 = s->ear.d;
  Theorem cases = fol_rewrite(member,set_union2_membership(x,d0,d1)), proofs[2];
  for (unsigned k = 0; k < 2; ++k) {
    Theorem live = logic_and_right(logic_assume(both(g,set_in(x,k ? d1 : d0))));
    Theorem fields = guarded_all_at(s->blockRow[k],x,live);
    Theorem rows = guarded_all_at(k ? s->earRows : s->face.rows,x,live);
    proofs[k] = topology_equal_chain(logic_and_left(fields),logic_and_left(rows));
  }
  return logic_or_cases(cases,proofs[0],proofs[1]);
}

static Theorem ear_shared_tail_end(const DrawnSplice *s, Symbol x, Symbol y, Theorem facts, Theorem equal,
                                   Theorem interior, const Theorem tag[2]) {
  const DrawnPath *p = &s->path.path;
  Symbol g = get_thm(equal)->x, kept = s->face.kept, oldVertices = set_bigunion(kept);
  Symbol xTail = fst(x), edge = dart_edge(x), a = at(p->seq,boolean.False), b = at(p->seq,step_index(p->n));
  Theorem inD = replace_set(x,logic_and_left(facts),logic_weaken(g,s->face.carrier));
  Theorem record = fol_rewrite(inD,drawn_dart_member(x,s->path.vertexSet,kept));
  Theorem key = set_bigunion_membership(xTail,kept);
  Theorem onEdge = subarc_pair_member(xTail,xTail,snd(x),eq_under(g,xTail),false);
  Theorem active = fol_rewrite_reverse(fol_exists_intro(get_thm(key)->f,edge,conjoin(logic_and_right(record),onEdge)),key);
  Theorem row = topology_implication("drawn-path-darts",s->path.input,y,logic_weaken(g,s->path.pathProof));
  Theorem origin = rewrite(logic_and_right(facts),row);
  Symbol i = fol_witness(get_thm(origin)->y,true), j = step_index(i);
  Theorem detail = fol_exists_eliminate(origin), views = logic_and_right(detail);
  Theorem live[2];
  topology_finite_index_bounds(p->indices,i,logic_weaken(g,p->indexNatural),logic_and_left(detail),&live[0],&live[1]);
  Symbol dart[2] = {directed_path_dart(p->seq,i,false),directed_path_dart(p->seq,i,true)};
  Symbol index[2] = {i,j}, endpoint[2] = {boolean.False,step_index(p->n)}, paths[2] = {a,b};
  ThmBody target[2];
  for (unsigned k = 0; k < 2; ++k)
    target[k] = topology_application(get_thm(tag[k])->y,equality_axioms.Eq);
  Theorem results[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol h = both(g,eq_value(y,dart[k]));
    Theorem rowEq = logic_and_right(logic_assume(h));
    Theorem tail = fol_object_congruence(rowEq,fst(context.Bvar0));
    Theorem related = topology_equal_chain(logic_weaken(h,equal),tail);
    Theorem seen = rewrite(logic_weaken(h,active),topology_guarded_argument(sets.In,related,oldVertices,false));
    Theorem cases = ear_index_endpoint(p->n,index[k],logic_weaken(h,live[k]),logic_weaken(h,p->natural),interior,seen);
    Theorem options[2];
    for (unsigned v = 0; v < 2; ++v) {
      Symbol guard = both(h,eq_value(index[k],endpoint[v]));
      Theorem eq = logic_and_right(logic_assume(guard));
      Theorem vertex = topology_guarded_argument(require_graph_apply(topology_state),eq,p->seq,true);
      Theorem here = topology_equal_chain(logic_weaken(guard,related),vertex);
      here = topology_matched(here,eq_value(xTail,paths[v]));
      Theorem tagEq = topology_equal_chain(here,logic_eq_symmetry(logic_weaken(guard,tag[v])));
      options[v] = logic_or_intro(tagEq,eq_value(xTail,target[1-v].x),v != 0);
    }
    results[k] = logic_or_cases(cases,options[0],options[1]);
  }
  return logic_or_cases(views,results[0],results[1]);
}

static Theorem ear_original_node_rows(const DrawnSplice *s, unsigned k, Theorem unionRows, Symbol g) {
  const EarMap *b = k ? &s->ear : &s->old;
  Symbol x = context.Bvar0, d = s->before.d, n = s->before.n;
  Symbol fiber = set_select(ctx_lift(b->d),same_tail_body(x));
  Symbol all = quant_all_implies(set_in(x,ctx_lift(b->d)),
      eq_value(map_orbit(ctx_lift(d),ctx_lift(n),x),fiber));
  Symbol y = fol_witness(all,false), h = both(g,set_in(y,b->d));
  Theorem live = logic_and_right(logic_assume(h));
  Theorem eq = guarded_all_at(unionRows,y,live);
  Theorem fields = guarded_all_at(k ? s->earRows : s->face.rows,y,live);
  Theorem original = logic_and_right(logic_and_right(fields));
  return fol_all_intro(all,logic_curry(topology_equal_chain(eq,original)));
}

static Theorem ear_final_node_rows(const DrawnSplice *s, Theorem faceMoves[2], const Theorem head[2],
                                   Theorem nodeMoves, Theorem interior, const Theorem ends[2]) {
  Symbol g = get_thm(interior)->x;
  Symbol ports[4], f[2] = {s->before.f,s->mid.f};
  Theorem portIn[4], portTail[4];
  for (unsigned i = 0; i < 4; ++i) {
    unsigned k = i%2;
    const EarMap *b = k ? &s->ear : &s->old;
    Symbol c = s->corner[i];
    ports[i] = at(f[i/2],c);
    Theorem lookup = ear_face_values(s,k,c,s->inBlock[i]);
    if (i >= 2) {
      Theorem before = ear_incidence_stable(c,faceMoves[0],s->members[i],s->distinct[i][0],s->distinct[i][1]);
      lookup = topology_equal_chain(before,lookup);
    }
    Theorem closed = node_named_law("permutation-closed-carrier",b->d,b->f,b->fields[2]);
    closed = fol_rewrite(closed,topology_opened(require_closed_under(topology_state),b->d,b->f));
    Theorem value = guarded_all_at(closed,c,s->inBlock[i]);
    portIn[i] = rewrite(value,topology_guarded_argument(sets.In,logic_eq_symmetry(lookup),b->d,false));
    Theorem heads = ear_face_head_after(s,i/2,c,faceMoves,head,s->members[i]);
    portTail[i] = topology_equal_chain(heads,i%2 ? topology_equal_chain(logic_eq_symmetry(head[i/2]),ends[i/2]) : ends[i/2]);
  }
  Theorem tags = conjoin(topology_equal_chain(portTail[0],logic_eq_symmetry(portTail[1])),
      conjoin(topology_equal_chain(portTail[2],logic_eq_symmetry(portTail[3])),
      logic_weaken(g,two_path_ends_differ(&s->path,g))));
  Symbol neq = neg(eq_value(fst(ports[0]),fst(ports[2])));
  Theorem apart = fol_object_congruence(logic_eq_congruence(boolean.Pair,logic_eq_symmetry(portTail[0]),logic_eq_symmetry(portTail[2])),
      neg(eq_value(fst(context.Bvar0),snd(context.Bvar0))));
  tags = conjoin(logic_and_left(tags),conjoin(logic_and_left(logic_and_right(tags)),
      topology_matched(rewrite(logic_and_right(logic_and_right(tags)),apart),neq)));
  Theorem block = conjoin(s->disjoint,conjoin(conjoin(portIn[0],portIn[1]),conjoin(portIn[2],portIn[3])));
  Symbol z = context.Bvar0, x = fst(z), y = snd(z), a = s->old.d, b = s->ear.d;
  Symbol shared = quant_all_implies(both(set_in(x,ctx_lift(a)),set_in(y,ctx_lift(b))),
      term(boolean.Impl,eq_value(fst(x),fst(y)),term(boolean.Or,eq_value(fst(x),ctx_lift(fst(ports[0]))),
                                                     eq_value(fst(x),ctx_lift(fst(ports[2]))))));
  Symbol w = fol_witness(shared,false);
  ThmBody all = topology_application(get_thm(fol_evaluate(w,fol_body(shared,false)))->f,boolean.Impl);
  ThmBody arrow = topology_application(all.y,boolean.Impl);
  Symbol h = both(both(g,all.x),arrow.x);
  const Theorem tagPair[] = {portTail[0],portTail[2]};
  Theorem match = ear_shared_tail_end(s,fst(w),snd(w),logic_extract(h,all.x),logic_and_right(logic_assume(h)),interior,tagPair);
  Theorem pairs = fol_all_intro(shared,logic_curry(logic_curry(topology_matched(match,arrow.y))));
  Theorem unions = topology_implication("disjoint-permutation-union-orbits",pair(a,s->old.n),pair(b,s->ear.n),
      conjoin(s->disjoint,conjoin(s->old.fields[1],s->ear.fields[1])));
  Theorem rows = logic_and_left(unions);
  Theorem left = ear_original_node_rows(s,0,logic_and_right(logic_and_left(rows)),g);
  Theorem right = ear_original_node_rows(s,1,logic_and_right(logic_and_right(rows)),g);
  Theorem typed = conjoin(s->before.finite,conjoin(s->before.fields[1],conjoin(s->mid.fields[1],s->after.fields[1])));
  Symbol maps = pair(pair(a,b),pair(s->before.n,pair(s->mid.n,s->after.n)));
  Symbol changes = pair(pair(ports[0],ports[1]),pair(ports[2],ports[3]));
  return topology_implication("two-tail-fiber-swaps",maps,changes,
      conjoin(typed,conjoin(nodeMoves,conjoin(block,conjoin(tags,conjoin(pairs,conjoin(left,right)))))));
}

static Theorem ear_final_incidence(const DrawnSplice *s, Symbol all, Theorem swapped, Theorem endHeads, Theorem interior) {
  Symbol g = get_thm(swapped)->x, x = fol_witness(all,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Theorem first = logic_and_left(swapped), second = logic_and_right(swapped);
  Theorem moves[] = {ear_incidence_swap(s,0,logic_and_left(first)),ear_incidence_swap(s,1,logic_and_left(second))};
  Theorem end[] = {logic_and_left(endHeads),logic_and_right(endHeads)}, heads[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol point = at(s->path.path.seq,k ? step_index(s->path.path.n) : boolean.False);
    Theorem expected = topology_matched(eq_under(g,point),eq_value(snd(s->corner[2*k+1]),point));
    heads[k] = topology_equal_chain(end[k],logic_eq_symmetry(expected));
  }
  Theorem nodes = ear_final_node_rows(s,moves,heads,conjoin(logic_and_right(first),logic_and_right(second)),interior,end);
  Symbol h = both(g,row.x);
  Theorem live = topology_matched(logic_and_right(logic_assume(h)),set_in(x,s->before.d));
  Theorem reversed = ear_joined_reversal(s,x,live);
  Theorem head = ear_face_head_after(s,2,x,moves,heads,live);
  Theorem fiber = guarded_all_at(nodes,x,live);
  return fol_all_intro(all,logic_curry(topology_matched(conjoin(reversed,conjoin(head,fiber)),row.y)));
}

static Theorem ear_face_family_entry(const EarMap *map, Symbol x, Symbol face, Theorem inD, Theorem equality) {
  DefinitionState *s = topology_state;
  Symbol f = require_orbit_family(s), family = term(f,map->d,map->f);
  Theorem definition = topology_opened(f,map->d,map->f);
  Symbol body = topology_application(get_thm(definition)->f,sets.Image).y;
  Theorem image = set_image_membership(face,map->d,body);
  Theorem exists = fol_exists_intro(get_thm(image)->f,x,conjoin(inD,equality));
  Theorem member = fol_rewrite_reverse(exists,image);
  return topology_matched(fol_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(face),definition)),set_in(face,family));
}

static Theorem ear_single_face_family(const EarMap *m, Symbol root, Theorem inD, Theorem full) {
  Symbol g = get_thm(inD)->x, operator = require_orbit_family(topology_state), d = m->d, p = m->f;
  Symbol family = term(operator,d,p), single = set_singleton(d), x = set_subset_witness(family,single), h = both(g,set_in(x,family));
  Theorem definition = topology_opened(operator,d,p);
  Symbol body = topology_application(get_thm(definition)->f,sets.Image).y;
  Theorem inImage = fol_rewrite(logic_and_right(logic_assume(h)),proof_congruence(sets.In,proof_refl(x),definition));
  Theorem origins = fol_rewrite(inImage,set_image_membership(x,d,body));
  Symbol r = fol_witness(get_thm(origins)->y,true);
  Theorem record = fol_exists_eliminate(origins);
  Theorem live = replace_set(r,logic_and_left(record),logic_eq_symmetry(logic_weaken(h,full)));
  Theorem orbit = node_named_law("orbit-equal",pair(d,p),pair(root,r),
      conjoin(logic_weaken(h,m->finite),conjoin(logic_weaken(h,m->fields[2]),live)));
  Theorem out = topology_equal_chain(logic_and_right(record),topology_equal_chain(logic_eq_symmetry(orbit),logic_weaken(h,full)));
  Theorem subset = set_subset_intro(family,single,logic_curry(fol_rewrite_reverse(out,set_singleton_membership(x,d))));
  Theorem member = ear_face_family_entry(m,root,d,inD,logic_eq_symmetry(full));
  Symbol y = set_subset_witness(single,family), k = both(g,set_in(y,single));
  Theorem same = fol_rewrite(logic_and_right(logic_assume(k)),set_singleton_membership(y,d));
  Theorem inside = rewrite(logic_weaken(k,member),topology_guarded_argument(sets.In,logic_eq_symmetry(same),family,false));
  Theorem superset = set_subset_intro(single,family,logic_curry(inside));
  return fol_rewrite(conjoin(subset,superset),set_extensionality(family,single));
}

static Theorem ear_face_increase(const DrawnSplice *s) {
  DefinitionState *st = topology_state;
  const DrawnPath *p = &s->path.path;
  Symbol g = get_thm(s->before.valid)->x, op = require_orbit_family(st), count = require_nat_cardinality(st);
  Symbol old = term(op,s->old.d,s->old.f), d = s->ear.d, one = set_singleton(d);
  Symbol zero = boolean.False, first = directed_path_dart(p->seq,zero,false), add = require_integer_add(st);
  Theorem index = topology_natural_zero_successor(p->n,p->natural);
  Theorem present = path_dart_extend_index(&s->path,first,zero,false,index,eq_under(g,first));
  Theorem singleton = ear_single_face_family(&s->ear,first,present,s->earFull);
  Theorem singleFinite = logic_from_truth(g,topology_cardinal_truth("finite-singleton",d,d));
  Theorem cardinal = apply(singleFinite,topology_cardinal_truth("finite-cardinality",one,one));
  Theorem size = logic_from_truth(g,topology_cardinal_truth("cardinality-singleton",d,d));
  Theorem unit = topology_equal_chain(topology_equal_chain(fol_object_congruence(singleton,unary(count,context.Bvar0)),cardinal),size);
  Theorem countEq = fol_object_congruence(unit,term(add,ctx_lift(unary(count,old)),context.Bvar0));
  Theorem natural = logic_from_truth(g,topology_cardinal_truth("nat-cardinality-natural",old,old));
  Theorem step = arithmetic_natural_successor_add(st,topology_matched(natural,unary(require_natural(st),unary(count,old))));
  Theorem sum = logic_apply(s->joinedFaceCount,topology_matched(s->before.finite,
      topology_application(get_thm(s->joinedFaceCount)->y,boolean.Impl).x));
  return topology_equal_chain(s->faceCount,topology_equal_chain(sum,topology_equal_chain(countEq,logic_eq_symmetry(step))));
}
