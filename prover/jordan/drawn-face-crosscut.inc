/* This layer uses only the old trace and the Jordan frontier of one of its
 * components. The incidence update can apply it to any oriented face walk. */
static Theorem closure_cap(Symbol region, Symbol boundary, Symbol ambient, Theorem closedEq, Theorem avoids) {
  Symbol g = get_thm(closedEq)->x, common = set_intersect2(closure(region), ambient);
  Symbol p = set_subset_witness(common, region), h = both(g, set_in(p, common));
  Theorem data = fol_rewrite(logic_and_right(logic_assume(h)), set_intersection_membership(p, closure(region), ambient));
  Theorem apart = sub_at(p, ambient, outside(boundary), avoids, logic_and_right(data));
  Theorem off = logic_and_right(fol_rewrite(apart, topology_complement_member(p, boundary)));
  Theorem hit = meet_is_region(region, ambient, boundary, p, closedEq, logic_and_left(data), off);
  return set_subset_intro(common, region, logic_curry(hit));
}

static Theorem jordan_region_side(void) {
  const char *deps[] = {"jordan-curve", "open-region-path-component", "open-relative", "relative-open-restrict",
    "open-union", "path-component-connected", "path-component-self", "path-component-subset", "connected-subset-component"};
  ThetaScopes scopes;
  theta_scopes(&scopes, deps, sizeof deps / sizeof *deps);
  ThmBody statement = law("jordan-region-side");
  Symbol f = X, u = Y, g = statement.x, boundary = image(f), ambient = outside(boundary);
  Theorem given = logic_assume(g), simple = logic_and_left(given), data = logic_and_right(given);
  Theorem open = logic_and_left(data);
  data = logic_and_right(data);
  Theorem connected = logic_and_left(data);
  data = logic_and_right(data);
  Theorem nonempty = logic_and_left(data);
  data = logic_and_right(data);
  Theorem sub = logic_and_left(data), cl = logic_and_right(data);
  Symbol sides;
  Theorem sideData = choose(topology_implication("jordan-curve", f, f, simple), &sides);
  Partition part = read_partition(ambient, sides, sideData);
  Symbol mark = set_nonempty_witness(u);
  Theorem markIn = member_of_nonempty(u, nonempty);
  Theorem markOut = sub_at(mark, u, ambient, sub, markIn);
  Theorem cap = closure_cap(u, boundary, ambient, cl, logic_from_truth(g, set_subset_reflexive(ambient)));
  Theorem whole = common_open_component(mark, ambient, (Region){u,open,connected,nonempty},
                                        partition_open(&part, g), sub, markIn, cap);
  Theorem cases = partition_cases(&part, mark, markOut), branch[2];
  for (unsigned i = 0; i < 2; ++i) {
    Region chosen = part.side[i], other = part.side[1 - i];
    Symbol h = both(g, set_in(mark, chosen.set));
    Theorem isSide = partition_component(&part, i, mark, logic_and_right(logic_assume(h)));
    Theorem eq = topology_equal_chain(logic_eq_symmetry(isSide), logic_weaken(h, whole));
    other = (Region){other.set, logic_weaken(h, other.open), logic_weaken(h, other.connected), logic_weaken(h, other.nonempty)};
    Theorem disjoint = i ? flipped_disjoint(&part, h) : logic_weaken(h, part.disjoint);
    disjoint = rewrite(disjoint, topology_guarded_argument(sets.Disjoint, eq, other.set, false));
    Theorem cover = i ? flipped_cover(&part, h) : logic_weaken(h, part.cover);
    cover = topology_equal_chain(topology_guarded_argument(sets.Union2, logic_eq_symmetry(eq), other.set, false), cover);
    Region known = {u, logic_weaken(h, open), logic_weaken(h, connected), logic_weaken(h, nonempty)};
    Theorem partition = make_partition(ambient, pair(u, other.set), known, other, disjoint, cover);
    branch[i] = fol_exists_intro(statement.y, other.set, partition);
  }
  Theorem result = logic_or_cases(cases, branch[0], branch[1]);
  theta_end(&scopes);
  return result;
}

/* The plane complement of a union is the intersection of the complements. */
static Theorem complement_union(Symbol a, Symbol b, Symbol g) {
  Symbol joined = set_union2(a,b), first = outside(joined), second = set_intersect2(outside(a), outside(b));
  Theorem bounds[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol from = i ? second : first, to = i ? first : second;
    Symbol p = set_subset_witness(from, to), h = both(g, set_in(p, from));
    Theorem input = logic_and_right(logic_assume(h));
    Theorem cases = set_union2_membership(p, a, b), demorgan = bool_not_or(set_in(p,a), set_in(p,b));
    Theorem next;
    if (!i) {
      Theorem typed = fol_rewrite(input, topology_complement_member(p, joined));
      Theorem off = fol_rewrite(logic_and_right(typed), proof_diagonal_congruence(boolean.Not, cases));
      off = fol_rewrite(off, demorgan);
      Theorem inA = in_complement(p, a, logic_and_left(typed), logic_and_left(off));
      Theorem inB = in_complement(p, b, logic_and_left(typed), logic_and_right(off));
      next = intersect_member(p, outside(a), outside(b), inA, inB);
    } else {
      Theorem parts = fol_rewrite(input, set_intersection_membership(p, outside(a), outside(b)));
      Theorem inA = fol_rewrite(logic_and_left(parts), topology_complement_member(p,a));
      Theorem inB = fol_rewrite(logic_and_right(parts), topology_complement_member(p,b));
      Theorem off = fol_rewrite_reverse(conjoin(logic_and_right(inA), logic_and_right(inB)), demorgan);
      off = fol_rewrite_reverse(off, proof_diagonal_congruence(boolean.Not, cases));
      next = in_complement(p, joined, logic_and_left(inA), off);
    }
    bounds[i] = set_subset_intro(from, to, logic_curry(next));
  }
  return fol_rewrite(conjoin(bounds[0], bounds[1]), set_extensionality(first, second));
}

static Theorem crosscut_endpoint_contact(Symbol j, Symbol p, Symbol a, Symbol b, Symbol w,
                                        Theorem jDisjoint, Theorem interiorIn, Theorem endpoints) {
  Symbol g = get_thm(jDisjoint)->x, trace = image(p), ends = set_upair(a,b), interior = set_difference(trace, ends);
  Symbol meet = set_intersect2(j, trace), q = set_subset_witness(meet, ends), h = both(g, set_in(q, meet));
  Theorem parts = fol_rewrite(logic_and_right(logic_assume(h)), set_intersection_membership(q, j, trace));
  Symbol test = both(h, neg(set_in(q, ends)));
  Theorem onOpen = fol_rewrite_reverse(conjoin(logic_weaken(test, logic_and_right(parts)), logic_and_right(logic_assume(test))),
                                        set_difference_membership(q, trace, ends));
  Theorem onW = sub_at(q, interior, w, interiorIn, onOpen);
  Theorem offW = set_disjoint_member(j, w, q, logic_weaken(test, jDisjoint), logic_weaken(test, logic_and_left(parts)));
  Theorem inEnds = topology_negate_after_contradiction(no_member(onW, offW));
  inEnds = fol_rewrite(inEnds, proof_equation_symm(proof_instantiate(boolean.involution, set_in(q, ends), Y)));
  Theorem upper = set_subset_intro(meet, ends, logic_curry(inEnds));
  q = set_subset_witness(ends, meet);
  h = both(g, set_in(q, ends));
  Theorem choice = logic_and_right(logic_assume(h));
  Theorem onJ = any_endpoint_member(q,a,b,j,choice,logic_and_left(endpoints),logic_and_right(endpoints));
  Theorem aOn = endpoint_arc_member(p,0,a,eq_under(g,a)), bOn = endpoint_arc_member(p,1,b,eq_under(g,b));
  Theorem onP = any_endpoint_member(q,a,b,trace,choice,aOn,bOn);
  Theorem lower = set_subset_intro(ends,meet,logic_curry(intersect_member(q,j,trace,onJ,onP)));
  return fol_rewrite(conjoin(upper, lower), set_extensionality(meet, ends));
}

static Theorem old_side_disjoint_boundary(Symbol j, Symbol w, Symbol ambient, Theorem sub) {
  Symbol g = get_thm(sub)->x;
  Theorem def = set_disjoint_definition(w,j);
  Symbol all = get_thm(def)->f, q = fol_witness(all,false);
  ThmBody atPoint = topology_application(get_thm(fol_evaluate(q, fol_body(all,false)))->f, boolean.Impl);
  Symbol h = both(g, atPoint.x);
  Theorem fromW = topology_matched(logic_and_right(logic_assume(h)), set_in(q,w));
  Theorem there = sub_at(q,w,ambient,sub,fromW);
  Theorem excludes = logic_and_right(fol_rewrite(there, topology_complement_member(q,j)));
  Theorem apart = fol_all_intro(all, logic_curry(topology_matched(excludes, atPoint.y)));
  apart = fol_rewrite_reverse(apart, def);
  return fol_rewrite(apart, set_disjoint_symmetric(w,j));
}

typedef struct {
  Symbol oldTrace, ear, oldAmbient, newAmbient, region, root, endpoints;
  Theorem oldOpen, newOpen, newSubset, endpointsOnOld, interiorInRegion;
} FaceCut;

static Theorem difference_in_new(const FaceCut *c, bool selected, Symbol z, Theorem member) {
  Symbol cut = image(c->ear), g = get_thm(member)->x, w = c->region, old = c->oldTrace;
  Theorem parts = selected ? fol_rewrite(member, set_difference_membership(z,w,cut))
                           : fol_rewrite(member, set_difference_membership(z,c->oldAmbient,w));
  Theorem inOldAmbient = logic_and_left(parts), offCut;
  if (selected) {
    Theorem sub = logic_from_truth(g, topology_truth("path-component-subset", c->root, c->oldAmbient));
    inOldAmbient = sub_at(z,w,c->oldAmbient,sub,inOldAmbient);
    offCut = logic_and_right(parts);
  }
  Theorem oldPoint = fol_rewrite(inOldAmbient, topology_complement_member(z,old));
  if (!selected) {
    Symbol checked = both(g, set_in(z,cut)), offEndsGuard = both(checked,set_in(z,c->endpoints));
    ThmBody ends = topology_application(c->endpoints, sets.Upair);
    Theorem atEnds = logic_weaken(offEndsGuard, c->endpointsOnOld);
    Theorem hit = any_endpoint_member(z,ends.x,ends.y,old,logic_and_right(logic_assume(offEndsGuard)),
                                      logic_and_left(atEnds),logic_and_right(atEnds));
    Theorem offEnds = topology_negate_after_contradiction(no_member(hit,logic_weaken(offEndsGuard,logic_and_right(oldPoint))));
    Theorem onOpen = fol_rewrite_reverse(conjoin(logic_and_right(logic_assume(checked)),offEnds),
                                        set_difference_membership(z,cut,c->endpoints));
    Theorem inW = sub_at(z,set_difference(cut,c->endpoints),w,c->interiorInRegion,onOpen);
    offCut = topology_negate_after_contradiction(no_member(inW,logic_weaken(checked,logic_and_right(parts))));
  }
  Theorem off = fol_rewrite_reverse(conjoin(logic_and_right(oldPoint),offCut),bool_not_or(set_in(z,old),set_in(z,cut)));
  off = fol_rewrite_reverse(off,proof_diagonal_congruence(boolean.Not,set_union2_membership(z,old,cut)));
  return in_complement(z,set_union2(old,cut),logic_and_left(oldPoint),off);
}

static Theorem ambient_piece_subset(const FaceCut *c, bool selected, Symbol g) {
  Symbol from = selected ? set_difference(c->region,image(c->ear)) : set_difference(c->oldAmbient,c->region);
  Symbol p = set_subset_witness(from,c->newAmbient), h = both(g,set_in(p,from));
  Theorem member = difference_in_new(c,selected,p,logic_and_right(logic_assume(h)));
  return set_subset_intro(from,c->newAmbient,logic_curry(member));
}

static Theorem unaffected_components(const FaceCut *c, Symbol all, Symbol g) {
  Symbol p = fol_witness(all,false), ambient = c->oldAmbient, next = c->newAmbient;
  ThmBody claim = topology_application(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,claim.x), rest = set_difference(ambient,c->region), comp = require_path_component(topology_state);
  Theorem member = topology_matched(logic_and_right(logic_assume(h)),set_in(p,rest));
  Theorem parts = fol_rewrite(member,set_difference_membership(p,ambient,c->region));
  Theorem offW = logic_and_right(parts);
  Symbol old = term(comp,p,ambient), current = term(comp,p,next);
  Theorem sub = topology_implication("path-component-outside",pair(c->root,p),ambient,offW);
  Theorem newAmbient = ambient_piece_subset(c,false,g);
  Theorem widened = topology_subset_chain(old,rest,next,sub,logic_weaken(h,newAmbient));
  Theorem typed = open_typed(ambient,logic_weaken(h,c->oldOpen));
  Theorem typeP = sub_at(p,ambient,require_complex_set(topology_state),typed,logic_and_left(parts));
  Theorem self = topology_implication("path-component-self",p,ambient,conjoin(typeP,logic_and_left(parts)));
  Theorem pathConnected = topology_implication("path-component-path-connected",p,ambient,typed);
  Theorem intoNew = topology_implication("path-connected-subset-component",pair(p,old),next,
                                          conjoin(pathConnected,conjoin(widened,self)));
  Theorem intoOld = topology_implication("path-component-monotone",pair(next,ambient),p,logic_weaken(h,c->newSubset));
  Theorem result = fol_rewrite(conjoin(intoOld,intoNew),set_extensionality(current,old));
  return fol_all_intro(all,logic_curry(topology_matched(result,claim.y)));
}

static Theorem new_region_roots(const FaceCut *c, Region piece, Symbol boundary, Symbol all,
                                Theorem subset, Theorem closureEq, Theorem boundaryIncluded) {
  Symbol p = fol_witness(all,false), g = get_thm(subset)->x;
  ThmBody claim = topology_application(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,claim.x), total = set_union2(c->oldTrace,image(c->ear));
  Theorem mon = topology_implication("plane-complement-antitone",boundary,total,boundaryIncluded);
  Theorem cap = closure_cap(piece.set,boundary,c->newAmbient,closureEq,mon);
  Theorem eq = common_open_component(p,c->newAmbient,piece,logic_weaken(h,c->newOpen),subset,
                                     logic_and_right(logic_assume(h)),cap);
  return fol_all_intro(all,logic_curry(topology_matched(eq,claim.y)));
}

static Theorem drawn_face_crosscut_with_arcs(bool supplied) {
  const char *crosscut = supplied ? "jordan-crosscut-with-boundary-arcs" : "jordan-crosscut";
  const char *deps[] = {"jordan-region-side", crosscut, "arc-compact", "compact-closed",
    "open-intersection", "open-region-path-component", "plane-complement-antitone", "curve-endpoints",
    "path-component-self", "path-component-open", "path-component-connected", "path-component-subset",
    "path-component-outside", "path-component-monotone", "path-component-path-connected", "path-connected-subset-component"};
  ThetaScopes scopes;
  theta_scopes(&scopes, deps, sizeof deps / sizeof *deps);
  ThmBody statement = law(supplied ? "drawn-face-crosscut-with-boundary-arcs" : "drawn-face-crosscut");
  Symbol g = statement.x, input = supplied ? fst(X) : X;
  Symbol old = fst(input), f = fst(snd(input)), p = snd(snd(input)), j = image(f), earTrace = image(p);
  Symbol ambient = outside(old), allTrace = set_union2(old,earTrace), next = outside(allTrace);
  Symbol w = term(require_path_component(topology_state),Y,ambient), a = at(p,0), b = at(p,1), ends = set_upair(a,b);
  Theorem hypothesis = logic_assume(g), given = supplied ? logic_and_left(hypothesis) : hypothesis;
  Theorem closed = logic_and_left(given), data = logic_and_right(given);
  Theorem root = topology_matched(logic_and_left(data), set_in(Y,ambient));
  data = logic_and_right(data);
  Theorem simple = logic_and_left(data);
  data = logic_and_right(data);
  Theorem bound = topology_matched(logic_and_left(data),set_subset(j,old));
  data = logic_and_right(data);
  Theorem cl = logic_and_left(data);
  data = logic_and_right(data);
  Theorem arc = logic_and_left(data), contact = logic_and_right(data);
  Theorem endpoints = topology_matched(logic_and_left(contact),both(set_in(a,j),set_in(b,j)));
  Theorem interior = logic_and_right(contact);
  Theorem open = logic_and_right(fol_rewrite(closed,topology_opened(require_plane_closed(topology_state),old,old)));
  Theorem typed = open_typed(ambient,open);
  Theorem rootTyped = sub_at(Y,ambient,require_complex_set(topology_state),typed,root);
  Theorem self = topology_implication("path-component-self",Y,ambient,conjoin(rootTyped,root));
  Theorem regionOpen = topology_implication("path-component-open",Y,ambient,open);
  Theorem regionConn = topology_implication("path-component-connected",Y,ambient,typed);
  Theorem nonempty = set_member_nonempty(w,Y,self);
  Theorem sub = logic_from_truth(g,topology_truth("path-component-subset",Y,ambient));
  Theorem jOutside = topology_implication("plane-complement-antitone",j,old,bound);
  Theorem wSubset = topology_subset_chain(w,ambient,outside(j),sub,jOutside);
  Theorem away = old_side_disjoint_boundary(j,w,outside(j),wSubset);
  Theorem intContact = crosscut_endpoint_contact(j,p,a,b,w,away,interior,endpoints);
  Theorem side = topology_implication("jordan-region-side",f,w,
      conjoin(simple,three(regionOpen,regionConn,three(nonempty,wSubset,cl))));
  Symbol other;
  Theorem sides = choose(side,&other);
  Theorem premise = conjoin(simple,conjoin(sides,three(arc,intContact,interior)));
  Symbol witness, children, cutArcs;
  Theorem decomposition, cutEnds, tail;
  if (supplied) {
    cutArcs = snd(X);
    Theorem prescribed = logic_and_right(hypothesis);
    decomposition = logic_and_left(prescribed);
    cutEnds = logic_and_right(prescribed);
    tail = choose(topology_implication(crosscut,pair(pair(f,p),cutArcs),pair(w,other),
                                       conjoin(premise,prescribed)),&witness);
    children = witness;
  } else {
    Theorem records = choose(topology_implication(crosscut,pair(f,p),pair(w,other),premise),&witness);
    cutArcs = fst(witness);
    children = snd(witness);
    decomposition = logic_and_left(records);
    cutEnds = logic_and_left(logic_and_right(records));
    tail = logic_and_right(logic_and_right(records));
  }
  Symbol before = set_difference(w,earTrace);
  Theorem two = logic_and_left(tail), bounds = logic_and_right(logic_and_right(tail));
  Partition pieces = read_partition(before,children,two);
  Theorem earOpen = closed_outside(earTrace,compact_arc(p,arc));
  Theorem newOpen = topology_implication("open-intersection",ambient,outside(earTrace),conjoin(open,earOpen));
  Theorem exterior = complement_union(old,earTrace,g);
  newOpen = rewrite(newOpen,fol_predicate_congruence(logic_eq_symmetry(exterior),
                                         unary(require_plane_open(topology_state),context.Bvar0)));
  Theorem smaller = topology_implication("plane-complement-antitone",old,allTrace,
                                          in_union_bound(old,earTrace,false,g));
  Theorem inOld = conjoin(sub_at(a,j,old,bound,logic_and_left(endpoints)),sub_at(b,j,old,bound,logic_and_right(endpoints)));
  FaceCut c = {old,p,ambient,next,w,Y,ends,open,newOpen,smaller,inOld,interior};
  Theorem beforeInNew = ambient_piece_subset(&c,true,g);
  Theorem raw = fol_rewrite(decomposition,topology_opened(require_arc_decomposition(topology_state),j,cutArcs));
  Theorem unionEq = logic_and_left(logic_and_right(logic_and_right(raw)));
  Symbol traces[2] = {image(fst(cutArcs)),image(snd(cutArcs))};
  Symbol witnessBody = get_thm(fol_evaluate(witness,fol_body(statement.y,true)))->f;
  for (unsigned i = 0; i < (supplied ? 2U : 4U); ++i)
    witnessBody = topology_application(witnessBody,boolean.And).y;
  ThmBody last = topology_application(witnessBody,boolean.And), bothRoots = topology_application(last.x,boolean.And);
  Symbol roots[2] = {bothRoots.x,bothRoots.y};
  Theorem results[2];
  Theorem addEar = in_union_bound(old,earTrace,true,g);
  Theorem addOld = in_union_bound(old,earTrace,false,g);
  Theorem jInFull = topology_subset_chain(j,old,allTrace,bound,addOld);
  for (unsigned i = 0; i < 2; ++i) {
    Region piece = pieces.side[i];
    Symbol childTrace = traces[i], boundary = set_union2(childTrace,earTrace);
    Theorem pieceBound = topology_subset_chain(piece.set,before,next,partition_subset(&pieces,i,g),beforeInNew);
    Theorem inJ = rewrite(in_union_bound(traces[0],traces[1],i != 0,g),
                          topology_guarded_argument(sets.Subset,unionEq,childTrace,true));
    Theorem inFull = topology_subset_chain(childTrace,j,allTrace,inJ,jInFull);
    Theorem boundaryIncluded = bool_implication_transitive(conjoin(inFull,addEar),set_union_subset(childTrace,earTrace,allTrace));
    results[i] = new_region_roots(&c,piece,boundary,roots[i],pieceBound,
                                  i ? logic_and_right(bounds) : logic_and_left(bounds),boundaryIncluded);
  }
  Theorem untouched = unaffected_components(&c,last.y,g);
  Theorem resultData = conjoin(two,conjoin(bounds,conjoin(conjoin(results[0],results[1]),untouched)));
  if (!supplied)
    resultData = conjoin(decomposition,conjoin(cutEnds,resultData));
  Theorem result = fol_exists_intro(statement.y,witness,resultData);
  theta_end(&scopes);
  return result;
}

static Theorem drawn_face_crosscut(void) { return drawn_face_crosscut_with_arcs(false); }
static Theorem drawn_face_crosscut_with_boundary_arcs(void) { return drawn_face_crosscut_with_arcs(true); }
