#include "prover/topology/internal.h"
#include "prover/jordan/subarc-internal.h"
#include "prover/four-color/theorems.h"
#include "prover/four-color/color-bits.h"
#include "prover/arithmetic/linear.h"
#include "prover/lists/theorems.h"
#include "definitions/four-color/four-color.h"
#include "definitions/four-color/assembly.h"
#include "definitions/four-color/contracts.h"
#include "definitions/numerals.h"
#include "definitions/jordan/curve-chains.h"
#include "definitions/jordan/drawn-paths.h"
#include "definitions/jordan/drawn-faces.h"
#include "definitions/jordan/drawn-maps.h"
#include "definitions/jordan/complementary-arcs.h"
#include "definitions/four-color/finitary.h"
#include "definitions/four-color/occurrence-cone.h"
#include "definitions/four-color/replacements.h"
#include "definitions/four-color/walkup.h"

Theorem four_color_ordinal_literal_member(DefinitionState *,unsigned,unsigned);
Theorem four_color_ordinal_literal_natural(DefinitionState *,unsigned);

typedef struct {
  Symbol graph, embedding, vertices, edges, positions, arcs;
  Theorem proof, simple, injective, positionDomain, positionFunction;
  Theorem edgeArcs, vertexContacts, edgeContacts;
} Drawing;

static Symbol pair(Symbol a, Symbol b) { return term(boolean.Pair,a,b); }
static Symbol both(Symbol a, Symbol b) { return term(boolean.And,a,b); }
static Symbol neg(Symbol p) { return unary(boolean.Not,p); }
static Symbol fst(Symbol p) { return unary(boolean.P0,p); }
static Symbol snd(Symbol p) { return unary(boolean.P1,p); }
static Symbol image(Symbol f) { return unary(require_curve_image(topology_state),f); }
static Symbol at(Symbol f, Symbol i) { return term(require_graph_apply(topology_state),f,i); }
static Theorem conjoin(Theorem a, Theorem b) { return bool_implications_conjoin(a,b); }
static Theorem eq_under(Symbol g, Symbol a) { return topology_exact_under(g,proof_refl(a)); }
static Theorem rewrite(Theorem fact, Theorem eq) { return fol_eq_rewrite_bounded(fact,eq,NULL); }
static Theorem apply(Theorem fact, Theorem rule) {
  rule = proof_equation(rule);
  ThmBody shape = topology_application(get_thm(rule)->f,boolean.Impl);
  return logic_apply(logic_from_truth(get_thm(fact)->x,rule),topology_matched(fact,shape.x));
}
static Theorem sub_at(Symbol p, Symbol a, Symbol b, Theorem sub, Theorem inA) {
  return topology_subset_member(p,a,b,logic_weaken(get_thm(inA)->x,sub),inA);
}
static Theorem replace_set(Symbol p, Theorem inSet, Theorem eq) {
  return rewrite(inSet,topology_guarded_argument(sets.In,eq,p,true));
}
static Theorem refute(Theorem yes, Theorem no) {
  return logic_contradiction(yes,topology_matched(no,neg(get_thm(yes)->y)),boolean.False);
}
static Theorem neg_eq_flip(Symbol a, Symbol b, Theorem off) {
  return fol_rewrite(off,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(a,b)));
}
static Theorem resolve_second(Symbol p, Symbol a, Symbol b, Theorem member, Theorem offFirst) {
  Theorem choices = fol_rewrite(member,set_upair_membership(p,a,b));
  Symbol g = get_thm(choices)->x, ap = eq_value(p,a), bp = eq_value(p,b), h = both(g,ap);
  Theorem first = logic_contradiction(logic_and_right(logic_assume(h)),logic_weaken(h,offFirst),bp);
  Theorem second = logic_and_right(logic_assume(both(g,bp)));
  return logic_or_cases(choices,first,second);
}
static Drawing drawing_view(Symbol graph, Symbol embedding, Theorem proof) {
  Symbol op = require_plane_graph_embedding(topology_state), pos = fst(embedding), arcs = snd(embedding);
  Theorem definitions = fol_rewrite(proof,topology_opened(op,graph,embedding));
  Theorem data = logic_and_right(definitions), properties = logic_and_left(data);
  Theorem injective = logic_and_left(properties), domain = logic_and_left(logic_and_right(properties));
  Theorem posDef = topology_opened(require_injective_function(topology_state),pos,pos);
  Theorem fn = logic_and_left(fol_rewrite(injective,posDef));
  Theorem edges = logic_and_right(logic_and_right(data)), incidence = logic_and_right(edges);
  return (Drawing){graph,embedding,fst(graph),snd(graph),pos,arcs,proof,logic_and_left(definitions),injective,domain,fn,
                   logic_and_left(edges),logic_and_left(incidence),logic_and_right(incidence)};
}

/* The restriction of the position graph to any subset of its domain has
 * range equal to the positional image of that subset. */
static Theorem position_range(const Drawing *v, Symbol set, Theorem subset) {
  Symbol g = get_thm(subset)->x, pos = v->positions, body = at(ctx_lift(pos),context.Bvar0);
  Theorem domain = logic_weaken(g,v->positionDomain);
  Theorem realSubset = rewrite(subset,topology_guarded_argument(sets.Subset,logic_eq_symmetry(domain),set,true));
  FolFold views[2];
  fol_unfold_begin(&views[0],require_function(topology_state));
  fol_unfold_begin(&views[1],require_function_domain(topology_state));
  Theorem rule = proof_equation(fun_restrict_image(pos,set,body));
  ThmBody implication = topology_application(get_thm(rule)->f,boolean.Impl);
  Symbol agreement = topology_application(topology_application(implication.x,boolean.And).y,boolean.And).y;
  Symbol q = fol_witness(agreement,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(q,fol_body(agreement,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x);
  Theorem evaluation = topology_opened(require_graph_apply(topology_state),pos,q);
  Theorem same = topology_matched(topology_exact_under(h,proof_symm(evaluation)),row.y);
  Theorem universal = fol_all_intro(agreement,logic_curry(same));
  Theorem limit = apply(conjoin(logic_weaken(g,v->positionFunction),conjoin(realSubset,universal)),rule);
  Symbol graphOp = require_function_graph(topology_state);
  Theorem definition = topology_opened(graphOp,set,body);
  Theorem graphEq = topology_equal_chain(limit,topology_exact_under(g,proof_symm(definition)));
  Theorem imageEq = fol_object_congruence(graphEq,fun_image(context.Bvar0));
  Theorem range = topology_exact_truth(fun_graph_range(topology_state,set,body));
  Symbol restriction = term(require_graph_restrict(topology_state),pos,set);
  Symbol imageOp = require_function_image(topology_state);
  Theorem rangeDef = topology_opened(imageOp,restriction,restriction);
  Theorem restrictionDef = topology_opened(require_graph_restrict(topology_state),pos,set);
  rangeDef = topology_chain(rangeDef,proof_congruence(sets.Image,restrictionDef,proof_refl(snd(context.Bvar0))));
  Theorem result = topology_equal_chain(topology_exact_under(g,rangeDef),
      topology_equal_chain(imageEq,topology_exact_under(g,range)));
  fol_fold_end(&views[1]);
  fol_fold_end(&views[0]);
  return result;
}

static Theorem position_apart(const Drawing *v, Symbol u, Symbol w, Theorem uIn, Theorem wIn, Theorem apart) {
  Symbol g = get_thm(apart)->x, p = v->positions, condition = eq_value(at(p,u),at(p,w));
  Symbol h = both(g,condition);
  Theorem domain = logic_eq_symmetry(logic_weaken(h,v->positionDomain));
  Theorem left = replace_set(u,logic_weaken(h,uIn),domain), right = replace_set(w,logic_weaken(h,wIn),domain);
  Symbol rawOperators[] = {require_function(topology_state),require_injective_function(topology_state),
                          require_function_domain(topology_state),require_graph_apply(topology_state)};
  FolFold views[4];
  for (unsigned i = 0; i < 4; ++i)
    fol_unfold_begin(&views[i],rawOperators[i]);
  Theorem equal = apply(conjoin(logic_weaken(h,v->injective),conjoin(conjoin(left,right),logic_and_right(logic_assume(h)))),
                        fun_injective_values(p,u,w));
  for (unsigned i = 4; i > 0; --i)
    fol_fold_end(&views[i-1]);
  return topology_negate_after_contradiction(refute(equal,logic_weaken(h,apart)));
}

typedef struct { FolFold base[12], extra[19]; } DrawnScopes;
static void drawn_scopes(DrawnScopes *s) {
  topology_uniform_scopes(s->base);
  FolOperator operators[] = {
    {require_plane_arc(topology_state),0,1},{require_graph_apply(topology_state),0,2},
    {require_curve_image(topology_state),0,1},{require_reversed_curve(topology_state),0,1},
    {require_function(topology_state),0,1},{require_function_graph(topology_state),2,2},
    {require_function_image(topology_state),0,1},{require_function_domain(topology_state),0,1},
    {require_graph_restrict(topology_state),0,2},{require_injective_function(topology_state),0,1},
    {require_plane_graph_embedding(topology_state),0,2},{require_oriented_drawn_edge(topology_state),0,2},
    {require_drawn_vertex_path(topology_state),0,2},{require_graph_injective_on(topology_state),0,2},
    {require_drawn_path_trace(topology_state),0,2},{require_natural(topology_state),0,1},
    {require_successor(topology_state),0,1},{require_natural_successor(topology_state),0,1},
    {require_curve_chain_trace(topology_state),0,2}};
  fol_operators_begin(s->extra,sizeof operators/sizeof *operators,operators);
}
static void drawn_end(DrawnScopes *s) {
  fol_operators_end(s->extra,sizeof s->extra/sizeof *s->extra);
  topology_uniform_end(s->base);
}
static ThmBody law(const char *name) {
  Symbol c = definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
}

static Theorem drawn_edge_orientation(void) {
  const char *deps[] = {"arc-reversed","reversed-endpoints","reversed-image"};
  for (unsigned i = 0; i < sizeof deps / sizeof *deps; ++i)
    require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  ThmBody statement = law("drawn-edge-orientation");
  Symbol g = statement.x, u = fst(Y), v = snd(Y), e = set_upair(u,v);
  Theorem facts = logic_assume(g), tail = logic_and_right(facts);
  Drawing d = drawing_view(fst(X),snd(X),logic_and_left(facts));
  Theorem inEdgeSet = topology_matched(logic_and_left(tail),set_in(e,d.edges));
  Theorem vertices = topology_matched(logic_and_left(logic_and_right(tail)),both(set_in(u,d.vertices),set_in(v,d.vertices)));
  Theorem apart = topology_matched(logic_and_right(logic_and_right(tail)),neg(eq_value(u,v)));
  Symbol left = at(d.positions,u), right = at(d.positions,v), f = at(d.arcs,e);
  Symbol first = at(f,boolean.False), last = at(f,boolean.True);
  Theorem drawing = fol_apply_bounded(fol_all_eliminate(d.edgeArcs,e),inEdgeSet,NULL);
  Theorem asArc = logic_and_left(drawing);
  Theorem sub = bool_implication_transitive(vertices,set_upair_subset(u,v,d.vertices));
  Theorem ranges = position_range(&d,e,sub);
  Symbol body = at(ctx_lift(d.positions),context.Bvar0);
  Theorem staticEq = topology_chain(set_image_upair(u,v,body),
      proof_congruence(sets.Upair,fol_value(u,body),fol_value(v,body)));
  Theorem endEq = topology_equal_chain(logic_and_right(drawing),
                                      topology_equal_chain(ranges,topology_exact_under(g,staticEq)));
  Theorem different = position_apart(&d,u,v,logic_and_left(vertices),logic_and_right(vertices),apart);
  Symbol tested = eq_value(first,left), rev = unary(require_reversed_curve(topology_state),f);
  Theorem cases = logic_from_truth(g,proof_symm(bool_or_complement(tested))), alternatives[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol h = both(g,i ? neg(tested) : tested);
    Theorem caseFact = logic_and_right(logic_assume(h)), eqEnds = logic_weaken(h,endEq);
    Theorem start, stop, arc, traceEq;
    if (!i) {
      start = caseFact;
      Symbol reverseCase = both(h,eq_value(right,first));
      Theorem eq = topology_equal_chain(logic_and_right(logic_assume(reverseCase)),logic_weaken(reverseCase,start));
      Theorem contrary = neg_eq_flip(left,right,logic_weaken(reverseCase,different));
      Theorem avoid = topology_negate_after_contradiction(refute(eq,contrary));
      Theorem member = subarc_pair_member(right,left,right,eq_under(h,right),true);
      member = replace_set(right,member,logic_eq_symmetry(eqEnds));
      stop = logic_eq_symmetry(resolve_second(right,first,last,member,avoid));
      arc = logic_weaken(h,asArc);
      traceEq = eq_under(h,image(f));
    } else {
      Theorem member = subarc_pair_member(first,first,last,eq_under(h,first),false);
      member = replace_set(first,member,eqEnds);
      Theorem firstRight = resolve_second(first,left,right,member,caseFact);
      Theorem leftMember = subarc_pair_member(left,left,right,eq_under(h,left),false);
      leftMember = replace_set(left,leftMember,logic_eq_symmetry(eqEnds));
      Theorem lastLeft = logic_eq_symmetry(resolve_second(left,first,last,leftMember,neg_eq_flip(first,left,caseFact)));
      Theorem ends = logic_from_truth(h,topology_truth("reversed-endpoints",f,f));
      start = topology_equal_chain(logic_and_left(ends),lastLeft);
      stop = topology_equal_chain(logic_and_right(ends),firstRight);
      arc = topology_implication("arc-reversed",f,f,logic_weaken(h,asArc));
      traceEq = logic_from_truth(h,topology_truth("reversed-image",f,f));
    }
    Theorem selected = bool_implication_transitive(caseFact,topology_paste_selection(tested,f,rev,!i));
    selected = topology_equal_chain(topology_exact_under(h,topology_opened(require_oriented_drawn_edge(topology_state),d.embedding,Y)),selected);
    arc = rewrite(arc,fol_predicate_congruence(logic_eq_symmetry(selected),unary(require_plane_arc(topology_state),context.Bvar0)));
    start = topology_equal_chain(topology_guarded_argument(require_graph_apply(topology_state),selected,boolean.False,false),start);
    stop = topology_equal_chain(topology_guarded_argument(require_graph_apply(topology_state),selected,boolean.True,false),stop);
    traceEq = topology_equal_chain(fol_object_congruence(selected,image(context.Bvar0)),traceEq);
    alternatives[i] = topology_matched(conjoin(arc,conjoin(conjoin(start,stop),traceEq)),statement.y);
  }
  Theorem result = logic_or_cases(cases,alternatives[0],alternatives[1]);
  drawn_end(&scopes);
  return result;
}

typedef struct {
  Drawing drawing;
  Symbol n, seq, indices, vertices, family, familyBody;
  Theorem natural, indexNatural, injective, vertexFacts, edgeFacts;
} DrawnPath;
typedef struct {
  Symbol index, next, u, v, edge, curve;
  Theorem edgeIndexIn, indexIn, nextIn, edgeIn, arc, start, end, traceEq, join;
} DrawnPiece;

static Symbol step_index(Symbol i) { return unary(require_natural_successor(topology_state),i); }
static Symbol succ_index(Symbol i) { return unary(require_successor(topology_state),i); }
static Theorem member_not_equal(Symbol a, Symbol b, Theorem contains) {
  Symbol g = get_thm(contains)->x, h = both(g,eq_value(a,b));
  Theorem in = rewrite(logic_weaken(h,contains),
      topology_guarded_argument(sets.In,logic_and_right(logic_assume(h)),b,false));
  Theorem no = logic_from_truth(h,topology_walk_set_truth("membership-irreflexive",b,b));
  return topology_negate_after_contradiction(refute(in,no));
}
static Theorem different_vertices(const DrawnPath *p, Symbol i, Symbol j, Theorem first, Theorem last, Theorem different) {
  Symbol a = at(p->seq,i), b = at(p->seq,j), g = get_thm(different)->x, h = both(g,eq_value(a,b));
  Theorem arguments = conjoin(logic_weaken(h,first),logic_weaken(h,last));
  Theorem statement = fol_all_eliminate(logic_weaken(h,p->injective),pair(i,j));
  Theorem implication = fol_apply_bounded(statement,arguments,NULL);
  Symbol need = topology_application(get_thm(implication)->y,boolean.Impl).x;
  Theorem result = logic_apply(implication,topology_matched(logic_and_right(logic_assume(h)),need));
  return topology_negate_after_contradiction(refute(result,logic_weaken(h,different)));
}
static Theorem ordinal_transitive(Symbol n, Theorem natural) {
  Symbol nat = require_natural(topology_state), ord = require_ordinal(topology_state);
  Theorem ordinal = logic_and_left(fol_rewrite(natural,topology_opened(nat,n,n)));
  return logic_and_left(fol_rewrite(ordinal,topology_opened(ord,n,n)));
}
static Theorem index_inside_after(Symbol i, Theorem natural) {
  Symbol g = get_thm(natural)->x;
  Theorem law = topology_exact_truth(topology_walk_set_truth("successor-membership",i,i));
  Theorem in = fol_rewrite_reverse(logic_or_intro(eq_under(g,i),set_in(i,i),true),law);
  return replace_set(i,in,logic_eq_symmetry(topology_walk_next_as_successor(i,natural)));
}
static DrawnPiece path_piece(const DrawnPath *p, Symbol i, Theorem inIndex) {
  Symbol h = get_thm(inIndex)->x, j = step_index(i), v = p->seq;
  Theorem indicesNat = logic_weaken(h,p->indexNatural), member[2];
  topology_finite_index_bounds(p->indices,i,indicesNat,inIndex,&member[0],&member[1]);
  member[0] = topology_matched(member[0],set_in(i,p->vertices));
  member[1] = topology_matched(member[1],set_in(j,p->vertices));
  Theorem vertices = logic_weaken(h,p->vertexFacts), uIn = fol_apply_bounded(fol_all_eliminate(vertices,i),member[0],NULL);
  Theorem vIn = fol_apply_bounded(fol_all_eliminate(vertices,j),member[1],NULL);
  Theorem idxNat = topology_walk_set_apply("nat-member",p->indices,i,conjoin(indicesNat,inIndex));
  Theorem distinct = member_not_equal(i,j,index_inside_after(i,idxNat));
  Theorem apart = different_vertices(p,i,j,member[0],member[1],distinct);
  Theorem edge = fol_apply_bounded(fol_all_eliminate(logic_weaken(h,p->edgeFacts),i),inIndex,NULL);
  Symbol tail = at(v,i), head = at(v,j), original = set_upair(tail,head), endpoints = pair(tail,head);
  Theorem oriented = topology_implication("drawn-edge-orientation",pair(p->drawing.graph,p->drawing.embedding),endpoints,
      conjoin(logic_weaken(h,p->drawing.proof),conjoin(edge,conjoin(conjoin(uIn,vIn),apart))));
  Theorem values = topology_finite_label_value(p->indices,p->familyBody,i,inIndex);
  Symbol graph = require_graph_apply(topology_state), f = at(p->family,i), orientation = term(require_oriented_drawn_edge(topology_state),p->drawing.embedding,endpoints);
  Theorem familyValue = topology_matched(values,eq_value(f,orientation));
  Theorem arcs = rewrite(logic_and_left(oriented),fol_predicate_congruence(logic_eq_symmetry(familyValue),unary(require_plane_arc(topology_state),context.Bvar0)));
  Theorem rest = logic_and_right(oriented), ends = logic_and_left(rest);
  Theorem firstEq = topology_equal_chain(topology_guarded_argument(graph,familyValue,boolean.False,false),logic_and_left(ends));
  Theorem lastEq = topology_equal_chain(topology_guarded_argument(graph,familyValue,boolean.True,false),logic_and_right(ends));
  Theorem traceEq = topology_equal_chain(fol_object_congruence(familyValue,image(context.Bvar0)),logic_and_right(rest));
  return (DrawnPiece){i,j,tail,head,original,f,inIndex,member[0],member[1],edge,arcs,firstEq,lastEq,traceEq,0};
}

/* The later edge's terminal vertex cannot be on any earlier edge. Thus
 * distinct-edge contact in the supplied drawing is confined to the join. */
static Theorem earlier_contact(const DrawnPath *p, const DrawnPiece *prior, const DrawnPiece *piece,
                               Symbol q, Theorem onPrior, Theorem onPiece, Theorem earlier) {
  const Drawing *d = &p->drawing;
  Symbol g = get_thm(earlier)->x, i = prior->index, j = piece->index, last = piece->next;
  Theorem jNat = topology_walk_set_apply("nat-member",p->vertices,j,conjoin(
      topology_walk_set_apply("nat-successor",p->indices,p->indices,logic_weaken(g,p->indexNatural)),piece->indexIn));
  Theorem oldIndex, nextIndex;
  topology_finite_index_bounds(j,i,jNat,earlier,&oldIndex,&nextIndex);
  Theorem eq = logic_eq_symmetry(topology_walk_next_as_successor(j,jNat));
  oldIndex = replace_set(i,oldIndex,eq);
  nextIndex = replace_set(prior->next,nextIndex,eq);
  Theorem different[2];
  different[0] = different_vertices(p,last,i,piece->nextIn,prior->indexIn,neg_eq_flip(i,last,member_not_equal(i,last,oldIndex)));
  different[1] = different_vertices(p,last,prior->next,piece->nextIn,prior->nextIn,
      neg_eq_flip(prior->next,last,member_not_equal(prior->next,last,nextIndex)));
  Symbol a = prior->edge, b = piece->edge;
  Theorem off = fol_rewrite_reverse(conjoin(different[0],different[1]),bool_not_or(eq_value(piece->v,prior->u),eq_value(piece->v,prior->v)));
  off = fol_rewrite_reverse(off,proof_diagonal_congruence(boolean.Not,set_upair_membership(piece->v,prior->u,prior->v)));
  Theorem endOn = subarc_pair_member(piece->v,piece->u,piece->v,eq_under(g,piece->v),true);
  Symbol h = both(g,eq_value(a,b));
  Theorem equalEdge = logic_eq_symmetry(logic_and_right(logic_assume(h)));
  Theorem contradiction = refute(replace_set(piece->v,logic_weaken(h,endOn),equalEdge),logic_weaken(h,off));
  Theorem distinct = topology_negate_after_contradiction(contradiction);
  Symbol aTrace = image(at(d->arcs,a)), bTrace = image(at(d->arcs,b)), intersection = set_intersect2(a,b);
  Theorem paired = conjoin(conjoin(prior->edgeIn,piece->edgeIn),distinct);
  Theorem contact = fol_apply_bounded(fol_all_eliminate(logic_weaken(g,d->edgeContacts),pair(a,b)),paired,NULL);
  Theorem atPoint = fol_rewrite_reverse(conjoin(onPrior,onPiece),set_intersection_membership(q,aTrace,bTrace));
  Symbol restriction = term(require_graph_restrict(topology_state),d->positions,intersection);
  Symbol pointSet = unary(require_function_image(topology_state),restriction);
  Theorem inImage = sub_at(q,set_intersect2(aTrace,bTrace),pointSet,contact,atPoint);
  Symbol w = set_subset_witness(intersection,d->vertices), k = both(g,set_in(w,intersection));
  Theorem wIn = logic_and_right(fol_rewrite(logic_and_right(logic_assume(k)),set_intersection_membership(w,a,b)));
  Theorem lastOn = fol_apply_bounded(fol_all_eliminate(logic_weaken(k,p->vertexFacts),last),logic_weaken(k,piece->nextIn),NULL);
  Theorem firstOn = fol_apply_bounded(fol_all_eliminate(logic_weaken(k,p->vertexFacts),j),logic_weaken(k,piece->indexIn),NULL);
  Theorem bIncluded = apply(conjoin(firstOn,lastOn),set_upair_subset(piece->u,piece->v,d->vertices));
  Theorem toVertex = sub_at(w,b,d->vertices,bIncluded,wIn);
  Theorem subset = set_subset_intro(intersection,d->vertices,logic_curry(toVertex));
  Theorem rangeEq = position_range(d,intersection,subset);
  Symbol body = at(ctx_lift(d->positions),context.Bvar0);
  Theorem witness = fol_rewrite(replace_set(q,inImage,rangeEq),set_image_membership(q,intersection,body));
  Symbol v = fol_witness(get_thm(witness)->y,true);
  Theorem origin = fol_exists_eliminate(witness), bothEdges = fol_rewrite(logic_and_left(origin),set_intersection_membership(v,a,b));
  h = both(g,eq_value(v,piece->v));
  Theorem hit = rewrite(logic_weaken(h,logic_and_left(bothEdges)),
       topology_guarded_argument(sets.In,logic_and_right(logic_assume(h)),a,false));
  Theorem excludes = topology_negate_after_contradiction(refute(hit,logic_weaken(h,off)));
  Theorem isU = resolve_second(v,piece->v,piece->u,
      replace_set(v,logic_and_right(bothEdges),topology_exact_under(g,set_upair_commutative(piece->u,piece->v))),excludes);
  Theorem same = topology_guarded_argument(require_graph_apply(topology_state),isU,d->positions,true);
  return topology_equal_chain(logic_and_right(origin),same);
}

static Theorem path_prefix_contact(const DrawnPath *p, Symbol k, const DrawnPiece *next, Theorem kNat) {
  Symbol g = get_thm(kNat)->x, n = succ_index(k), f = p->family;
  Symbol prefix = term(require_curve_chain_trace(topology_state),f,k), nextTrace = image(next->curve);
  Symbol joint = at(at(f,k),boolean.True), target = set_singleton(joint);
  Symbol source = set_intersect2(prefix,nextTrace), q = set_subset_witness(source,target), h = both(g,set_in(q,source));
  Theorem bothTraces = fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(q,prefix,nextTrace));
  Theorem definition = topology_opened(require_curve_chain_trace(topology_state),f,k);
  Symbol curveBody = topology_application(get_thm(definition)->f,sets.Iunion).y;
  Theorem origin = fol_rewrite(logic_and_left(bothTraces),proof_congruence(sets.In,proof_refl(q),definition));
  origin = fol_rewrite(origin,set_iunion_membership(q,n,curveBody));
  Symbol i = fol_witness(get_thm(origin)->y,true);
  Theorem seed = fol_exists_eliminate(origin), inPrefix = logic_and_left(seed);
  Theorem nextEq = logic_weaken(h,topology_walk_next_as_successor(k,kNat));
  Theorem prior = replace_set(i,inPrefix,logic_eq_symmetry(nextEq));
  Theorem contains = topology_walk_set_apply("transitive-successor-subset",next->index,p->indices,
       ordinal_transitive(p->indices,logic_weaken(h,p->indexNatural)));
  Theorem laterIn = topology_matched(logic_weaken(h,next->edgeIndexIn),set_in(next->index,p->indices));
  Theorem include = rewrite(laterIn,logic_eq_symmetry(contains));
  Theorem widened = replace_set(i,inPrefix,logic_eq_symmetry(nextEq));
  Symbol bigIndex = succ_index(next->index);
  Symbol inside = set_in(i,bigIndex);
  Theorem onBig = fol_rewrite_reverse(logic_or_intro(widened,eq_value(i,next->index),false),
              topology_exact_truth(topology_walk_set_truth("successor-membership",next->index,i)));
  Theorem index = sub_at(i,bigIndex,p->indices,include,topology_matched(onBig,inside));
  DrawnPiece startPiece = path_piece(p,i,index), later = *next;
  later.indexIn = logic_weaken(h,later.indexIn);
  later.nextIn = logic_weaken(h,later.nextIn);
  later.edgeIn = logic_weaken(h,later.edgeIn);
  Theorem onStart = replace_set(q,logic_and_right(seed),startPiece.traceEq);
  Theorem onNext = replace_set(q,logic_and_right(bothTraces),logic_weaken(h,next->traceEq));
  Theorem atJoin = earlier_contact(p,&startPiece,&later,q,onStart,onNext,prior);
  /* The next piece starts where the previous one ends. The join proof
   * identifies the prefix endpoint with the position obtained above. */
  Theorem joinEq = logic_weaken(h,next->join);
  Theorem value = topology_equal_chain(atJoin,logic_eq_symmetry(joinEq));
  Theorem atPoint = fol_rewrite_reverse(topology_matched(value,eq_value(q,joint)),set_singleton_membership(q,joint));
  return set_subset_intro(source,target,logic_curry(atPoint));
}

static Theorem path_trace_identity(const DrawnPath *p, Symbol path) {
  Symbol g = get_thm(p->natural)->x;
  Symbol left = require_curve_chain_trace(topology_state), right = require_drawn_path_trace(topology_state);
  Theorem lhs = topology_opened(left,p->family,p->n), rhs = topology_opened(right,p->drawing.embedding,path);
  ThmBody a = topology_application(get_thm(lhs)->f,sets.Iunion), b = topology_application(get_thm(rhs)->f,sets.Iunion);
  Theorem rule = proof_equation(set_iunion_congruence(p->indices,a.y,b.y));
  ThmBody shape = topology_application(get_thm(rule)->f,boolean.Impl);
  Symbol i = fol_witness(shape.x,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(i,fol_body(shape.x,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x);
  DrawnPiece piece = path_piece(p,i,topology_matched(logic_and_right(logic_assume(h)),set_in(i,p->indices)));
  Theorem agreement = fol_all_intro(shape.x,logic_curry(topology_matched(piece.traceEq,row.y)));
  Theorem equal = apply(agreement,rule);
  equal = topology_equal_chain(topology_exact_under(g,lhs),equal);
  return topology_equal_chain(equal,topology_exact_under(g,proof_symm(rhs)));
}

static Theorem drawn_path_realization(void) {
  const char *deps[] = {"drawn-edge-orientation","finite-oriented-arc-chain"};
  for (unsigned i = 0; i < sizeof deps / sizeof *deps; ++i)
    require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *setsDeps[] = {"membership-irreflexive","nat-member","nat-successor","ordinal-successor-comparison",
                            "successor-membership","transitive-successor-subset"};
  for (unsigned i = 0; i < sizeof setsDeps / sizeof *setsDeps; ++i)
    require_set_theory_theorem(topology_state,set_theory_challenge(setsDeps[i]));
  DrawnScopes scopes;
  drawn_scopes(&scopes);
  FolOperator more[] = {{require_arc_chain_realization(topology_state),0,2},{require_intersection(topology_state),0,2},
                        {require_ordinal(topology_state),0,1}};
  FolFold extra[3];
  fol_operators_begin(extra,3,more);
  ThmBody lawBody = law("drawn-path-realization");
  Symbol g = lawBody.x, path = Y;
  Theorem given = logic_assume(g);
  DrawnPath p = {0};
  p.drawing = drawing_view(fst(X),snd(X),logic_and_left(given));
  p.n = fst(path);
  p.seq = snd(path);
  p.indices = succ_index(p.n);
  p.vertices = succ_index(p.indices);
  Symbol simplePath = require_drawn_vertex_path(topology_state), injectiveOn = require_graph_injective_on(topology_state);
  Theorem valid = fol_rewrite(logic_and_right(given),topology_opened(simplePath,p.drawing.graph,path));
  p.natural = topology_matched(logic_and_left(valid),unary(require_natural(topology_state),p.n));
  p.indexNatural = topology_walk_set_apply("nat-successor",p.n,p.n,p.natural);
  Theorem rest = logic_and_right(valid), inc = logic_and_right(rest);
  p.injective = fol_rewrite(logic_and_left(rest),topology_opened(injectiveOn,p.seq,p.vertices));
  p.vertexFacts = logic_and_left(inc);
  p.edgeFacts = logic_and_right(inc);
  Symbol k = context.Bvar0, v = ctx_lift(p.seq), orientation = require_oriented_drawn_edge(topology_state);
  p.familyBody = term(orientation,ctx_lift(p.drawing.embedding),pair(at(v,k),at(v,step_index(k))));
  p.family = term(require_function_graph(topology_state),p.indices,p.familyBody);
  Symbol chain = definition_require(topology_state,&jordan_challenge("finite-oriented-arc-chain")->recipe);
  ThmBody realization = topology_application(get_thm(topology_opened(chain,p.family,p.n))->f,boolean.Impl);
  ThmBody guards = topology_application(topology_application(realization.x,boolean.And).y,boolean.And);
  Symbol i = fol_witness(guards.x,false);
  ThmBody pieceClaim = topology_application(get_thm(fol_evaluate(i,fol_body(guards.x,false)))->f,boolean.Impl);
  Symbol h = both(g,pieceClaim.x);
  DrawnPiece piece = path_piece(&p,i,topology_matched(logic_and_right(logic_assume(h)),set_in(i,p.indices)));
  Theorem arcs = fol_all_intro(guards.x,logic_curry(topology_matched(piece.arc,pieceClaim.y)));
  i = fol_witness(guards.y,false);
  ThmBody joinClaim = topology_application(get_thm(fol_evaluate(i,fol_body(guards.y,false)))->f,boolean.Impl);
  h = both(g,joinClaim.x);
  Theorem bound = topology_matched(logic_and_right(logic_assume(h)),set_in(i,p.n));
  Theorem nNat = logic_weaken(h,p.natural), current,next;
  topology_finite_index_bounds(p.n,i,nNat,bound,&current,&next);
  current = topology_matched(current,set_in(i,p.indices));
  next = topology_matched(next,set_in(step_index(i),p.indices));
  DrawnPiece a = path_piece(&p,i,current), b = path_piece(&p,step_index(i),next);
  Theorem iNat = topology_walk_set_apply("nat-member",p.n,i,conjoin(nNat,bound));
  Theorem equal = topology_equal_chain(a.end,logic_eq_symmetry(b.start));
  b.join = a.end;
  Theorem separation = path_prefix_contact(&p,i,&b,iNat);
  Theorem joins = fol_all_intro(guards.y,logic_curry(topology_matched(conjoin(equal,separation),joinClaim.y)));
  Theorem realized = topology_implication("finite-oriented-arc-chain",p.family,p.n,conjoin(p.natural,conjoin(arcs,joins)));
  Theorem body = topology_opened(require_arc_chain_realization(topology_state),p.family,p.n);
  Theorem exists = fol_rewrite(realized,body);
  Symbol f = fol_witness(get_thm(exists)->y,true);
  Theorem witness = fol_exists_eliminate(exists), shape = logic_and_right(witness);
  Theorem atZero = topology_natural_zero_successor(p.n,p.natural);
  DrawnPiece first = path_piece(&p,boolean.False,atZero);
  Theorem lastIndex = fol_rewrite_reverse(logic_or_intro(eq_under(g,p.n),set_in(p.n,p.n),true),
                            topology_exact_truth(topology_walk_set_truth("successor-membership",p.n,p.n)));
  DrawnPiece last = path_piece(&p,p.n,lastIndex);
  Theorem joinedStarts = topology_equal_chain(logic_and_left(shape),first.start);
  Theorem joinedEnds = topology_equal_chain(logic_and_left(logic_and_right(shape)),last.end);
  Theorem whole = topology_equal_chain(logic_and_right(logic_and_right(shape)),path_trace_identity(&p,path));
  Theorem result = fol_exists_intro(lawBody.y,f,conjoin(logic_and_left(witness),conjoin(conjoin(joinedStarts,joinedEnds),whole)));
  fol_operators_end(extra,3);
  drawn_end(&scopes);
  return result;
}

#include "drawn-ear-geometry.inc"
#include "drawn-dart-block.inc"
#include "drawn-path-edge-index.inc"
#include "drawn-path-darts.inc"
#include "drawn-path-tail-fiber.inc"
#include "drawn-path-tail-degree.inc"
#include "drawn-path-nodes.inc"
#include "drawn-path-map.inc"
#include "drawn-path-contour.inc"
#include "drawn-face-corner.inc"
#include "drawn-dart-word-path.inc"
#include "drawn-dart-traces.inc"
#include "drawn-path-directions.inc"
#include "drawn-path-direction-orbits.inc"
#include "drawn-face-cut-pieces.inc"
#include "drawn-ear-spliced-orbits.inc"
#include "drawn-ear-face-labels.inc"
#include "drawn-ear-sizes.inc"
#include "drawn-ear-state.inc"
#include "ear-subgraph.inc"
#include "word-ear.inc"
#include "cycle-base.inc"
#include "cycle-map.inc"
#include "cycle-state.inc"
#include "ear-block.inc"
#include "primal-incidence.inc"
#include "primal-components.inc"
#include "primal-orbit-counts.inc"
#include "primal-euler.inc"
#include "primal-base.inc"
#include "primal-map-union.inc"
#include "primal-union-euler.inc"
#include "primal-joins.inc"
#include "primal-cut-join.inc"
#include "primal-assembly.inc"
#include "primal-coloring.inc"
#include "four-color-bridge.inc"

TopologyDerivation topology_drawn_finitary_derivation(const char *name) {
  if (!strcmp(name,"drawn-primal-map-from-incidence"))
    return drawn_primal_map_from_incidence;
  if (!strcmp(name,"drawn-primal-map-component"))
    return drawn_primal_map_component;
  if (!strcmp(name,"drawn-primal-map-connected"))
    return drawn_primal_map_connected;
  if (!strcmp(name,"drawn-primal-map-orbit-counts"))
    return drawn_primal_map_orbit_counts;
  if (!strcmp(name,"drawn-primal-map-euler"))
    return drawn_primal_map_euler;
  if (!strcmp(name,"drawn-empty-primal-map"))
    return drawn_empty_primal_map;
  if (!strcmp(name,"drawn-primal-cone-coloring"))
    return drawn_primal_cone_coloring;
  return NULL;
}

TopologyDerivation topology_drawn_paths_derivation(const char *name) {
  if (!strcmp(name,"drawn-edge-orientation"))
    return drawn_edge_orientation;
  if (!strcmp(name,"drawn-path-realization"))
    return drawn_path_realization;
  if (!strcmp(name,"drawn-ear-cut-regions"))
    return drawn_ear_cut_regions;
  if (!strcmp(name,"drawn-ear-trace-extension"))
    return drawn_ear_trace_extension;
  if (!strcmp(name,"drawn-ear-selected-face"))
    return drawn_ear_selected_face;
  if (!strcmp(name,"drawn-darts-edge-partition"))
    return drawn_darts_edge_partition;
  if (!strcmp(name,"drawn-path-earlier-edge-omits-end"))
    return drawn_path_earlier_edge_omits_end;
  if (!strcmp(name,"drawn-path-edge-index"))
    return drawn_path_edge_index;
  if (!strcmp(name,"drawn-path-darts"))
    return drawn_path_darts;
  if (!strcmp(name,"drawn-path-tail-fiber"))
    return drawn_path_tail_fiber;
  if (!strcmp(name,"drawn-path-tail-degree"))
    return drawn_path_tail_degree;
  if (!strcmp(name,"drawn-path-node-permutation"))
    return drawn_path_node_permutation;
  if (!strcmp(name,"drawn-path-map"))
    return drawn_path_map;
  if (!strcmp(name,"drawn-path-contour"))
    return drawn_path_contour;
  if (!strcmp(name,"drawn-face-vertex-corner"))
    return drawn_face_vertex_corner;
  if (!strcmp(name,"drawn-dart-word-path"))
    return drawn_dart_word_path;
  if (!strcmp(name,"drawn-dart-trace-union"))
    return drawn_dart_trace_union_law;
  if (!strcmp(name,"drawn-path-dart-word-trace"))
    return drawn_path_dart_word_trace;
  if (!strcmp(name,"drawn-path-direction-supports"))
    return drawn_path_direction_supports;
  if (!strcmp(name,"drawn-path-direction-orbits"))
    return drawn_path_direction_orbits;
  if (!strcmp(name,"drawn-face-ordered-cut-pieces"))
    return drawn_face_ordered_cut_pieces;
  if (!strcmp(name,"drawn-ear-spliced-orbits"))
    return drawn_ear_spliced_orbits;
  if (!strcmp(name,"drawn-ear-spliced-map"))
    return drawn_ear_spliced_map;
  if (!strcmp(name,"drawn-ear-face-labels"))
    return drawn_ear_face_labels;
  if (!strcmp(name,"drawn-ear-size-increments"))
    return drawn_ear_size_increments;
  if (!strcmp(name,"drawn-ear-insertion"))
    return drawn_ear_insertion;
  if (!strcmp(name,"graph-word-drawn-path"))
    return graph_word_drawn_path;
  if (!strcmp(name,"graph-word-drawn-ear"))
    return graph_word_drawn_ear;
  if (!strcmp(name,"drawn-ear-exists"))
    return drawn_ear_exists;
  if (!strcmp(name,"drawn-ear-supergraph"))
    return drawn_ear_supergraph;
  if (!strcmp(name,"drawn-two-connected-cycle-ear"))
    return drawn_two_connected_cycle_ear;
  if (!strcmp(name,"drawn-cycle-dart-map"))
    return drawn_cycle_dart_map;
  if (!strcmp(name,"drawn-cycle-face-state"))
    return drawn_cycle_face_state;
  if (!strcmp(name,"drawn-two-connected-face-state"))
    return drawn_two_connected_face_state;
  if (!strcmp(name,"drawn-two-connected-primal-map"))
    return drawn_two_connected_primal_map;
  if (!strcmp(name,"drawn-single-edge-primal-map"))
    return drawn_single_edge_primal_map;
  if (!strcmp(name,"disjoint-finite-map-union-components"))
    return disjoint_finite_map_union_components;
  if (!strcmp(name,"disjoint-finite-map-union-planar"))
    return disjoint_finite_map_union_planar;
  if (!strcmp(name,"drawn-primal-map-disjoint-union"))
    return drawn_primal_map_disjoint_union;
  if (!strcmp(name,"drawn-primal-map-cut-join"))
    return drawn_primal_map_cut_join;
  if (!strcmp(name,"finite-drawn-graph-euler-map"))
    return finite_drawn_graph_euler_map;
  if (!strcmp(name,"four-color-from-combinatorial"))
    return four_color_from_combinatorial;
  return NULL;
}
