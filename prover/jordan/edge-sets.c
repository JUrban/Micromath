#include "prover/topology/internal.h"
#include "definitions/jordan/edge-sets.h"
#include "definitions/jordan/crosscuts.h"

typedef struct { FolFold uniform[12],named[13]; } EdgeSetScopes;
static void edge_set_scopes(EdgeSetScopes *s) {
  (void)fol_prove_unary(require_walk_start(topology_state));
  topology_uniform_scopes(s->uniform);
  Symbol ops[]={require_walk_edge_set(topology_state),require_polygon_edge_set(topology_state),require_walk_trace(topology_state),require_polygon_trace(topology_state),require_polygon_edge_trace(topology_state),require_polygon_edge(topology_state),require_grid_polygon(topology_state),require_axis_trace(topology_state),require_graph_apply(topology_state),require_natural_successor(topology_state),require_to_nat(topology_state),require_finite(topology_state),require_natural(topology_state)};
  for(unsigned i=0;i<13;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(s->named+i,ops[i]);}
}
static void edge_set_end(EdgeSetScopes *s) {
  for(int i=12;i>=0;--i)fol_fold_end(s->named+i);
  topology_uniform_end(s->uniform);
}
static ThmBody edge_set_law(const char *name) {
  Symbol op=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(op,X,Y))->f,boolean.Impl);
}
/* Both images and their big unions remain named at consumer boundaries. */
static Theorem edge_set_union_open(Symbol op,Symbol w,ThmBody *image) {
  Theorem def=topology_opened(op,w,w);*image=topology_application(get_thm(def)->f,sets.Image);
  return topology_chain(proof_diagonal_congruence(sets.Bigunion,def),set_bigunion_image(image->x,image->y));
}
PROFILE_STATIC_PROOF(walk_edge_set_support,(void),()) {
  EdgeSetScopes scopes;edge_set_scopes(&scopes);
  ThmBody image;Theorem support=edge_set_union_open(require_walk_edge_set(topology_state),X,&image);
  Symbol start=set_singleton(unary(require_walk_start(topology_state),X));
  Theorem def=topology_opened(require_walk_trace(topology_state),X,X);
  Theorem result=eq_introduce(topology_chain(def,proof_congruence(sets.Union2,proof_refl(start),proof_symm(support))));
  edge_set_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(polygon_edge_set_support,(void),()) {
  const char *deps[]={"polygon-indexed-containment","polygon-edge-trace-contained"};
  for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  EdgeSetScopes scopes;edge_set_scopes(&scopes);
  Symbol g=term(require_grid_polygon(topology_state),X,Y),edges=unary(require_polygon_edge_set(topology_state),X),u=set_bigunion(edges),trace=unary(require_polygon_trace(topology_state),X);
  ThmBody image;Theorem support=edge_set_union_open(require_polygon_edge_set(topology_state),X,&image);
  Symbol z=set_subset_witness(u,trace),h=term(boolean.And,g,set_in(z,u));
  Theorem law=topology_chain(proof_congruence(sets.In,proof_refl(z),support),set_iunion_membership(z,image.x,image.y));
  Theorem ex=fol_rewrite(logic_and_right(logic_assume(h)),law);Symbol i=fol_witness(get_thm(ex)->y,true);
  Theorem parts=fol_exists_eliminate(ex),included=topology_implication("polygon-edge-trace-contained",X,i,logic_and_left(parts));
  Symbol edge=term(require_polygon_edge_trace(topology_state),X,i);
  /* The older containment theorem exposes the endpoint expression. Only open
   * this one trace, never the graph or the polygon. */
  ThmBody inclusion=topology_application(get_thm(included)->y,sets.Subset);
  if(inclusion.x!=edge) {
    Theorem traceDef=topology_opened(require_polygon_edge_trace(topology_state),X,i);
    traceDef=topology_chain(traceDef,fol_equal(get_thm(traceDef)->f,inclusion.x));
    included=fol_rewrite_reverse(included,proof_congruence(sets.Subset,traceDef,proof_refl(trace)));
  }
  Theorem member=fol_align_conclusion_bounded(logic_and_right(parts),set_in(z,edge),NULL);
  Theorem forward=set_subset_intro(u,trace,logic_curry(topology_subset_member(z,edge,trace,included,member)));

  Theorem rule=logic_from_truth(g,topology_truth("polygon-indexed-containment",X,term(boolean.Pair,Y,u)));
  ThmBody premise=topology_application(topology_application(get_thm(rule)->y,boolean.Impl).x,boolean.And);
  Symbol all=premise.y,k=fol_witness(all,false),segment=term(require_polygon_edge_trace(topology_state),X,k);
  Symbol local=term(boolean.And,g,set_in(k,image.x)),w=set_subset_witness(segment,u),inner=term(boolean.And,local,set_in(w,segment));
  Theorem ulaw=topology_chain(proof_congruence(sets.In,proof_refl(w),support),set_iunion_membership(w,image.x,image.y));
  Theorem pair=bool_implications_conjoin(logic_weaken(inner,logic_and_right(logic_assume(local))),logic_and_right(logic_assume(inner)));
  Theorem onUnion=fol_rewrite_reverse(fol_exists_intro(get_thm(ulaw)->f,k,pair),ulaw);
  Theorem bounded=set_subset_intro(segment,u,logic_curry(onUnion));
  Theorem every=fol_all_intro(all,logic_curry(bounded));
  Theorem backward=fol_apply_bounded(rule,bool_implications_conjoin(logic_assume(g),every),NULL);
  Theorem result=fol_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(u,trace));
  edge_set_end(&scopes);return result;
}
/* Finiteness is independent of geometric validity; indices are totalized. */
static Theorem edge_set_finite(bool polygon) {
  require_cardinal_theorem(topology_state,cardinal_challenge("natural-cardinality"));
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-image"));
  require_arithmetic_theorem(topology_state,arithmetic_challenge("to-nat-closed"));
  Symbol op=polygon?require_polygon_edge_set(topology_state):require_walk_edge_set(topology_state);
  Theorem def=topology_opened(op,X,X);ThmBody image=topology_application(get_thm(def)->f,sets.Image);
  Symbol n=image.x,nat=require_natural(topology_state),card=require_cardinality(topology_state),finite=require_finite(topology_state);
  Theorem natural;
  if(polygon)natural=topology_walk_natural_next(topology_walk_count(X));
  else {
    const DefinitionChallenge *c=arithmetic_challenge("to-nat-closed");
    natural=proof_equation(proof_instantiate(require_arithmetic_theorem(topology_state,c),topology_walk_count(X),Y));
    natural=topology_chain(natural,topology_opened(definition_require(topology_state,&c->recipe),topology_walk_count(X),Y));
  }
  EdgeSetScopes scopes;edge_set_scopes(&scopes);FolFold cardFold;fol_fold_begin(&cardFold,card);
  Theorem fixed=topology_exact_truth(logic_close(topology_walk_fixed_natural(n,logic_from_truth(boolean.True,natural))));
  Theorem size=topology_exact_truth(topology_cardinal_truth("natural-cardinality",n,n));
  size=topology_chain(proof_symm(proof_diagonal_congruence(card,fixed)),topology_chain(size,fixed));
  Theorem finiteN=topology_chain(natural,proof_diagonal_congruence(nat,proof_symm(size)));
  finiteN=topology_chain(finiteN,proof_symm(topology_opened(finite,n,n)));
  Theorem rule=logic_from_truth(boolean.True,topology_cardinal_truth("finite-image",image.x,image.y));
  Theorem result=fol_apply_bounded(rule,logic_from_truth(boolean.True,finiteN),NULL);
  result=fol_rewrite_reverse(result,proof_diagonal_congruence(finite,def));
  result=logic_close(result);fol_fold_end(&cardFold);edge_set_end(&scopes);return result;
}
static Theorem walk_edge_set_finite(void){return edge_set_finite(false);}
static Theorem polygon_edge_set_finite(void){return edge_set_finite(true);}
static Theorem edge_set_support_union(void){return eq_introduce(set_bigunion_union(X,Y));}

PROFILE_STATIC_PROOF(edge_set_polygon_jordan,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-edge-set-support"));
  require_topology_theorem(topology_state,jordan_challenge("grid-polygon-jordan"));
  EdgeSetScopes scopes;edge_set_scopes(&scopes);FolFold more[2];
  Symbol comp=require_plane_complement(topology_state),two=require_two_plane_components(topology_state);
  fol_fold_begin(more,comp);fol_fold_begin(more+1,two);
  ThmBody law=edge_set_law("edge-set-polygon-jordan");Symbol g=law.x,w=fol_witness(g,true);
  Theorem parts=fol_exists_eliminate(logic_assume(g)),valid=logic_and_left(parts),same=logic_and_right(parts);
  Theorem support=fol_object_congruence(same,set_bigunion(context.Bvar0));
  support=topology_equal_chain(support,topology_implication("polygon-edge-set-support",w,Y,valid));
  Theorem ex=topology_implication("grid-polygon-jordan",w,Y,valid);Symbol components=fol_witness(get_thm(ex)->y,true);
  Theorem fact=fol_exists_eliminate(ex);
  Theorem change=fol_predicate_congruence(logic_eq_symmetry(support),term(two,unary(comp,context.Bvar0),ctx_lift(components)));
  fact=fol_eq_rewrite_bounded(fact,change,NULL);
  Theorem result=fol_exists_intro(law.y,components,fact);
  fol_fold_end(more+1);fol_fold_end(more);edge_set_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(polygon_edge_set_typed,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("grid-polygon-indexed-edges"));
  EdgeSetScopes scopes;edge_set_scopes(&scopes);FolFold edgeFold;fol_fold_begin(&edgeFold,require_grid_edge(topology_state));
  ThmBody law=edge_set_law("polygon-edge-set-typed");Symbol g=law.x,all=law.y,e=fol_witness(all,false);
  ThmBody at=topology_application(get_thm(fol_evaluate(e,fol_body(all,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem def=topology_opened(require_polygon_edge_set(topology_state),X,X);ThmBody image=topology_application(get_thm(def)->f,sets.Image);
  Theorem mem=topology_chain(proof_congruence(sets.In,proof_refl(e),def),set_image_membership(e,image.x,image.y));
  Theorem ex=fol_rewrite(logic_and_right(logic_assume(h)),mem);Symbol i=fol_witness(get_thm(ex)->y,true);
  Theorem parts=fol_exists_eliminate(ex),edges=topology_implication("grid-polygon-indexed-edges",X,Y,logic_weaken(h,logic_assume(g)));
  Theorem one=fol_apply_bounded(fol_all_eliminate(edges,i),logic_and_left(parts),NULL);
  Symbol endpointPair=term(require_polygon_edge(topology_state),X,i),trace=term(require_polygon_edge_trace(topology_state),X,i);
  Theorem equal=fol_align_conclusion_bounded(logic_and_right(parts),eq_value(e,trace),NULL);
  equal=topology_equal_chain(equal,topology_exact_under(h,topology_opened(require_polygon_edge_trace(topology_state),X,i)));
  Theorem result=fol_all_intro(all,logic_curry(fol_exists_intro(at.y,endpointPair,bool_implications_conjoin(one,equal))));
  fol_fold_end(&edgeFold);edge_set_end(&scopes);return result;
}
static Theorem edge_star_member(Symbol z,Symbol family,Symbol vertex) {
  Theorem def=topology_opened(require_edge_star(topology_state),family,vertex);
  ThmBody selection=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem t=topology_chain(proof_congruence(sets.In,proof_refl(z),def),set_select_membership(z,selection.x,selection.y));
  return topology_chain(t,proof_congruence(boolean.And,proof_refl(set_in(z,family)),fol_evaluate(z,selection.y)));
}
static Theorem edge_star_union_member(Symbol z,void *unused) {
  (void)unused;Symbol star=require_edge_star(topology_state),a=boolean.P0,b=boolean.P1,u=set_union2(a,b),sa=term(star,a,Y),sb=term(star,b,Y);
  Theorem left=edge_star_member(z,u,Y);
  left=topology_chain(left,proof_congruence(boolean.And,set_union2_membership(z,a,b),proof_refl(set_in(Y,z))));
  Theorem right=topology_chain(set_union2_membership(z,sa,sb),proof_congruence(boolean.Or,edge_star_member(z,a,Y),edge_star_member(z,b,Y)));
  Symbol atoms[]={set_in(z,a),set_in(z,b),set_in(Y,z)};
  return topology_chain(left,topology_chain(boolean_equation(get_thm(left)->f,get_thm(right)->f,3,atoms),proof_symm(right)));
}
static Theorem edge_star_union(void) {
  Symbol star=require_edge_star(topology_state);FolFold fold;fol_fold_begin(&fold,star);
  Theorem result=set_equal_membership_fact(term(star,set_union2(boolean.P0,boolean.P1),Y),set_union2(term(star,boolean.P0,Y),term(star,boolean.P1,Y)),edge_star_union_member,NULL);
  fol_fold_end(&fold);return result;
}
PROFILE_STATIC_PROOF(grid_edge_set_incidence,(void),()) {
  const char *deps[]={"grid-edge-vertex-endpoint","grid-edge-aligned","axis-trace-endpoints"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_complex_theorem(topology_state,complex_challenge("cpx-normalize"));
  require_complex_theorem(topology_state,complex_challenge("cpx-set-membership"));
  EdgeSetScopes scopes;edge_set_scopes(&scopes);
  Symbol edgeOp=require_grid_edge(topology_state),vertexOp=require_grid_vertex(topology_state);
  (void)vertexOp;
  ThmBody law=edge_set_law("grid-edge-set-incidence");Symbol g=law.x,grid=unary(boolean.P0,Y),z=unary(boolean.P1,Y),ends[]={boolean.P0,boolean.P1},trace=term(require_axis_trace(topology_state),ends[0],ends[1]),pair=set_upair(ends[0],ends[1]);
  Theorem given=logic_assume(g),edge=logic_and_left(given),vertex=logic_and_right(given);
  Symbol h=term(boolean.And,g,set_in(z,trace));
  Theorem endpoints=topology_implication("grid-edge-vertex-endpoint",term(boolean.Pair,X,z),grid,bool_implications_conjoin(logic_weaken(h,edge),bool_implications_conjoin(logic_weaken(h,vertex),logic_and_right(logic_assume(h)))));
  Theorem forward=fol_rewrite_reverse(endpoints,set_upair_membership(z,ends[0],ends[1]));
  Theorem aligned=topology_implication("grid-edge-aligned",X,grid,edge),members=topology_implication("axis-trace-endpoints",ends[0],ends[1],aligned);
  Theorem types=logic_and_left(fol_rewrite(edge,topology_opened(edgeOp,X,grid))),typed[]={logic_and_left(types),logic_and_right(types)},inside[]={logic_and_left(members),logic_and_right(members)};
  for(unsigned i=0;i<2;++i) {
    Theorem valid=fol_rewrite(typed[i],complex_equation(topology_state,"cpx-set-membership",ends[i],ends[i]));
    Theorem fixed=fol_apply_bounded(logic_from_truth(g,complex_truth(topology_state,"cpx-normalize",ends[i],ends[i])),valid,NULL);
    inside[i]=fol_eq_rewrite_bounded(inside[i],topology_guarded_argument(sets.In,fixed,trace,false),NULL);
  }
  Symbol reverseGuard=term(boolean.And,g,set_in(z,pair));
  Theorem cases=fol_rewrite(logic_and_right(logic_assume(reverseGuard)),set_upair_membership(z,ends[0],ends[1])),branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol local=term(boolean.And,reverseGuard,eq_value(z,ends[i]));
    Theorem change=topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(logic_assume(local))),trace,false);
    branches[i]=fol_eq_rewrite_bounded(logic_weaken(local,inside[i]),change,NULL);
  }
  Theorem result=logic_equivalence(logic_curry(forward),logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  edge_set_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(polygon_crosscut_edge_separator,(void),()) {
  const char *deps[]={"polygon-crosscut-auxiliary","polygon-edge-set-support","polygon-edge-set-finite","edge-set-polygon-jordan"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  EdgeSetScopes scopes;edge_set_scopes(&scopes);FolFold more[5];
  Symbol ops[]={require_slice_walk(topology_state),require_concat_walk(topology_state),require_reverse_walk(topology_state),require_two_plane_components(topology_state),require_plane_complement(topology_state)};
  for(unsigned i=0;i<5;++i)fol_fold_begin(more+i,ops[i]);
  ThmBody law=edge_set_law("polygon-crosscut-edge-separator");Symbol g=law.x,grid=unary(boolean.P0,Y);
  Theorem old=topology_implication("polygon-crosscut-auxiliary",X,Y,logic_assume(g));
  Symbol k=fol_witness(get_thm(old)->y,true);(void)k;
  Theorem parts=logic_and_right(fol_exists_eliminate(old)),valid=logic_and_left(parts),trace=logic_and_right(parts);
  Symbol w=topology_application(get_thm(valid)->y,require_grid_polygon(topology_state)).x,e=unary(require_polygon_edge_set(topology_state),w);
  Theorem support=topology_equal_chain(topology_implication("polygon-edge-set-support",w,grid,valid),trace);
  Theorem finite=logic_from_truth(g,topology_truth("polygon-edge-set-finite",w,w));
  Theorem same=logic_from_truth(g,proof_equation(eq_reflexive(e))),traversal=bool_implications_conjoin(valid,same);
  Theorem rule=logic_from_truth(g,topology_truth("edge-set-polygon-jordan",e,grid));
  Symbol need=topology_application(get_thm(rule)->y,boolean.Impl).x;
  Theorem two=fol_apply_bounded(rule,fol_exists_intro(need,w,traversal),NULL);
  Theorem geometry=bool_implications_conjoin(finite,bool_implications_conjoin(support,two));
  Theorem result=fol_exists_intro(law.y,term(boolean.Pair,e,w),bool_implications_conjoin(traversal,geometry));
  for(int i=4;i>=0;--i)fol_fold_end(more+i);
  edge_set_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(nontrivial_walk_edge_set_support,(void),()) {
  const char *deps[]={"walk-edge-set-support","walk-endpoints-range","axis-trace-endpoints"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_set_theory_theorem(topology_state,set_theory_challenge("ordinal-zero-order"));
  require_complex_theorem(topology_state,complex_challenge("cpx-normalize"));
  require_complex_theorem(topology_state,complex_challenge("cpx-set-membership"));
  EdgeSetScopes scopes;edge_set_scopes(&scopes);FolFold alignedFold;
  fol_fold_begin(&alignedFold,require_axis_aligned(topology_state));
  ThmBody law=edge_set_law("nontrivial-walk-edge-set-support");Symbol g=law.x,n=topology_walk_count(X),start=unary(require_walk_start(topology_state),X);
  Theorem given=logic_assume(g),valid=logic_and_left(given),parts=fol_rewrite(valid,topology_walk_structure(X));
  Theorem natural=logic_and_left(parts),rest=logic_and_right(logic_and_right(logic_and_right(parts))),range=logic_and_left(rest),every=logic_and_right(rest);
  Theorem ordinal=logic_and_left(fol_rewrite(natural,topology_opened(require_natural(topology_state),n,n)));
  Theorem zeroOrder=topology_walk_set_apply("ordinal-zero-order",n,n,ordinal);
  Theorem zero=fol_eq_rewrite_bounded(logic_and_right(given),logic_eq_symmetry(zeroOrder),NULL);
  Theorem aligned=fol_apply_bounded(fol_all_eliminate(every,boolean.False),zero,NULL);
  Symbol first=term(require_graph_apply(topology_state),X,boolean.False),second=term(require_graph_apply(topology_state),X,unary(require_natural_successor(topology_state),boolean.False));
  Theorem endRule=logic_from_truth(g,topology_truth("axis-trace-endpoints",first,second));
  Symbol need=topology_application(get_thm(endRule)->y,boolean.Impl).x;
  if(!fol_match(get_thm(aligned)->y,need))
    aligned=fol_rewrite(aligned,topology_opened(require_axis_aligned(topology_state),first,second));
  Theorem member=logic_and_left(fol_apply_bounded(endRule,aligned,NULL));
  Theorem starts=logic_and_left(topology_implication("walk-endpoints-range",X,X,valid));
  Symbol vertexImage=unary(require_function_image(topology_state),X),plane=require_complex_set(topology_state);
  Theorem typed=topology_subset_member(start,vertexImage,plane,range,starts);
  typed=fol_rewrite(typed,complex_equation(topology_state,"cpx-set-membership",start,start));
  Theorem fixed=fol_apply_bounded(logic_from_truth(g,complex_truth(topology_state,"cpx-normalize",start,start)),typed,NULL);
  member=fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,fixed,term(require_axis_trace(topology_state),first,second),false),NULL);
  ThmBody image;Theorem support=edge_set_union_open(require_walk_edge_set(topology_state),X,&image);
  Theorem normalized=fol_eq_rewrite_bounded(zero,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_fixed_natural(n,natural)),boolean.False,true),NULL);
  Theorem membership=topology_chain(proof_congruence(sets.In,proof_refl(start),support),set_iunion_membership(start,image.x,image.y));
  member=fol_rewrite_reverse(fol_exists_intro(get_thm(membership)->f,boolean.False,bool_implications_conjoin(normalized,member)),membership);
  Symbol u=set_bigunion(unary(require_walk_edge_set(topology_state),X));
  Theorem absorbed=bool_implication_transitive(member,set_insert_absorb(u,start));
  Theorem comm=topology_exact_under(g,set_lattice_commutative(true,u,set_singleton(start)));
  Theorem result=topology_equal_chain(logic_eq_symmetry(absorbed),comm);
  result=topology_equal_chain(result,logic_eq_symmetry(logic_from_truth(g,topology_truth("walk-edge-set-support",X,X))));
  fol_fold_end(&alignedFold);edge_set_end(&scopes);return result;
}
static Theorem edge_star_monotone(void) {
  Symbol star=require_edge_star(topology_state);FolFold fold;
  FolOperator op={star,0,-1};fol_operators_begin(&fold,1,&op);
  Symbol a=boolean.P0,b=boolean.P1,sa=term(star,a,Y),sb=term(star,b,Y),g=set_subset(a,b);
  Symbol e=set_subset_witness(sa,sb),h=term(boolean.And,g,set_in(e,sa));
  Theorem parts=fol_rewrite(logic_and_right(logic_assume(h)),edge_star_member(e,a,Y));
  Theorem member=topology_subset_member(e,a,b,logic_weaken(h,logic_assume(g)),logic_and_left(parts));
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(member,logic_and_right(parts)),edge_star_member(e,b,Y));
  result=set_subset_intro(sa,sb,logic_curry(result));
  fol_operators_end(&fold,1);return result;
}
static Theorem edge_star_empty(void) {
  Symbol star=require_edge_star(topology_state);FolFold fold;
  FolOperator op={star,0,-1};fol_operators_begin(&fold,1,&op);
  Symbol at=term(star,X,Y),g=unary(boolean.Not,set_in(Y,set_bigunion(X)));
  Symbol e=set_subset_witness(at,boolean.False),h=term(boolean.And,g,set_in(e,at));
  Theorem parts=fol_rewrite(logic_and_right(logic_assume(h)),edge_star_member(e,X,Y));
  Theorem member=set_bigunion_membership(Y,X);
  member=fol_rewrite_reverse(fol_exists_intro(get_thm(member)->f,e,parts),member);
  Theorem impossible=logic_contradiction(member,logic_weaken(h,logic_assume(g)),set_in(e,boolean.False));
  Theorem subset=set_subset_intro(at,boolean.False,logic_curry(impossible));
  Theorem result=fol_rewrite(bool_implications_conjoin(subset,logic_from_truth(g,proof_equation(set_empty_subset(at)))),set_extensionality(at,boolean.False));
  fol_operators_end(&fold,1);return result;
}
static Theorem edge_star_support(void) {
  Symbol star=require_edge_star(topology_state);FolOperator op={star,0,-1};FolFold fold;fol_operators_begin(&fold,1,&op);
  Symbol at=term(star,X,Y),left=set_in(Y,set_bigunion(X)),right=unary(boolean.Not,eq_value(at,boolean.False));
  Theorem support=set_bigunion_membership(Y,X),ex=fol_rewrite(logic_assume(left),support);
  Symbol e=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);
  Theorem member=fol_rewrite_reverse(parts,edge_star_member(e,X,Y));
  Theorem forward=set_member_nonempty(at,e,member);
  e=set_nonempty_witness(at);member=bool_implication_transitive(logic_assume(right),set_nonempty_member(at));
  parts=fol_rewrite(member,edge_star_member(e,X,Y));
  Theorem backward=fol_rewrite_reverse(fol_exists_intro(get_thm(support)->f,e,parts),support);
  Theorem result=logic_close(logic_equivalence(logic_curry(logic_weaken(term(boolean.And,boolean.True,left),forward)),logic_curry(logic_weaken(term(boolean.And,boolean.True,right),backward))));
  fol_operators_end(&fold,1);return result;
}
TopologyDerivation topology_edge_sets_derivation(const char *name) {
  if(!strcmp(name,"edge-star-support"))return edge_star_support;
  if(!strcmp(name,"edge-star-monotone"))return edge_star_monotone;
  if(!strcmp(name,"edge-star-empty"))return edge_star_empty;
  if(!strcmp(name,"nontrivial-walk-edge-set-support"))return nontrivial_walk_edge_set_support;
  if(!strcmp(name,"edge-star-union"))return edge_star_union;
  if(!strcmp(name,"grid-edge-set-incidence"))return grid_edge_set_incidence;
  if(!strcmp(name,"polygon-crosscut-edge-separator"))return polygon_crosscut_edge_separator;
  if(!strcmp(name,"walk-edge-set-support"))return walk_edge_set_support;
  if(!strcmp(name,"polygon-edge-set-support"))return polygon_edge_set_support;
  if(!strcmp(name,"walk-edge-set-finite"))return walk_edge_set_finite;
  if(!strcmp(name,"polygon-edge-set-finite"))return polygon_edge_set_finite;
  if(!strcmp(name,"edge-set-support-union"))return edge_set_support_union;
  if(!strcmp(name,"edge-set-polygon-jordan"))return edge_set_polygon_jordan;
  if(!strcmp(name,"polygon-edge-set-typed"))return polygon_edge_set_typed;
  return NULL;
}
