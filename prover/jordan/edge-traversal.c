#include "prover/topology/internal.h"
#include "definitions/jordan/edge-sets.h"
#include "definitions/jordan/edge-traversal.h"

/* Structural cycle bridge, in four stages:
 * 1. finite endpoint carrier and fresh extension of simple walks;
 * 2. minimize unused vertices, then close a suffix of a maximal walk;
 * 3. identify geometric stars and exhaust the connected edge family;
 * 4. transfer grid Jordan, and characterize polygon images in the other direction.
 * The cycle predicate contains only edge-family conditions, never a traversal.
 * See EdgeSets.md for statement contracts and the representation choices. */
typedef struct { FolFold uniform[12],named[9]; } TraversalScopes;
static void traversal_scopes(TraversalScopes *s) {
  topology_uniform_scopes(s->uniform);
  Symbol ops[]={require_grid_edge_family(topology_state),require_grid_edge_endpoints(topology_state),require_grid_edge_vertices(topology_state),require_axis_trace(topology_state),require_finite(topology_state),require_polygon_edge_set(topology_state),require_grid_polygon(topology_state),require_grid_vertex(topology_state),require_grid_edge(topology_state)};
  FolOperator interfaces[9];
  for(unsigned i=0;i<9;++i)interfaces[i]=(FolOperator){ops[i],0,-1};
  fol_operators_begin(s->named,9,interfaces);
}
static void traversal_end(TraversalScopes *s) {
  fol_operators_end(s->named,9);
  topology_uniform_end(s->uniform);
}
static ThmBody traversal_law(const char *name) {
  Symbol c=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
}
PROFILE_STATIC_PROOF(grid_edge_endpoints_selected,(void),()) {
  TraversalScopes scopes;traversal_scopes(&scopes);
  ThmBody law=traversal_law("grid-edge-endpoints-selected");Symbol g=law.x,grid=unary(boolean.P0,Y),e=unary(boolean.P1,Y);
  Theorem given=logic_assume(g),family=fol_rewrite(logic_and_left(given),topology_opened(require_grid_edge_family(topology_state),X,grid));
  Theorem ex=fol_apply_bounded(fol_all_eliminate(family,e),logic_and_right(given),NULL);
  Symbol p=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);
  Symbol edge=require_grid_edge(topology_state),axis=require_axis_trace(topology_state);
  Theorem ends=topology_opened(require_grid_edge_endpoints(topology_state),e,grid);
  ends=topology_chain(ends,fol_equal(get_thm(ends)->f,p));
  Theorem shape=proof_congruence(axis,proof_diagonal_congruence(boolean.P0,ends),proof_diagonal_congruence(boolean.P1,ends));
  Theorem change=proof_congruence(boolean.And,proof_congruence(edge,ends,proof_refl(grid)),proof_congruence(equality_axioms.Eq,proof_refl(e),shape));
  Theorem result=fol_rewrite_reverse(parts,change);
  traversal_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_edge_vertices_finite,(void),()) {
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-image"));
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-union"));
  TraversalScopes scopes;traversal_scopes(&scopes);
  Symbol finite=require_finite(topology_state),g=unary(finite,X);
  Theorem def=topology_opened(require_grid_edge_vertices(topology_state),X,Y);
  ThmBody parts=topology_application(get_thm(def)->f,sets.Union2),images[]={topology_application(parts.x,sets.Image),topology_application(parts.y,sets.Image)};
  Theorem facts[2];
  for(unsigned i=0;i<2;++i)facts[i]=fol_apply_bounded(logic_from_truth(g,topology_cardinal_truth("finite-image",images[i].x,images[i].y)),logic_assume(g),NULL);
  Theorem result=fol_apply_bounded(logic_from_truth(g,topology_cardinal_truth("finite-union",parts.x,parts.y)),bool_implications_conjoin(facts[0],facts[1]),NULL);
  result=fol_rewrite_reverse(result,proof_diagonal_congruence(finite,def));
  traversal_end(&scopes);return result;
}
static Theorem polygon_edge_family(void) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-edge-set-typed"));
  TraversalScopes scopes;traversal_scopes(&scopes);
  Symbol g=term(require_grid_polygon(topology_state),X,Y),e=unary(require_polygon_edge_set(topology_state),X);
  Theorem typed=topology_implication("polygon-edge-set-typed",X,Y,logic_assume(g));
  Theorem result=fol_rewrite_reverse(typed,topology_opened(require_grid_edge_family(topology_state),e,Y));
  traversal_end(&scopes);return result;
}
static Theorem vertex_family_member(Symbol z,Symbol family,Symbol grid) {
  Theorem def=topology_opened(require_grid_edge_vertices(topology_state),family,grid);
  ThmBody sides=topology_application(get_thm(def)->f,sets.Union2);
  Theorem member=topology_chain(proof_congruence(sets.In,proof_refl(z),def),set_union2_membership(z,sides.x,sides.y));
  return member;
}
PROFILE_STATIC_PROOF(grid_edge_vertices_member,(void),()) {
  const char *deps[]={"grid-edge-endpoints-selected","grid-edge-vertices","grid-edge-set-incidence"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  TraversalScopes scopes;traversal_scopes(&scopes);
  ThmBody law=traversal_law("grid-edge-vertices-member"),goal=topology_application(law.y,equality_axioms.Eq);
  Symbol g=law.x,grid=unary(boolean.P0,Y),z=unary(boolean.P1,Y),vertex=require_grid_vertex(topology_state),ends=require_grid_edge_endpoints(topology_state);
  Symbol left=goal.x,right=goal.y,h=term(boolean.And,g,left);
  Theorem definition=vertex_family_member(z,X,grid),cases=fol_rewrite(logic_and_right(logic_assume(h)),definition),branches[2];
  ThmBody alternatives=topology_application(get_thm(cases)->y,boolean.Or);Symbol options[]={alternatives.x,alternatives.y};
  for(unsigned i=0;i<2;++i) {
    Symbol local=term(boolean.And,h,options[i]);
    ThmBody inImage=topology_application(options[i],sets.In),image=topology_application(inImage.y,sets.Image);
    Theorem ex=fol_rewrite(logic_and_right(logic_assume(local)),set_image_membership(z,image.x,image.y));
    Symbol e=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex),member=logic_and_left(parts),same=logic_and_right(parts);
    Symbol p=term(ends,e,grid),a=unary(i?boolean.P1:boolean.P0,p);
    same=fol_align_conclusion_bounded(same,eq_value(z,a),NULL);
    Theorem selected=topology_implication("grid-edge-endpoints-selected",X,term(boolean.Pair,grid,e),bool_implications_conjoin(logic_weaken(local,logic_assume(g)),member));
    Theorem edge=logic_and_left(selected),endpoints=topology_implication("grid-edge-vertices",p,grid,edge);
    Theorem typed=i?logic_and_right(endpoints):logic_and_left(endpoints);
    Theorem hit=fol_rewrite_reverse(logic_or_intro(logic_from_truth(local,proof_equation(eq_reflexive(a))),eq_value(a,unary(i?boolean.P0:boolean.P1,p)),i!=0),set_upair_membership(a,unary(boolean.P0,p),unary(boolean.P1,p)));
    Theorem incidence=topology_implication("grid-edge-set-incidence",p,term(boolean.Pair,grid,a),bool_implications_conjoin(edge,typed));
    hit=fol_eq_rewrite_bounded(hit,logic_eq_symmetry(incidence),NULL);
    hit=fol_eq_rewrite_bounded(hit,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(selected)),a,true),NULL);
    Theorem big=set_bigunion_membership(a,X);
    hit=fol_rewrite_reverse(fol_exists_intro(get_thm(big)->f,e,bool_implications_conjoin(member,hit)),big);
    Theorem facts=bool_implications_conjoin(typed,hit);
    Symbol predicate=term(boolean.And,term(vertex,context.Bvar0,ctx_lift(grid)),set_in(context.Bvar0,ctx_lift(set_bigunion(X))));
    branches[i]=fol_eq_rewrite_bounded(facts,fol_predicate_congruence(logic_eq_symmetry(same),predicate),NULL);
  }
  Theorem forward=logic_curry(fol_align_conclusion_bounded(logic_or_cases(cases,branches[0],branches[1]),right,NULL));
  h=term(boolean.And,g,right);Theorem given=logic_and_right(logic_assume(h)),typed=logic_and_left(given);
  Theorem ex=fol_rewrite(logic_and_right(given),set_bigunion_membership(z,X));Symbol e=fol_witness(get_thm(ex)->y,true);
  Theorem parts=fol_exists_eliminate(ex),member=logic_and_left(parts),hit=logic_and_right(parts);
  Symbol p=term(ends,e,grid);
  Theorem selected=topology_implication("grid-edge-endpoints-selected",X,term(boolean.Pair,grid,e),bool_implications_conjoin(logic_weaken(h,logic_assume(g)),member));
  hit=fol_eq_rewrite_bounded(hit,topology_guarded_argument(sets.In,logic_and_right(selected),z,true),NULL);
  Theorem incidence=topology_implication("grid-edge-set-incidence",p,term(boolean.Pair,grid,z),bool_implications_conjoin(logic_and_left(selected),typed));
  hit=fol_eq_rewrite_bounded(hit,incidence,NULL);
  cases=fol_rewrite(hit,set_upair_membership(z,unary(boolean.P0,p),unary(boolean.P1,p)));
  for(unsigned i=0;i<2;++i) {
    Symbol at=eq_value(z,unary(i?boolean.P1:boolean.P0,p)),local=term(boolean.And,h,at);
    ThmBody image=topology_application(topology_application(options[i],sets.In).y,sets.Image);
    Theorem mem=set_image_membership(z,image.x,image.y);
    Theorem inImage=fol_rewrite_reverse(fol_exists_intro(get_thm(mem)->f,e,bool_implications_conjoin(logic_weaken(local,member),logic_and_right(logic_assume(local)))),mem);
    branches[i]=fol_rewrite_reverse(logic_or_intro(inImage,options[1-i],i!=0),definition);
  }
  Theorem backward=logic_curry(fol_align_conclusion_bounded(logic_or_cases(cases,branches[0],branches[1]),left,NULL));
  Theorem result=logic_equivalence(forward,backward);
  traversal_end(&scopes);return result;
}
typedef struct { TraversalScopes base; FolFold extra[16]; } PathScopes;
static void path_scopes(PathScopes *s) {
  traversal_scopes(&s->base);
  Symbol ops[]={require_grid_edge_path(topology_state),require_walk_end(topology_state),require_vertex_simple_walk(topology_state),require_rectilinear_walk(topology_state),require_function_image(topology_state),require_append_walk(topology_state),require_cardinality(topology_state),require_natural_successor(topology_state),require_to_nat(topology_state),require_successor(topology_state),require_to_cpx(topology_state),require_axis_aligned(topology_state),require_walk_edges(topology_state),require_edge_star(topology_state),require_grid_edge_degree_two(topology_state),sets.Disjoint};
  FolOperator interfaces[16];
  for(unsigned i=0;i<16;++i)interfaces[i]=(FolOperator){ops[i],i==12?2:0,(i==1 || i==4)?1:-1};
  fol_operators_begin(s->extra,16,interfaces);
}
static void path_end(PathScopes *s) {
  fol_operators_end(s->extra,16);
  traversal_end(&s->base);
}
static Theorem vertex_normalized(Symbol z,Symbol grid,Theorem vertex) {
  Theorem member=logic_and_left(fol_rewrite(vertex,topology_opened(require_grid_vertex(topology_state),z,grid)));
  Theorem typed=fol_rewrite(member,complex_equation(topology_state,"cpx-set-membership",z,z));
  return fol_apply_bounded(logic_from_truth(get_thm(vertex)->x,complex_truth(topology_state,"cpx-normalize",z,z)),typed,NULL);
}
static Theorem extend_path(Symbol w,Symbol z,Symbol env,Theorem simple,Theorem edges,Theorem step,Theorem fresh) {
  Symbol g=get_thm(simple)->x,grid=unary(boolean.P1,env),path=require_grid_edge_path(topology_state),append=require_append_walk(topology_state),range=require_function_image(topology_state);
  Symbol end=unary(require_walk_end(topology_state),w),pair=term(boolean.Pair,end,z);
  Theorem edge=logic_and_left(step),verts=topology_implication("grid-edge-vertices",pair,grid,edge),norm=vertex_normalized(z,grid,logic_and_right(verts));
  Theorem aligned=topology_implication("grid-edge-aligned",pair,grid,edge);
  Symbol oldrange=unary(range,(w));
  Theorem normalizedFresh=fol_eq_rewrite_bounded(fresh,logic_eq_argument(boolean.Not,topology_guarded_argument(sets.In,logic_eq_symmetry(norm),oldrange,false),Y,false),NULL);
  Theorem newSimple=topology_implication("append-walk-simple",w,z,bool_implications_conjoin(simple,bool_implications_conjoin(aligned,normalizedFresh)));
  Theorem valid=logic_and_left(fol_rewrite(simple,topology_opened(require_vertex_simple_walk(topology_state),w,w)));
  ThmBody edgeApp=topology_application(get_thm(edges)->y,require_walk_edges(topology_state));
  Symbol lastPair=term(boolean.Pair,end,unary(require_to_cpx(topology_state),z));
  Theorem pairChange=topology_guarded_argument(boolean.Pair,logic_eq_symmetry(norm),end,true);
  Theorem stepChange=fol_object_congruence(pairChange,edgeApp.y);
  Theorem last=fol_eq_rewrite_bounded(step,stepChange,NULL);
  Theorem evaluation=topology_chain(ite_round_definition(ctx_let(lastPair,edgeApp.y)),fol_evaluate(lastPair,edgeApp.y));
  last=fol_rewrite_reverse(fol_align_conclusion_bounded(last,get_thm(evaluation)->f,NULL),evaluation);
  Theorem newEdges=topology_implication("append-walk-edges",term(boolean.Pair,w,z),edgeApp.y,bool_implications_conjoin(valid,bool_implications_conjoin(edges,last)));
  Symbol resultWalk=term(append,w,z),n=topology_walk_count(w),to=unary(require_to_nat(topology_state),n);
  Theorem length=topology_walk_append_count(w,z,valid);length=topology_equal_chain(length,topology_exact_under(g,topology_opened(require_natural_successor(topology_state),n,n)));
  Theorem nonzero=logic_from_truth(g,topology_walk_set_truth("successor-nonzero",to,to));
  nonzero=fol_eq_rewrite_bounded(nonzero,logic_eq_argument(boolean.Not,topology_guarded_argument(equality_axioms.Eq,logic_eq_symmetry(length),boolean.False,false),Y,false),NULL);
  Theorem def=topology_opened(path,resultWalk,env),result=fol_rewrite_reverse(fol_align_conclusion_bounded(bool_implications_conjoin(newSimple,bool_implications_conjoin(nonzero,newEdges)),get_thm(def)->f,NULL),def);
  return result;
}
PROFILE_STATIC_PROOF(grid_edge_path_append,(void),()) {
  const char *deps[]={"append-walk-simple","append-walk-edges","grid-edge-vertices","grid-edge-aligned"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_set_theory_theorem(topology_state,set_theory_challenge("successor-nonzero"));
  require_complex_theorem(topology_state,complex_challenge("cpx-normalize"));
  require_complex_theorem(topology_state,complex_challenge("cpx-set-membership"));
  PathScopes scopes;path_scopes(&scopes);
  ThmBody law=traversal_law("grid-edge-path-append");Symbol g=law.x,w=boolean.P0,z=boolean.P1,path=require_grid_edge_path(topology_state);
  Theorem given=logic_assume(g),parts=fol_rewrite(logic_and_left(given),topology_opened(path,w,Y)),rest=logic_and_right(given),step=logic_and_left(rest),fresh=logic_and_right(rest),simple=logic_and_left(parts),edges=logic_and_right(logic_and_right(parts));
  Theorem result=extend_path(w,z,Y,simple,edges,step,fresh);
  path_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_edge_path_exists,(void),()) {
  const char *deps[]={"grid-edge-path-append","grid-edge-endpoints-selected","grid-edge-distinct","zero-walk-simple","zero-walk-edges","zero-walk-endpoints","zero-walk-vertex-image"};
  for(unsigned i=0;i<7;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  PathScopes scopes;path_scopes(&scopes);
  ThmBody law=traversal_law("grid-edge-path-exists");Symbol g=law.x,e=set_nonempty_witness(X),env=term(boolean.Pair,X,Y);
  Theorem family=logic_and_left(logic_assume(g)),member=bool_implication_transitive(logic_and_right(logic_assume(g)),set_nonempty_member(X));
  Theorem selected=topology_implication("grid-edge-endpoints-selected",X,term(boolean.Pair,Y,e),bool_implications_conjoin(family,member));
  Symbol p=term(require_grid_edge_endpoints(topology_state),e,Y),a=unary(boolean.P0,p),b=unary(boolean.P1,p),pair=term(boolean.Pair,a,b),edgeOp=require_grid_edge(topology_state);
  Theorem edge=logic_and_left(selected),first=topology_opened(edgeOp,p,Y),second=topology_opened(edgeOp,pair,Y);
  edge=fol_rewrite(edge,topology_chain(topology_chain(first,fol_equal(get_thm(first)->f,get_thm(second)->f)),proof_symm(second)));
  Theorem endpoints=topology_implication("grid-edge-vertices",pair,Y,edge),norm=vertex_normalized(a,Y,logic_and_left(endpoints));
  Theorem distinct=topology_implication("grid-edge-distinct",pair,Y,edge);
  member=fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,logic_and_right(selected),X,false),NULL);
  Symbol w=unary(require_zero_walk(topology_state),a),range=unary(require_function_image(topology_state),(w));
  Theorem ends=logic_from_truth(g,topology_truth("zero-walk-endpoints",a,a)),end=topology_equal_chain(logic_and_right(ends),norm);
  Symbol stepBody=term(boolean.And,term(edgeOp,term(boolean.Pair,context.Bvar0,ctx_lift(b)),ctx_lift(Y)),set_in(term(require_axis_trace(topology_state),context.Bvar0,ctx_lift(b)),ctx_lift(X)));
  Theorem step=fol_eq_rewrite_bounded(bool_implications_conjoin(edge,member),fol_object_congruence(logic_eq_symmetry(end),stepBody),NULL);
  Theorem image=logic_from_truth(g,topology_truth("zero-walk-vertex-image",a,a));image=topology_equal_chain(image,fol_object_congruence(norm,set_singleton(context.Bvar0)));
  Theorem fresh=fol_rewrite(distinct,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(a,b)));
  fresh=fol_rewrite_reverse(fresh,proof_diagonal_congruence(boolean.Not,set_singleton_membership(b,a)));
  fresh=fol_eq_rewrite_bounded(fresh,logic_eq_argument(boolean.Not,topology_guarded_argument(sets.In,logic_eq_symmetry(image),b,true),Y,false),NULL);
  Symbol pred=term(boolean.And,term(edgeOp,context.Bvar0,ctx_lift(Y)),set_in(term(require_axis_trace(topology_state),unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)),ctx_lift(X)));
  Theorem edges=logic_from_truth(g,topology_truth("zero-walk-edges",a,pred)),simple=logic_from_truth(g,topology_truth("zero-walk-simple",a,a));
  Theorem path=extend_path(w,b,env,simple,edges,step,fresh);
  Symbol next=term(require_append_walk(topology_state),w,b);
  Theorem result=fol_exists_intro(law.y,next,path);(void)range;
  path_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_edge_maximal_path,(void),()) {
  const char *deps[]={"grid-edge-path-append","append-walk-vertex-image","grid-edge-vertices-finite","grid-edge-vertices-member","grid-edge-vertices","grid-edge-endpoints"};
  for(unsigned i=0;i<6;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_set_theory_theorem(topology_state,set_theory_challenge("minimum-value"));
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-remove-cardinality"));
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-subset"));
  (void)set_difference_union(X,Y,X);
  PathScopes scopes;path_scopes(&scopes);
  ThmBody law=traversal_law("grid-edge-maximal-path");Symbol g=law.x,carrier=term(require_grid_edge_vertices(topology_state),X,Y),path=require_grid_edge_path(topology_state),range=require_function_image(topology_state),card=require_cardinality(topology_state),env=term(boolean.Pair,X,Y);
  Symbol predicate=term(path,context.Bvar0,ctx_lift(env)),value=unary(card,set_difference(ctx_lift(carrier),unary(range,context.Bvar0)));
  Theorem given=logic_assume(g),finite=logic_and_left(given),rest=logic_and_right(given),family=logic_and_left(rest),exists=logic_and_right(rest);
  Theorem minimum=topology_walk_set_apply("minimum-value",predicate,value,exists);
  Symbol w=fol_witness(get_thm(minimum)->y,true);Theorem parts=fol_exists_eliminate(minimum),selected=logic_and_left(parts),noSmaller=logic_and_right(parts);
  selected=fol_align_conclusion_bounded(selected,term(path,w,env),NULL);
  Symbol at=get_thm(fol_evaluate(w,fol_body(law.y,true)))->f,all=topology_application(at,boolean.And).y,z=fol_witness(all,false);
  ThmBody stepLaw=topology_application(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,stepLaw.x),miss=unary(boolean.Not,stepLaw.y),local=term(boolean.And,h,miss),end=unary(require_walk_end(topology_state),w),pair=term(boolean.Pair,end,z),segment=term(require_axis_trace(topology_state),end,z),oldRange=unary(range,(w));
  Theorem step=logic_and_right(logic_and_left(logic_assume(local))),edge=logic_and_left(step),membership=logic_and_right(step),fresh=logic_and_right(logic_assume(local));
  Theorem appended=topology_implication("grid-edge-path-append",term(boolean.Pair,w,z),env,bool_implications_conjoin(logic_weaken(local,selected),bool_implications_conjoin(step,fresh)));
  Symbol next=term(require_append_walk(topology_state),w,z),newRange=unary(range,(next));
  Theorem vertices=topology_implication("grid-edge-vertices",pair,Y,edge),vertex=logic_and_right(vertices),norm=vertex_normalized(z,Y,vertex);
  Theorem onEdge=logic_and_right(topology_implication("grid-edge-endpoints",pair,Y,edge));
  Theorem big=set_bigunion_membership(z,X),onSupport=fol_rewrite_reverse(fol_exists_intro(get_thm(big)->f,segment,bool_implications_conjoin(membership,onEdge)),big);
  Theorem characterization=topology_implication("grid-edge-vertices-member",X,term(boolean.Pair,Y,z),logic_weaken(local,family));
  Theorem inCarrier=fol_eq_rewrite_bounded(bool_implications_conjoin(vertex,onSupport),logic_eq_symmetry(characterization),NULL);
  Symbol unused=set_difference(carrier,oldRange),newUnused=set_difference(carrier,newRange),removed=set_difference(unused,set_singleton(z));
  Theorem inUnused=fol_rewrite_reverse(bool_implications_conjoin(inCarrier,fresh),set_difference_membership(z,carrier,oldRange));
  Theorem carrierFinite=topology_implication("grid-edge-vertices-finite",X,Y,logic_weaken(local,finite));
  Theorem unusedFinite=fol_apply_bounded(logic_from_truth(local,topology_cardinal_truth("finite-subset",unused,carrier)),bool_implications_conjoin(carrierFinite,logic_from_truth(local,set_difference_subset(carrier,oldRange))),NULL);
  Theorem decrease=fol_apply_bounded(logic_from_truth(local,topology_cardinal_truth("finite-remove-cardinality",unused,z)),bool_implications_conjoin(unusedFinite,inUnused),NULL);
  Theorem simple=logic_and_left(fol_rewrite(logic_weaken(local,selected),topology_opened(path,w,env)));
  Theorem valid=logic_and_left(fol_rewrite(simple,topology_opened(require_vertex_simple_walk(topology_state),w,w)));
  Theorem image=topology_implication("append-walk-vertex-image",w,z,valid);
  Theorem replace=topology_guarded_argument(sets.Union2,fol_object_congruence(norm,set_singleton(context.Bvar0)),oldRange,true);
  image=topology_equal_chain(image,replace);
  Theorem unusedEq=fol_object_congruence(image,set_difference(ctx_lift(carrier),context.Bvar0));
  unusedEq=topology_equal_chain(unusedEq,topology_exact_under(local,set_difference_union(carrier,oldRange,set_singleton(z))));
  Theorem size=fol_object_congruence(unusedEq,unary(card,context.Bvar0));
  size=fol_align_conclusion_bounded(size,eq_value(unary(card,newUnused),unary(card,removed)),NULL);
  decrease=fol_eq_rewrite_bounded(decrease,topology_guarded_argument(sets.In,logic_eq_symmetry(size),unary(card,unused),false),NULL);
  Theorem noDecrease=fol_apply_bounded(fol_all_eliminate(logic_weaken(local,noSmaller),next),appended,NULL);
  noDecrease=fol_align_conclusion_bounded(noDecrease,unary(boolean.Not,get_thm(decrease)->y),NULL);
  Theorem impossible=logic_contradiction(decrease,noDecrease,boolean.False),notMiss=topology_negate_after_contradiction(impossible);
  Theorem included=fol_rewrite(notMiss,proof_equation_symm(proof_instantiate(boolean.involution,stepLaw.y,stepLaw.y)));
  Theorem every=fol_all_intro(all,logic_curry(included));
  Theorem result=fol_exists_intro(law.y,w,bool_implications_conjoin(selected,every));
  path_end(&scopes);return result;
}
static Theorem edge_pair_shape(Symbol p,Symbol grid) {
  Symbol edge=require_grid_edge(topology_state),pair=term(boolean.Pair,unary(boolean.P0,p),unary(boolean.P1,p));
  Theorem a=topology_opened(edge,p,grid),b=topology_opened(edge,pair,grid);
  return topology_chain(topology_chain(a,fol_equal(get_thm(a)->f,get_thm(b)->f)),proof_symm(b));
}
static Theorem star_member(Symbol e,Symbol family,Symbol v) {
  Theorem def=topology_opened(require_edge_star(topology_state),family,v);
  ThmBody select=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem result=topology_chain(proof_congruence(sets.In,proof_refl(e),def),set_select_membership(e,select.x,select.y));
  Theorem eval=fol_evaluate(e,select.y);
  result=topology_chain(result,proof_congruence(boolean.And,proof_refl(set_in(e,family)),eval));
  return topology_chain(result,fol_equal(get_thm(result)->f,term(boolean.And,set_in(e,family),set_in(v,e))));
}
PROFILE_STATIC_PROOF(grid_edge_star_neighbor,(void),()) {
  const char *deps[]={"grid-edge-endpoints-selected","grid-edge-set-incidence","grid-edge-symmetric","grid-edge-aligned","axis-trace-symmetric"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  PathScopes scopes;path_scopes(&scopes);
  ThmBody law=traversal_law("grid-edge-star-neighbor");Symbol g=law.x,es=boolean.P0,v=boolean.P1,grid=unary(boolean.P0,Y),e=unary(boolean.P1,Y);
  Theorem given=logic_assume(g),family=logic_and_left(given),rest=logic_and_right(given),vertex=logic_and_left(rest),member=fol_rewrite(logic_and_right(rest),star_member(e,es,v));
  Theorem selected=topology_implication("grid-edge-endpoints-selected",es,term(boolean.Pair,grid,e),bool_implications_conjoin(family,logic_and_left(member)));
  Symbol p=term(require_grid_edge_endpoints(topology_state),e,grid),a=unary(boolean.P0,p),b=unary(boolean.P1,p),axis=require_axis_trace(topology_state),edgeOp=require_grid_edge(topology_state);
  Theorem hit=fol_eq_rewrite_bounded(logic_and_right(member),topology_guarded_argument(sets.In,logic_and_right(selected),v,true),NULL);
  Theorem incidence=topology_implication("grid-edge-set-incidence",p,term(boolean.Pair,grid,v),bool_implications_conjoin(logic_and_left(selected),vertex));
  hit=fol_eq_rewrite_bounded(hit,incidence,NULL);
  Theorem cases=fol_rewrite(hit,set_upair_membership(v,a,b)),branches[2];
  Symbol options[]={eq_value(v,a),eq_value(v,b)},points[]={a,b};
  Theorem forward=fol_rewrite(logic_and_left(selected),edge_pair_shape(p,grid));
  for(unsigned i=0;i<2;++i) {
    Symbol local=term(boolean.And,g,options[i]),chosen=points[1-i],first=points[i],pair=term(boolean.Pair,first,chosen);
    Theorem same=logic_and_right(logic_assume(local)),edge=logic_weaken(local,forward),shape=logic_weaken(local,logic_and_right(selected));
    if(i) {
      Theorem symmetric=topology_implication("grid-edge-symmetric",term(boolean.Pair,a,b),grid,edge);
      edge=fol_align_conclusion_bounded(symmetric,term(edgeOp,pair,grid),NULL);
      Theorem aligned=topology_implication("grid-edge-aligned",term(boolean.Pair,a,b),grid,logic_weaken(local,forward));
      shape=topology_equal_chain(shape,topology_implication("axis-trace-symmetric",a,b,aligned));
    }
    Theorem changed=topology_guarded_argument(boolean.Pair,logic_eq_symmetry(same),chosen,false);
    edge=fol_eq_rewrite_bounded(edge,topology_guarded_argument(edgeOp,changed,grid,false),NULL);
    shape=topology_equal_chain(shape,topology_guarded_argument(axis,logic_eq_symmetry(same),chosen,false));
    branches[i]=fol_exists_intro(law.y,chosen,bool_implications_conjoin(edge,shape));
  }
  Theorem result=logic_or_cases(cases,branches[0],branches[1]);
  path_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_edge_star_other,(void),()) {
  PathScopes scopes;path_scopes(&scopes);
  ThmBody law=traversal_law("grid-edge-star-other");Symbol g=law.x,es=boolean.P0,v=boolean.P1,grid=unary(boolean.P0,Y),e=unary(boolean.P1,Y),star=term(require_edge_star(topology_state),es,v);
  Theorem given=logic_assume(g),rest=logic_and_right(given),member=fol_align_conclusion_bounded(logic_and_right(rest),set_in(e,star),NULL);
  Theorem degree=fol_rewrite(logic_and_left(given),topology_opened(require_grid_edge_degree_two(topology_state),es,grid));
  Theorem exists=fol_apply_bounded(fol_all_eliminate(degree,v),bool_implications_conjoin(logic_and_left(rest),set_member_nonempty(star,e,member)),NULL);
  Symbol p=fol_witness(get_thm(exists)->y,true),a=unary(boolean.P0,p),b=unary(boolean.P1,p);Theorem parts=fol_exists_eliminate(exists),different=logic_and_left(parts),shape=logic_and_right(parts);
  Symbol test=eq_value(a,e),choices[]={test,unary(boolean.Not,test)};Theorem branches[2];
  Theorem cases=logic_from_truth(g,proof_symm(bool_or_complement(test)));
  for(unsigned i=0;i<2;++i) {
    Symbol h=term(boolean.And,g,choices[i]),chosen=i?a:b;
    Theorem neq=logic_and_right(logic_assume(h));
    if(!i) {
      Theorem shifted=topology_guarded_argument(equality_axioms.Eq,neq,b,false);
      shifted=logic_eq_argument(boolean.Not,shifted,Y,false);
      neq=fol_eq_rewrite_bounded(logic_weaken(h,different),shifted,NULL);
      neq=fol_rewrite(neq,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(e,b)));
    }
    Theorem inPair=fol_rewrite_reverse(logic_or_intro(logic_from_truth(h,proof_equation(eq_reflexive(chosen))),eq_value(chosen,i?b:a),!i),set_upair_membership(chosen,a,b));
    Theorem inStar=fol_eq_rewrite_bounded(inPair,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_weaken(h,shape)),chosen,true),NULL);
    branches[i]=fol_exists_intro(law.y,chosen,bool_implications_conjoin(inStar,neq));
  }
  Theorem result=logic_or_cases(cases,branches[0],branches[1]);
  path_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(polygon_edge_set_contained,(void),()) {
  const char *deps[]={"polygon-edge-step","polygon-edge-close"};for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_set_theory_theorem(topology_state,set_theory_challenge("successor-membership"));
  PathScopes scopes;path_scopes(&scopes);FolFold folds[2];
  Symbol trace=require_polygon_edge_trace(topology_state),indexed=require_polygon_edge(topology_state),apply=require_graph_apply(topology_state),ops[]={trace,apply};for(unsigned j=0;j<2;++j)fol_fold_begin(folds+j,ops[j]);
  ThmBody law=traversal_law("polygon-edge-set-contained");Symbol g=law.x,family=unary(require_polygon_edge_set(topology_state),X),z=set_subset_witness(family,Y),h=term(boolean.And,g,set_in(z,family)),n=topology_walk_count(X);
  Theorem given=logic_weaken(h,logic_assume(g)),natural=fol_align_conclusion_bounded(logic_and_left(given),unary(require_natural(topology_state),n),NULL),rest=logic_and_right(given),edgeFacts=logic_and_left(rest),closing=logic_and_right(rest);
  Theorem def=topology_opened(require_polygon_edge_set(topology_state),X,X);ThmBody image=topology_application(get_thm(def)->f,sets.Image);
  Theorem member=fol_rewrite(logic_and_right(logic_assume(h)),proof_congruence(sets.In,proof_refl(z),def));
  Theorem ex=fol_rewrite(member,set_image_membership(z,image.x,image.y));Symbol k=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex),bound=logic_and_left(parts),same=logic_and_right(parts);
  Theorem next=topology_walk_next_as_successor(n,natural),fixed=topology_walk_fixed_natural(n,natural);
  bound=fol_eq_rewrite_bounded(bound,topology_guarded_argument(sets.In,next,k,true),NULL);
  Theorem cases=fol_rewrite(bound,topology_exact_truth(topology_walk_set_truth("successor-membership",n,k)));ThmBody alternatives=topology_application(get_thm(cases)->y,boolean.Or);Symbol options[]={alternatives.x,alternatives.y};Theorem branches[2];
  for(unsigned j=0;j<2;++j) {
    Symbol local=term(boolean.And,h,options[j]);Theorem condition=logic_and_right(logic_assume(local)),edge,contained;
    if(!j) {
      Theorem normalized=fol_eq_rewrite_bounded(condition,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_weaken(local,fixed)),k,true),NULL);
      edge=topology_implication("polygon-edge-step",X,k,normalized);
      ThmBody use=topology_application(get_thm(edgeFacts)->y,require_walk_edges(topology_state));
      Theorem all=fol_rewrite(logic_weaken(local,edgeFacts),topology_opened(require_walk_edges(topology_state),X,use.y));
      contained=fol_apply_bounded(fol_all_eliminate(all,k),condition,NULL);
    } else {
      edge=topology_equal_chain(topology_guarded_argument(indexed,condition,X,true),topology_guarded_argument(indexed,logic_eq_symmetry(logic_weaken(local,fixed)),X,true));
      edge=topology_equal_chain(edge,logic_from_truth(local,topology_truth("polygon-edge-close",X,X)));
      contained=logic_weaken(local,closing);
    }
    Symbol body=term(require_axis_trace(topology_state),unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0));
    Theorem transported=fol_object_congruence(edge,body),traceDef=topology_opened(trace,X,k);
    ThmBody transportedEq=topology_application(get_thm(transported)->y,equality_axioms.Eq);
    Theorem match=fol_match(get_thm(traceDef)->f,transportedEq.x);
    if(!match) {
      Theorem endpointDef=topology_opened(indexed,X,k);
      Theorem projected=proof_congruence(require_axis_trace(topology_state),proof_diagonal_congruence(boolean.P0,endpointDef),proof_diagonal_congruence(boolean.P1,endpointDef));
      traceDef=topology_chain(traceDef,topology_chain(fol_equal(get_thm(traceDef)->f,get_thm(projected)->f),proof_symm(projected)));
      match=fol_equal(get_thm(traceDef)->f,transportedEq.x);
    }
    traceDef=topology_chain(traceDef,match);
    Theorem shape=topology_equal_chain(topology_exact_under(local,traceDef),transported);
    contained=fol_eq_rewrite_bounded(contained,topology_guarded_argument(sets.In,logic_eq_symmetry(shape),Y,false),NULL);
    branches[j]=fol_eq_rewrite_bounded(contained,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_weaken(local,same)),Y,false),NULL);
  }
  Theorem result=set_subset_intro(family,Y,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  for(int j=1;j>=0;--j)fol_fold_end(folds+j);
  path_end(&scopes);return result;
}
static Theorem path_edges_component(Symbol w,Theorem edges,bool second) {
  Symbol op=require_walk_edges(topology_state);ThmBody applied=topology_application(get_thm(edges)->y,op),body=topology_application(applied.y,boolean.And);
  Theorem original=fol_rewrite(edges,topology_opened(op,w,applied.y)),def=topology_opened(op,w,second?body.y:body.x);
  Symbol all=get_thm(def)->f,k=fol_witness(all,false);ThmBody point=topology_application(get_thm(fol_evaluate(k,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,get_thm(edges)->x,point.x);
  Theorem both=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,original),k),logic_and_right(logic_assume(h)),NULL);
  Theorem part=second?logic_and_right(both):logic_and_left(both);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(part)),def);
}
static Theorem natural_self_successor(Symbol n,Symbol guard) {
  Theorem member=topology_exact_truth(topology_walk_set_truth("successor-membership",n,n));
  Theorem cases=logic_or_intro(logic_from_truth(guard,proof_equation(eq_reflexive(n))),set_in(n,n),true);
  return fol_rewrite_reverse(cases,member);
}
PROFILE_STATIC_PROOF(grid_edge_path_cycle_suffix,(void),()) {
  const char *deps[]={"slice-walk-simple","slice-walk-edges","slice-walk-graph","slice-walk-endpoints","reflected-index-bounds","polygon-edge-set-contained"};
  for(unsigned i=0;i<6;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *setDeps[]={"nat-predecessor","nat-member","nat-successor","ordinal-successor-comparison","transitive-successor-subset","successor-membership"};
  for(unsigned i=0;i<6;++i)require_set_theory_theorem(topology_state,set_theory_challenge(setDeps[i]));
  require_arithmetic_theorem(topology_state,arithmetic_challenge("int-less-natural"));
  require_arithmetic_theorem(topology_state,arithmetic_challenge("int-less-translate"));
  /* Build the arithmetic template before the geometric operator folds. */
  (void)arithmetic_difference_restore(topology_state,X,Y);
  PathScopes scopes;path_scopes(&scopes);FolFold more[7];
  Symbol ops[]={require_slice_walk(topology_state),require_integer_sub(topology_state),require_integer_add(topology_state),require_integer_less(topology_state),require_natural(topology_state),require_graph_apply(topology_state),require_walk_start(topology_state)};
  for(unsigned i=0;i<7;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  ThmBody law=traversal_law("grid-edge-path-cycle-suffix");Symbol g=law.x,env=unary(boolean.P0,Y),i=unary(boolean.P1,Y),es=unary(boolean.P0,env),grid=unary(boolean.P1,env),n=topology_walk_count(X),q=set_bigunion(n),apply=require_graph_apply(topology_state),end=require_walk_end(topology_state),start=require_walk_start(topology_state),to=require_to_nat(topology_state),add=require_integer_add(topology_state),axis=require_axis_trace(topology_state),edge=require_grid_edge(topology_state);
  Theorem given=logic_assume(g),path=fol_rewrite(logic_and_left(given),topology_opened(require_grid_edge_path(topology_state),X,env)),simple=logic_and_left(path),tail=logic_and_right(path),edges=logic_and_right(tail),rest=logic_and_right(given),closing=logic_and_right(rest);
  Theorem valid=logic_and_left(fol_rewrite(simple,topology_opened(require_vertex_simple_walk(topology_state),X,X))),natural=logic_and_left(fol_rewrite(valid,topology_walk_structure(X)));
  natural=fol_align_conclusion_bounded(natural,unary(require_natural(topology_state),n),NULL);
  Theorem predecessor=topology_walk_set_apply("nat-predecessor",n,n,bool_implications_conjoin(natural,logic_and_left(tail)));
  Theorem qInN=fol_eq_rewrite_bounded(natural_self_successor(q,g),topology_guarded_argument(sets.In,logic_and_right(predecessor),q,true),NULL);
  Theorem ni,nd,restore,large;topology_subarc_span(i,q,n,natural,logic_and_left(rest),qInN,&ni,&nd,&restore,&large);
  Symbol d=term(require_integer_sub(topology_state),n,i),span=term(boolean.Pair,i,d),w=term(require_slice_walk(topology_state),X,span);
  Theorem iFixed=topology_walk_fixed_natural(i,ni),dFixed=topology_walk_fixed_natural(d,nd),nFixed=topology_walk_fixed_natural(n,natural);
  Theorem sum=topology_equal_chain(topology_guarded_argument(add,iFixed,unary(to,d),false),topology_guarded_argument(add,dFixed,i,true));sum=topology_equal_chain(sum,restore);
  Theorem bound=fol_eq_rewrite_bounded(natural_self_successor(n,g),topology_guarded_argument(sets.In,logic_eq_symmetry(sum),unary(require_successor(topology_state),n),false),NULL);
  Theorem newSimple=topology_implication("slice-walk-simple",X,span,bool_implications_conjoin(simple,bound));
  ThmBody edgeBody=topology_application(get_thm(edges)->y,require_walk_edges(topology_state));
  Theorem newEdges=topology_implication("slice-walk-edges",term(boolean.Pair,X,span),edgeBody.y,bool_implications_conjoin(natural,bool_implications_conjoin(bound,edges)));
  Theorem shape=logic_from_truth(g,topology_truth("slice-walk-graph",X,span)),length=topology_equal_chain(logic_and_left(shape),dFixed);
  Theorem enough=fol_eq_rewrite_bounded(large,topology_guarded_argument(sets.In,logic_eq_symmetry(length),boolean.True,true),NULL);
  Theorem endpoints=logic_from_truth(g,topology_truth("slice-walk-endpoints",X,span));
  Theorem first=topology_equal_chain(logic_and_left(endpoints),topology_guarded_argument(apply,iFixed,X,true));
  Theorem last=topology_equal_chain(logic_and_right(endpoints),topology_guarded_argument(apply,sum,X,true));
  Theorem oldEnd=topology_equal_chain(topology_exact_under(g,topology_opened(end,X,X)),topology_guarded_argument(apply,nFixed,X,true));last=topology_equal_chain(last,logic_eq_symmetry(oldEnd));
  Theorem pairChange=logic_eq_congruence(boolean.Pair,last,first),newClosing=fol_eq_rewrite_bounded(logic_and_left(closing),topology_guarded_argument(edge,logic_eq_symmetry(pairChange),grid,false),NULL);
  Theorem def=topology_opened(require_grid_polygon(topology_state),w,grid);
  Theorem polygon=fol_rewrite_reverse(fol_align_conclusion_bounded(bool_implications_conjoin(newSimple,bool_implications_conjoin(path_edges_component(w,newEdges,false),bool_implications_conjoin(newClosing,enough))),get_thm(def)->f,NULL),def);
  Theorem closingIn=fol_eq_rewrite_bounded(logic_and_right(closing),topology_guarded_argument(sets.In,logic_eq_symmetry(topology_equal_chain(topology_guarded_argument(axis,last,unary(start,w),false),topology_guarded_argument(axis,first,unary(end,X),true))),es,false),NULL);
  Theorem newNatural=logic_and_left(fol_rewrite(logic_and_left(fol_rewrite(newSimple,topology_opened(require_vertex_simple_walk(topology_state),w,w))),topology_walk_structure(w)));
  Theorem contained=topology_implication("polygon-edge-set-contained",w,es,bool_implications_conjoin(newNatural,bool_implications_conjoin(path_edges_component(w,newEdges,true),closingIn)));
  Theorem result=fol_exists_intro(law.y,w,bool_implications_conjoin(polygon,contained));
  for(int j=6;j>=0;--j)fol_fold_end(more+j);
  path_end(&scopes);(void)start;return result;
}
static Theorem grid_edge_path_other_end_core(bool noLeaves) {
  const char *starLaw=noLeaves?"grid-edge-no-leaves-star-other":"grid-edge-star-other";
  const char *deps[]={starLaw,"grid-edge-star-neighbor","grid-edge-vertices","grid-edge-endpoints","grid-edge-aligned","axis-trace-symmetric"};
  for(unsigned i=0;i<6;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-predecessor"));
  PathScopes scopes;path_scopes(&scopes);FolFold applyFold;Symbol apply=require_graph_apply(topology_state);proof_recipes_add_constructor(apply);fol_fold_begin(&applyFold,apply);
  ThmBody law=traversal_law(noLeaves?"grid-edge-no-leaves-other-end":"grid-edge-path-other-end");Symbol g=law.x,es=unary(boolean.P0,Y),grid=unary(boolean.P1,Y),n=topology_walk_count(X),q=set_bigunion(n),f=X,end=unary(require_walk_end(topology_state),X),prev=term(apply,f,q),segment=term(require_axis_trace(topology_state),prev,end),pair=term(boolean.Pair,prev,end);
  Theorem given=logic_assume(g),path=fol_rewrite(logic_and_left(given),topology_opened(require_grid_edge_path(topology_state),X,Y)),simple=logic_and_left(path),tail=logic_and_right(path),edges=logic_and_right(tail),rest=logic_and_right(given),family=logic_and_left(rest),degree=logic_and_right(rest);
  Theorem valid=logic_and_left(fol_rewrite(simple,topology_opened(require_vertex_simple_walk(topology_state),X,X))),natural=logic_and_left(fol_rewrite(valid,topology_walk_structure(X)));
  natural=fol_align_conclusion_bounded(natural,unary(require_natural(topology_state),n),NULL);
  Theorem predecessor=topology_walk_set_apply("nat-predecessor",n,n,bool_implications_conjoin(natural,logic_and_left(tail))),qNatural=logic_and_left(predecessor),succ=logic_and_right(predecessor);
  Theorem qInN=fol_eq_rewrite_bounded(natural_self_successor(q,g),topology_guarded_argument(sets.In,succ,q,true),NULL);
  ThmBody app=topology_application(get_thm(edges)->y,require_walk_edges(topology_state));
  Theorem all=fol_rewrite(edges,topology_opened(require_walk_edges(topology_state),X,app.y)),step=fol_apply_bounded(fol_all_eliminate(all,q),qInN,NULL);
  Theorem next=topology_equal_chain(topology_walk_next_as_successor(q,qNatural),succ);
  Theorem toEnd=topology_guarded_argument(apply,next,f,true),endValue=topology_equal_chain(topology_exact_under(g,topology_opened(require_walk_end(topology_state),X,X)),topology_guarded_argument(apply,topology_walk_fixed_natural(n,natural),f,true));
  toEnd=topology_equal_chain(toEnd,logic_eq_symmetry(endValue));
  Symbol predicate=term(boolean.And,term(require_grid_edge(topology_state),term(boolean.Pair,ctx_lift(prev),context.Bvar0),ctx_lift(grid)),set_in(term(require_axis_trace(topology_state),ctx_lift(prev),context.Bvar0),ctx_lift(es)));
  step=fol_eq_rewrite_bounded(step,fol_object_congruence(toEnd,predicate),NULL);
  Theorem edge=logic_and_left(step),inFamily=logic_and_right(step),vertex=logic_and_right(topology_implication("grid-edge-vertices",pair,grid,edge)),endpoint=logic_and_right(topology_implication("grid-edge-endpoints",pair,grid,edge));
  Theorem inStar=fol_rewrite_reverse(bool_implications_conjoin(inFamily,endpoint),star_member(segment,es,end));
  Theorem other=topology_implication(starLaw,term(boolean.Pair,es,end),term(boolean.Pair,grid,segment),bool_implications_conjoin(degree,bool_implications_conjoin(vertex,inStar)));
  Symbol e=fol_witness(get_thm(other)->y,true);Theorem otherParts=fol_exists_eliminate(other);
  Theorem neighbor=topology_implication("grid-edge-star-neighbor",term(boolean.Pair,es,end),term(boolean.Pair,grid,e),bool_implications_conjoin(family,bool_implications_conjoin(vertex,logic_and_left(otherParts))));
  Symbol z=fol_witness(get_thm(neighbor)->y,true);Theorem neighborParts=fol_exists_eliminate(neighbor),neighborEdge=logic_and_left(neighborParts),shape=logic_and_right(neighborParts);
  Theorem member=logic_and_left(fol_rewrite(logic_and_left(otherParts),star_member(e,es,end)));
  member=fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,shape,es,false),NULL);
  Symbol eq=eq_value(z,prev),h=term(boolean.And,g,eq);
  Theorem joined=topology_equal_chain(logic_weaken(h,shape),topology_guarded_argument(require_axis_trace(topology_state),logic_and_right(logic_assume(h)),end,true));
  Theorem aligned=topology_implication("grid-edge-aligned",pair,grid,logic_weaken(h,edge)),symmetry=topology_implication("axis-trace-symmetric",prev,end,aligned);
  joined=topology_equal_chain(joined,logic_eq_symmetry(symmetry));
  Theorem denied=fol_align_conclusion_bounded(logic_weaken(h,logic_and_right(otherParts)),unary(boolean.Not,get_thm(joined)->y),NULL);
  Theorem different=topology_negate_after_contradiction(logic_contradiction(joined,denied,boolean.False));
  Theorem result=fol_exists_intro(law.y,z,bool_implications_conjoin(neighborEdge,bool_implications_conjoin(member,different)));
  fol_fold_end(&applyFold);
  path_end(&scopes);return result;
}
static Theorem grid_edge_cycle_contained_core(bool noLeaves) {
  const char *endLaw=noLeaves?"grid-edge-no-leaves-other-end":"grid-edge-path-other-end";
  const char *deps[]={"grid-edge-path-exists","grid-edge-maximal-path",endLaw,"grid-edge-path-cycle-suffix","grid-edge-distinct"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  (void)fun_range_evaluation(X);
  PathScopes scopes;path_scopes(&scopes);FolFold applyFold;Symbol apply=require_graph_apply(topology_state);proof_recipes_add_constructor(apply);fol_fold_begin(&applyFold,apply);
  ThmBody law=traversal_law(noLeaves?"grid-edge-no-leaves-cycle":"grid-edge-cycle-contained");Symbol g=law.x,env=term(boolean.Pair,X,Y);
  Theorem cycle=noLeaves?logic_assume(g):fol_rewrite(logic_assume(g),topology_opened(require_grid_edge_cycle(topology_state),X,Y)),finite=logic_and_left(cycle),tail=logic_and_right(cycle),nonempty=logic_and_left(tail);tail=logic_and_right(tail);Theorem family=logic_and_left(tail),degree=noLeaves?logic_and_right(tail):logic_and_right(logic_and_right(tail));
  Theorem seed=topology_implication("grid-edge-path-exists",X,Y,bool_implications_conjoin(family,nonempty));
  Theorem maximal=topology_implication("grid-edge-maximal-path",X,Y,bool_implications_conjoin(finite,bool_implications_conjoin(family,seed)));
  Symbol w=fol_witness(get_thm(maximal)->y,true);Theorem parts=fol_exists_eliminate(maximal),path=logic_and_left(parts),terminal=logic_and_right(parts);
  Theorem neighbors=topology_implication(endLaw,w,env,bool_implications_conjoin(path,bool_implications_conjoin(family,degree)));
  Symbol z=fol_witness(get_thm(neighbors)->y,true);Theorem neighbor=fol_exists_eliminate(neighbors),edge=logic_and_left(neighbor),rest=logic_and_right(neighbor),member=logic_and_left(rest),notPrev=logic_and_right(rest);
  Theorem visited=fol_apply_bounded(fol_all_eliminate(terminal,z),bool_implications_conjoin(edge,member),NULL);
  Symbol f=(w),n=topology_walk_count(w),q=set_bigunion(n),end=unary(require_walk_end(topology_state),w);
  Theorem pathParts=fol_rewrite(path,topology_opened(require_grid_edge_path(topology_state),w,env)),simple=logic_and_left(pathParts),valid=logic_and_left(fol_rewrite(simple,topology_opened(require_vertex_simple_walk(topology_state),w,w)));
  Theorem validParts=fol_rewrite(valid,topology_walk_structure(w)),natural=logic_and_left(validParts),functions=logic_and_right(validParts),function=logic_and_left(functions),domain=logic_and_left(logic_and_right(functions));
  natural=fol_align_conclusion_bounded(natural,unary(require_natural(topology_state),n),NULL);
  Theorem range=fol_apply_bounded(logic_from_truth(g,proof_equation(fun_range_evaluation(f))),function,NULL);
  visited=fol_eq_rewrite_bounded(visited,topology_guarded_argument(sets.In,range,z,true),NULL);
  ThmBody image=topology_application(topology_application(get_thm(visited)->y,sets.In).y,sets.Image);
  Theorem ex=fol_rewrite(visited,set_image_membership(z,image.x,image.y));Symbol i=fol_witness(get_thm(ex)->y,true);Theorem origin=fol_exists_eliminate(ex),bound=logic_and_left(origin),same=logic_and_right(origin);
  same=topology_equal_chain(same,topology_exact_under(g,proof_symm(topology_opened(apply,f,i))));
  bound=fol_eq_rewrite_bounded(bound,topology_guarded_argument(sets.In,domain,i,true),NULL);
  bound=fol_eq_rewrite_bounded(bound,topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,natural),i,true),NULL);
  Theorem cases=fol_rewrite(bound,topology_exact_truth(topology_walk_set_truth("successor-membership",n,i)));ThmBody options=topology_application(get_thm(cases)->y,boolean.Or);Theorem branches[2];
  Symbol atLast=term(boolean.And,g,options.y);
  Theorem zIsEnd=topology_equal_chain(logic_weaken(atLast,same),topology_guarded_argument(apply,logic_and_right(logic_assume(atLast)),f,true));
  Theorem endDef=topology_equal_chain(topology_exact_under(atLast,topology_opened(require_walk_end(topology_state),w,w)),topology_guarded_argument(apply,topology_walk_fixed_natural(n,logic_weaken(atLast,natural)),f,true));
  zIsEnd=topology_equal_chain(zIsEnd,logic_eq_symmetry(endDef));
  Theorem different=topology_implication("grid-edge-distinct",term(boolean.Pair,end,z),Y,logic_weaken(atLast,edge));
  branches[1]=logic_contradiction(logic_eq_symmetry(zIsEnd),fol_align_conclusion_bounded(different,unary(boolean.Not,get_thm(logic_eq_symmetry(zIsEnd))->y),NULL),law.y);
  Symbol h=term(boolean.And,g,options.x);
  Theorem predecessor=topology_walk_set_apply("nat-predecessor",n,n,bool_implications_conjoin(logic_weaken(h,natural),logic_weaken(h,logic_and_left(logic_and_right(pathParts)))));
  Theorem before=fol_eq_rewrite_bounded(logic_and_right(logic_assume(h)),topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(predecessor)),i,true),NULL);
  Theorem split=fol_rewrite(before,topology_exact_truth(topology_walk_set_truth("successor-membership",q,i)));ThmBody inner=topology_application(get_thm(split)->y,boolean.Or);Theorem inside[2];
  Symbol atPrev=term(boolean.And,h,inner.y);
  Theorem zIsPrev=topology_equal_chain(logic_weaken(atPrev,same),topology_guarded_argument(apply,logic_and_right(logic_assume(atPrev)),f,true));
  inside[1]=logic_contradiction(zIsPrev,fol_align_conclusion_bounded(logic_weaken(atPrev,notPrev),unary(boolean.Not,get_thm(zIsPrev)->y),NULL),law.y);
  Symbol earlier=term(boolean.And,h,inner.x);
  Symbol predicate=term(boolean.And,term(require_grid_edge(topology_state),term(boolean.Pair,ctx_lift(end),context.Bvar0),ctx_lift(Y)),set_in(term(require_axis_trace(topology_state),ctx_lift(end),context.Bvar0),ctx_lift(X)));
  Theorem chord=fol_eq_rewrite_bounded(bool_implications_conjoin(logic_weaken(earlier,edge),logic_weaken(earlier,member)),fol_object_congruence(logic_weaken(earlier,same),predicate),NULL);
  inside[0]=topology_implication("grid-edge-path-cycle-suffix",w,term(boolean.Pair,env,i),bool_implications_conjoin(logic_weaken(earlier,path),bool_implications_conjoin(logic_and_right(logic_assume(earlier)),chord)));
  inside[0]=fol_align_conclusion_bounded(inside[0],law.y,NULL);
  branches[0]=logic_or_cases(split,inside[0],inside[1]);
  Theorem result=logic_or_cases(cases,branches[0],branches[1]);fol_fold_end(&applyFold);
  path_end(&scopes);return result;
}
static Theorem grid_edge_path_other_end(void){return grid_edge_path_other_end_core(false);}
static Theorem grid_edge_no_leaves_other_end(void){return grid_edge_path_other_end_core(true);}
static Theorem grid_edge_cycle_contained(void){return grid_edge_cycle_contained_core(false);}
static Theorem grid_edge_no_leaves_cycle(void){return grid_edge_cycle_contained_core(true);}
PROFILE_STATIC_PROOF(grid_edge_trace_equality,(void),()) {
  const char *deps[]={"grid-edge-vertices","grid-edge-endpoints","grid-edge-set-incidence","grid-edge-distinct"};for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  PathScopes scopes;path_scopes(&scopes);
  ThmBody law=traversal_law("grid-edge-trace-equality");Symbol g=law.x,a=boolean.P0,b=boolean.P1,points[]={unary(boolean.P0,a),unary(boolean.P1,a)},others[]={unary(boolean.P0,b),unary(boolean.P1,b)};
  Theorem given=logic_assume(g),both=logic_and_left(given),same=logic_and_right(given),first=logic_and_left(both),second=logic_and_right(both);
  Theorem vertices=topology_implication("grid-edge-vertices",a,Y,first),ends=topology_implication("grid-edge-endpoints",a,Y,first),different=topology_implication("grid-edge-distinct",a,Y,first),cases[2];
  for(unsigned i=0;i<2;++i) {
    Theorem member=i?logic_and_right(ends):logic_and_left(ends),vertex=i?logic_and_right(vertices):logic_and_left(vertices);
    member=fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,same,points[i],true),NULL);
    Theorem incidence=topology_implication("grid-edge-set-incidence",b,term(boolean.Pair,Y,points[i]),bool_implications_conjoin(second,vertex));
    member=fol_eq_rewrite_bounded(member,incidence,NULL);
    cases[i]=fol_rewrite(member,set_upair_membership(points[i],others[0],others[1]));
  }
  Theorem def=topology_opened(require_same_grid_edge(topology_state),a,b);Symbol goal=get_thm(def)->f;Theorem outer[2];
  for(unsigned i=0;i<2;++i) {
    Symbol cond=eq_value(points[0],others[i]),h=term(boolean.And,g,cond);Theorem inner[2];
    for(unsigned j=0;j<2;++j) {
      Symbol cond2=eq_value(points[1],others[j]),local=term(boolean.And,h,cond2);
      Theorem e1=logic_weaken(local,logic_and_right(logic_assume(h))),e2=logic_and_right(logic_assume(local));
      if(i==j) {
        Theorem equal=topology_equal_chain(e1,logic_eq_symmetry(e2));
        inner[j]=logic_contradiction(equal,fol_align_conclusion_bounded(logic_weaken(local,different),unary(boolean.Not,get_thm(equal)->y),NULL),goal);
      } else {
        ThmBody options=topology_application(goal,boolean.Or);Symbol other=i?options.x:options.y;
        inner[j]=fol_align_conclusion_bounded(logic_or_intro(bool_implications_conjoin(e1,e2),other,i!=0),goal,NULL);
      }
    }
    outer[i]=logic_or_cases(logic_weaken(h,cases[1]),inner[0],inner[1]);
  }
  Theorem result=fol_rewrite_reverse(logic_or_cases(cases[0],outer[0],outer[1]),def);
  path_end(&scopes);return result;
}
Theorem topology_polygon_trace_as_axis(Symbol w,Symbol k) {
  Symbol edge=require_polygon_edge(topology_state),trace=require_polygon_edge_trace(topology_state),axis=require_axis_trace(topology_state);
  Theorem def=topology_opened(trace,w,k),endpoint=topology_opened(edge,w,k);
  Theorem projected=proof_congruence(axis,proof_diagonal_congruence(boolean.P0,endpoint),proof_diagonal_congruence(boolean.P1,endpoint));
  Theorem direct=fol_match(get_thm(def)->f,get_thm(projected)->out);
  if(direct)return topology_chain(def,direct);
  return topology_chain(def,topology_chain(fol_equal(get_thm(def)->f,get_thm(projected)->f),proof_symm(projected)));
}
PROFILE_STATIC_PROOF(polygon_edge_trace_injective,(void),()) {
  const char *deps[]={"grid-edge-trace-equality","polygon-edge-unoriented-injective","grid-polygon-indexed-edges"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  PathScopes scopes;path_scopes(&scopes);FolFold folds[3];Symbol ops[]={require_polygon_edge(topology_state),require_polygon_edge_trace(topology_state),require_same_grid_edge(topology_state)};for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  ThmBody law=traversal_law("polygon-edge-trace-injective"),imp=topology_application(law.y,boolean.Impl);Symbol g=law.x,h=term(boolean.And,g,imp.x),grid=unary(boolean.P0,Y),indices=unary(boolean.P1,Y),i=unary(boolean.P0,indices),j=unary(boolean.P1,indices);
  Theorem given=logic_and_left(logic_assume(h)),polygon=logic_and_left(given),bounds=logic_and_right(given),parts=fol_rewrite(polygon,topology_opened(require_grid_polygon(topology_state),X,grid)),simple=logic_and_left(parts),large=logic_and_right(logic_and_right(logic_and_right(parts)));
  Theorem valid=logic_and_left(fol_rewrite(simple,topology_opened(require_vertex_simple_walk(topology_state),X,X))),natural=logic_and_left(fol_rewrite(valid,topology_walk_structure(X)));
  Symbol n=topology_walk_count(X);natural=fol_align_conclusion_bounded(natural,unary(require_natural(topology_state),n),NULL);
  Theorem all=topology_implication("grid-polygon-indexed-edges",X,grid,polygon),edge[2];Symbol ks[]={i,j};
  for(unsigned k=0;k<2;++k) {
    Theorem member=k?logic_and_right(bounds):logic_and_left(bounds);
    member=fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(n,natural)),ks[k],true),NULL);
    edge[k]=fol_apply_bounded(fol_all_eliminate(all,ks[k]),member,NULL);
  }
  Theorem equality=topology_equal_chain(topology_exact_under(h,proof_symm(topology_polygon_trace_as_axis(X,i))),logic_and_right(logic_assume(h)));
  equality=topology_equal_chain(equality,topology_exact_under(h,topology_polygon_trace_as_axis(X,j)));
  Symbol ep=term(boolean.Pair,term(ops[0],X,i),term(ops[0],X,j));
  Theorem same=topology_implication("grid-edge-trace-equality",ep,grid,bool_implications_conjoin(bool_implications_conjoin(edge[0],edge[1]),equality));
  Theorem rule=topology_implication("polygon-edge-unoriented-injective",X,indices,bool_implications_conjoin(simple,bool_implications_conjoin(large,bounds)));
  Theorem result=logic_curry(fol_apply_bounded(rule,same,NULL));
  for(int k=2;k>=0;--k)fol_fold_end(folds+k);
  path_end(&scopes);return result;
}
typedef struct {
  Symbol w,grid,g,n,domain,family;
  Theorem polygon,simple,valid,natural,indexed;
} PolygonFamily;
static void polygon_family(PolygonFamily *v,Symbol w,Symbol grid,Theorem polygon) {
  v->w=w;v->grid=grid;v->g=get_thm(polygon)->x;v->polygon=polygon;v->n=topology_walk_count(w);v->domain=unary(require_successor(topology_state),v->n);v->family=unary(require_polygon_edge_set(topology_state),w);
  v->simple=logic_and_left(fol_rewrite(polygon,topology_opened(require_grid_polygon(topology_state),w,grid)));
  v->valid=logic_and_left(fol_rewrite(v->simple,topology_opened(require_vertex_simple_walk(topology_state),w,w)));
  v->natural=logic_and_left(fol_rewrite(v->valid,topology_walk_structure(w)));
  v->natural=fol_align_conclusion_bounded(v->natural,unary(require_natural(topology_state),v->n),NULL);
  v->indexed=topology_implication("grid-polygon-indexed-edges",w,grid,polygon);
}
static Theorem polygon_index_bound(PolygonFamily *v,Symbol k,Theorem bound) {
  Symbol g=get_thm(bound)->x;
  return fol_eq_rewrite_bounded(bound,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(v->n,logic_weaken(g,v->natural))),k,true),NULL);
}
static Theorem polygon_index_type(PolygonFamily *v,Symbol k,Theorem bound) {
  return fol_apply_bounded(fol_all_eliminate(logic_weaken(get_thm(bound)->x,v->indexed),k),polygon_index_bound(v,k,bound),NULL);
}
static Theorem polygon_index_member(PolygonFamily *v,Symbol k,Theorem bound) {
  Symbol g=get_thm(bound)->x,e=term(require_polygon_edge_trace(topology_state),v->w,k);
  Theorem def=topology_opened(require_polygon_edge_set(topology_state),v->w,v->w);ThmBody image=topology_application(get_thm(def)->f,sets.Image);
  Theorem member=set_image_membership(e,image.x,image.y),same=logic_from_truth(g,proof_equation(eq_reflexive(e)));
  Theorem included=fol_rewrite_reverse(fol_exists_intro(get_thm(member)->f,k,bool_implications_conjoin(polygon_index_bound(v,k,bound),same)),member);
  return fol_rewrite_reverse(included,proof_congruence(sets.In,proof_refl(e),def));
}
static Theorem polygon_index_endpoints(PolygonFamily *v,Symbol k,Theorem bound) {
  Symbol g=get_thm(bound)->x,e=term(require_polygon_edge(topology_state),v->w,k),a=unary(boolean.P0,e),b=unary(boolean.P1,e);
  Theorem endpoints=topology_implication("grid-edge-endpoints",e,v->grid,polygon_index_type(v,k,bound));
  Theorem shape=proof_symm(topology_polygon_trace_as_axis(v->w,k));
  Theorem change=proof_congruence(boolean.And,proof_congruence(sets.In,proof_refl(a),shape),proof_congruence(sets.In,proof_refl(b),shape));
  (void)g;return fol_rewrite(endpoints,change);
}
static void polygon_family_scopes(FolFold *folds) {
  Symbol ops[]={require_polygon_edge(topology_state),require_polygon_edge_trace(topology_state),require_graph_apply(topology_state),require_same_grid_edge(topology_state),require_natural(topology_state)};
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
}
PROFILE_STATIC_PROOF(polygon_star_at_index,(void),()) {
  const char *deps[]={"grid-polygon-vertex-degree-two","polygon-edge-trace-injective","polygon-edge-first","grid-polygon-indexed-edges","grid-edge-vertices","grid-edge-endpoints","grid-edge-set-incidence"};for(unsigned i=0;i<7;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  PathScopes scopes;path_scopes(&scopes);FolFold folds[5];polygon_family_scopes(folds);
  ThmBody law=traversal_law("polygon-star-at-index");Symbol g=law.x,grid=unary(boolean.P0,Y),k=unary(boolean.P1,Y),indexed=require_polygon_edge(topology_state),trace=require_polygon_edge_trace(topology_state),apply=require_graph_apply(topology_state),v=term(apply,X,k);
  Theorem given=logic_assume(g),polygon=logic_and_left(given),bound=logic_and_right(given);PolygonFamily view;polygon_family(&view,X,grid,polygon);
  Theorem ex=topology_implication("grid-polygon-vertex-degree-two",X,Y,given);Symbol i=fol_witness(get_thm(ex)->y,true);Theorem data=fol_exists_eliminate(ex),ib=logic_and_left(data),rest=logic_and_right(data),different=logic_and_left(rest);rest=logic_and_right(rest);Theorem incoming=logic_and_left(rest),exhaust=logic_and_right(rest);
  Symbol a=term(trace,X,i),b=term(trace,X,k),star=term(require_edge_star(topology_state),view.family,v),pair=set_upair(a,b);
  Symbol bad=term(boolean.And,g,eq_value(a,b));Theorem equal=topology_implication("polygon-edge-trace-injective",X,term(boolean.Pair,grid,term(boolean.Pair,i,k)),bool_implications_conjoin(logic_weaken(bad,polygon),bool_implications_conjoin(logic_weaken(bad,ib),logic_weaken(bad,bound))));
  equal=fol_apply_bounded(equal,logic_and_right(logic_assume(bad)),NULL);
  Theorem distinct=topology_negate_after_contradiction(logic_contradiction(equal,fol_align_conclusion_bounded(logic_weaken(bad,different),unary(boolean.Not,get_thm(equal)->y),NULL),boolean.False));
  Theorem contains[2];Symbol ks[]={i,k};Theorem bounds[]={ib,bound};
  for(unsigned j=0;j<2;++j) {
    Theorem endpoints=polygon_index_endpoints(&view,ks[j],bounds[j]),hit=j?logic_and_left(endpoints):logic_and_right(endpoints);
    Theorem endpoint=j?logic_from_truth(g,topology_truth("polygon-edge-first",X,k)):incoming;
    hit=fol_eq_rewrite_bounded(hit,topology_guarded_argument(sets.In,endpoint,j?b:a,false),NULL);
    contains[j]=fol_rewrite_reverse(bool_implications_conjoin(polygon_index_member(&view,ks[j],bounds[j]),hit),star_member(j?b:a,view.family,v));
  }
  Theorem backward=bool_implication_transitive(bool_implications_conjoin(contains[0],contains[1]),set_upair_subset(a,b,star));
  Symbol e=set_subset_witness(star,pair),h=term(boolean.And,g,set_in(e,star));Theorem facts=fol_rewrite(logic_and_right(logic_assume(h)),star_member(e,view.family,v));
  Theorem def=topology_opened(require_polygon_edge_set(topology_state),X,X);ThmBody image=topology_application(get_thm(def)->f,sets.Image);
  Theorem entry=fol_rewrite(logic_and_left(facts),proof_congruence(sets.In,proof_refl(e),def));entry=fol_rewrite(entry,set_image_membership(e,image.x,image.y));Symbol j=fol_witness(get_thm(entry)->y,true);Theorem origin=fol_exists_eliminate(entry),jb=logic_and_left(origin),same=logic_and_right(origin);
  jb=fol_eq_rewrite_bounded(jb,topology_guarded_argument(sets.In,topology_walk_next_as_successor(view.n,logic_weaken(h,view.natural)),j,true),NULL);
  Theorem hit=fol_eq_rewrite_bounded(logic_and_right(facts),topology_guarded_argument(sets.In,same,v,true),NULL);
  hit=fol_rewrite(hit,proof_congruence(sets.In,proof_refl(v),topology_polygon_trace_as_axis(X,j)));
  Theorem vertex=logic_and_left(topology_implication("grid-edge-vertices",term(indexed,X,k),grid,polygon_index_type(&view,k,logic_weaken(h,bound))));
  vertex=fol_eq_rewrite_bounded(vertex,topology_guarded_argument(require_grid_vertex(topology_state),logic_from_truth(h,topology_truth("polygon-edge-first",X,k)),grid,false),NULL);
  Theorem incidence=topology_implication("grid-edge-set-incidence",term(indexed,X,j),term(boolean.Pair,grid,v),bool_implications_conjoin(polygon_index_type(&view,j,jb),vertex));
  hit=fol_eq_rewrite_bounded(hit,incidence,NULL);
  Theorem alternatives=fol_apply_bounded(fol_apply_bounded(fol_all_eliminate(logic_weaken(h,exhaust),j),jb,NULL),hit,NULL);ThmBody alts=topology_application(get_thm(alternatives)->y,boolean.Or);Symbol choices[]={alts.x,alts.y};Theorem branches[2];
  for(unsigned t=0;t<2;++t) {
    Symbol local=term(boolean.And,h,choices[t]);Theorem eq=topology_equal_chain(logic_weaken(local,same),topology_guarded_argument(trace,logic_and_right(logic_assume(local)),X,true));
    branches[t]=fol_rewrite_reverse(logic_or_intro(eq,eq_value(e,t?a:b),t!=0),set_upair_membership(e,a,b));
  }
  Theorem forward=set_subset_intro(star,pair,logic_curry(logic_or_cases(alternatives,branches[0],branches[1])));
  Theorem shape=fol_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(star,pair));
  Theorem result=fol_exists_intro(law.y,i,bool_implications_conjoin(ib,bool_implications_conjoin(distinct,shape)));
  for(int j=4;j>=0;--j)fol_fold_end(folds+j);
  path_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(polygon_support_grid_index,(void),()) {
  const char *deps[]={"polygon-edge-indices","grid-polygon-indexed-edges","grid-edge-set-incidence"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  PathScopes scopes;path_scopes(&scopes);FolFold folds[5];polygon_family_scopes(folds);
  ThmBody law=traversal_law("polygon-support-grid-index");Symbol g=law.x,grid=unary(boolean.P0,Y),v=unary(boolean.P1,Y),apply=require_graph_apply(topology_state),indexed=require_polygon_edge(topology_state);
  Theorem given=logic_assume(g),polygon=logic_and_left(given),rest=logic_and_right(given),vertex=logic_and_left(rest);PolygonFamily view;polygon_family(&view,X,grid,polygon);
  Theorem ex=fol_rewrite(logic_and_right(rest),set_bigunion_membership(v,view.family));Symbol e=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex),member=logic_and_left(parts),hit=logic_and_right(parts);
  Theorem def=topology_opened(require_polygon_edge_set(topology_state),X,X);ThmBody image=topology_application(get_thm(def)->f,sets.Image);
  member=fol_rewrite(member,proof_congruence(sets.In,proof_refl(e),def));ex=fol_rewrite(member,set_image_membership(e,image.x,image.y));Symbol k=fol_witness(get_thm(ex)->y,true);parts=fol_exists_eliminate(ex);Theorem kb=logic_and_left(parts),same=logic_and_right(parts);
  kb=fol_eq_rewrite_bounded(kb,topology_guarded_argument(sets.In,topology_walk_next_as_successor(view.n,view.natural),k,true),NULL);
  hit=fol_eq_rewrite_bounded(hit,topology_guarded_argument(sets.In,same,v,true),NULL);hit=fol_rewrite(hit,proof_congruence(sets.In,proof_refl(v),topology_polygon_trace_as_axis(X,k)));
  Symbol edge=term(indexed,X,k);
  Theorem incidence=topology_implication("grid-edge-set-incidence",edge,term(boolean.Pair,grid,v),bool_implications_conjoin(polygon_index_type(&view,k,kb),vertex));
  hit=fol_eq_rewrite_bounded(hit,incidence,NULL);
  Theorem endpoints=topology_implication("polygon-edge-indices",X,k,bool_implications_conjoin(view.natural,kb));Symbol j=fol_witness(get_thm(endpoints)->y,true);Theorem ed=fol_exists_eliminate(endpoints),jb=logic_and_left(ed),edgeEq=logic_and_right(ed);
  Theorem choices=fol_rewrite(hit,set_upair_membership(v,unary(boolean.P0,edge),unary(boolean.P1,edge)));ThmBody cs=topology_application(get_thm(choices)->y,boolean.Or);Symbol options[]={cs.x,cs.y},ks[]={k,j};Theorem bounds[]={kb,jb},branches[2];
  for(unsigned t=0;t<2;++t) {
    Symbol h=term(boolean.And,g,options[t]);Theorem value=fol_object_congruence(logic_weaken(h,edgeEq),unary(t?boolean.P1:boolean.P0,context.Bvar0));
    Theorem equality=topology_equal_chain(logic_and_right(logic_assume(h)),value);
    equality=fol_align_conclusion_bounded(equality,eq_value(v,term(apply,X,ks[t])),NULL);
    branches[t]=fol_exists_intro(law.y,ks[t],bool_implications_conjoin(logic_weaken(h,bounds[t]),equality));
  }
  Theorem result=logic_or_cases(choices,branches[0],branches[1]);for(int j=4;j>=0;--j)fol_fold_end(folds+j);
  path_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(polygon_edge_degree_two,(void),()) {
  const char *deps[]={"polygon-star-at-index","polygon-support-grid-index","grid-polygon-indexed-edges"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  PathScopes scopes;path_scopes(&scopes);FolFold folds[5];polygon_family_scopes(folds);
  ThmBody law=traversal_law("polygon-edge-degree-two");Symbol g=law.x,family=unary(require_polygon_edge_set(topology_state),X),degree=require_grid_edge_degree_two(topology_state),star=require_edge_star(topology_state),trace=require_polygon_edge_trace(topology_state);
  Theorem def=topology_opened(degree,family,Y);Symbol all=get_thm(def)->f,v=fol_witness(all,false);ThmBody point=topology_application(get_thm(fol_evaluate(v,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,point.x),incident=term(star,family,v),e=set_nonempty_witness(incident);
  Theorem conditions=logic_and_right(logic_assume(h)),vertex=logic_and_left(conditions),member=bool_implication_transitive(fol_align_conclusion_bounded(logic_and_right(conditions),unary(boolean.Not,eq_value(incident,boolean.False)),NULL),set_nonempty_member(incident));
  Theorem facts=fol_rewrite(member,star_member(e,family,v)),unionDef=set_bigunion_membership(v,family);
  Theorem support=fol_rewrite_reverse(fol_exists_intro(get_thm(unionDef)->f,e,facts),unionDef);
  Theorem indices=topology_implication("polygon-support-grid-index",X,term(boolean.Pair,Y,v),bool_implications_conjoin(logic_weaken(h,logic_assume(g)),bool_implications_conjoin(vertex,support)));
  Symbol k=fol_witness(get_thm(indices)->y,true);Theorem index=fol_exists_eliminate(indices),kb=logic_and_left(index),value=logic_and_right(index);
  Theorem stars=topology_implication("polygon-star-at-index",X,term(boolean.Pair,Y,k),bool_implications_conjoin(logic_weaken(h,logic_assume(g)),kb));Symbol i=fol_witness(get_thm(stars)->y,true);Theorem at=logic_and_right(fol_exists_eliminate(stars)),shape=logic_and_right(at);
  Theorem transport=topology_guarded_argument(star,value,family,true);shape=topology_equal_chain(transport,shape);
  Theorem result=fol_exists_intro(point.y,term(boolean.Pair,term(trace,X,i),term(trace,X,k)),bool_implications_conjoin(logic_and_left(at),shape));
  result=fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),def);
  for(int j=4;j>=0;--j)fol_fold_end(folds+j);
  path_end(&scopes);return result;
}
static Theorem star_lift_member(Symbol e,Symbol small,Symbol big,Symbol v,Theorem subset,Theorem member) {
  Theorem parts=fol_rewrite(member,star_member(e,small,v));
  subset=fol_align_conclusion_bounded(subset,set_subset(small,big),NULL);
  Theorem included=topology_subset_member(e,small,big,subset,logic_and_left(parts));
  return fol_rewrite_reverse(bool_implications_conjoin(included,logic_and_right(parts)),star_member(e,big,v));
}
static Theorem grid_edge_degree_two_stars(bool local) {
  (void)set_upair_exhaust(X,Y,X,Y);
  PathScopes scopes;path_scopes(&scopes);
  ThmBody law=traversal_law(local?"grid-edge-degree-two-local":"grid-edge-degree-two-substar");Symbol g=law.x,a=boolean.P0,b=boolean.P1,grid=unary(boolean.P0,Y),v=unary(boolean.P1,Y),star=require_edge_star(topology_state),degree=require_grid_edge_degree_two(topology_state),sa=term(star,a,v),sb=term(star,b,v);
  Theorem given=logic_assume(g),subset=logic_and_left(given),rest=logic_and_right(given),da=logic_and_left(rest);rest=logic_and_right(rest);Theorem db=logic_and_left(rest);rest=logic_and_right(rest);Theorem vertex=logic_and_left(rest),nonempty=logic_and_right(rest);
  if(local)subset=fol_align_conclusion_bounded(subset,set_subset(sa,sb),NULL);
  Theorem all=fol_rewrite(da,topology_opened(degree,a,grid));Theorem ex=fol_apply_bounded(fol_all_eliminate(all,v),bool_implications_conjoin(vertex,nonempty),NULL);
  Symbol p=fol_witness(get_thm(ex)->y,true),x=unary(boolean.P0,p),y=unary(boolean.P1,p);Theorem data=fol_exists_eliminate(ex),different=logic_and_left(data),shape=logic_and_right(data),members[2];Symbol points[]={x,y};
  for(unsigned i=0;i<2;++i) {
    Theorem pair=fol_rewrite_reverse(logic_or_intro(logic_from_truth(g,proof_equation(eq_reflexive(points[i]))),eq_value(points[i],points[1-i]),i!=0),set_upair_membership(points[i],x,y));
    pair=fol_eq_rewrite_bounded(pair,topology_guarded_argument(sets.In,logic_eq_symmetry(shape),points[i],true),NULL);
    members[i]=local?topology_subset_member(points[i],sa,sb,subset,pair):star_lift_member(points[i],a,b,v,subset,pair);
  }
  Theorem biggerNonempty=set_member_nonempty(sb,x,fol_align_conclusion_bounded(members[0],set_in(x,sb),NULL));
  all=fol_rewrite(db,topology_opened(degree,b,grid));ex=fol_apply_bounded(fol_all_eliminate(all,v),bool_implications_conjoin(vertex,biggerNonempty),NULL);
  Symbol q=fol_witness(get_thm(ex)->y,true),c=unary(boolean.P0,q),d=unary(boolean.P1,q);Theorem bigShape=logic_and_right(fol_exists_eliminate(ex));
  for(unsigned i=0;i<2;++i)members[i]=fol_eq_rewrite_bounded(members[i],topology_guarded_argument(sets.In,bigShape,points[i],true),NULL);
  Theorem exhaust=bool_implication_transitive(bool_implications_conjoin(members[0],bool_implications_conjoin(members[1],different)),set_upair_exhaust(c,d,x,y));
  exhaust=fol_eq_rewrite_bounded(exhaust,topology_guarded_argument(sets.Subset,logic_eq_symmetry(bigShape),set_upair(x,y),false),NULL);
  exhaust=fol_eq_rewrite_bounded(exhaust,topology_guarded_argument(sets.Subset,logic_eq_symmetry(shape),sb,true),NULL);
  Symbol e=set_subset_witness(sa,sb),h=term(boolean.And,g,set_in(e,sa));
  Theorem monotone=local?subset:set_subset_intro(sa,sb,logic_curry(star_lift_member(e,a,b,v,logic_weaken(h,subset),logic_and_right(logic_assume(h)))));
  Theorem result=fol_rewrite(bool_implications_conjoin(monotone,exhaust),set_extensionality(sa,sb));
  path_end(&scopes);return result;
}
static Theorem grid_edge_degree_two_substar(void){return grid_edge_degree_two_stars(false);}
static Theorem grid_edge_degree_two_local(void){return grid_edge_degree_two_stars(true);}
PROFILE_STATIC_PROOF(grid_edge_common_vertex,(void),()) {
  const char *deps[]={"grid-edge-intersection","grid-edge-vertices","grid-edge-endpoints"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  PathScopes scopes;path_scopes(&scopes);
  ThmBody law=traversal_law("grid-edge-common-vertex");Symbol g=law.x,a=boolean.P0,b=boolean.P1,as[]={unary(boolean.P0,a),unary(boolean.P1,a)},bs[]={unary(boolean.P0,b),unary(boolean.P1,b)},axis=require_axis_trace(topology_state),ta=term(axis,as[0],as[1]),tb=term(axis,bs[0],bs[1]);
  Theorem given=logic_assume(g),both=logic_and_left(given),notDisjoint=logic_and_right(given);
  Theorem def=set_definition(sets.Disjoint,ta,tb);notDisjoint=fol_rewrite(notDisjoint,proof_diagonal_congruence(boolean.Not,def));
  ThmBody outer=topology_application(get_thm(notDisjoint)->y,boolean.Not),inner=topology_application(outer.x,boolean.Not);
  Theorem ex=fol_rewrite(notDisjoint,proof_equation_symm(proof_instantiate(boolean.involution,inner.x,inner.x)));Symbol z=fol_witness(get_thm(ex)->y,true);Theorem hit=fol_exists_eliminate(ex);
  Theorem cases=topology_implication("grid-edge-intersection",X,term(boolean.Pair,Y,z),bool_implications_conjoin(both,hit));ThmBody cs=topology_application(get_thm(cases)->y,boolean.Or);Theorem branches[2];
  Theorem vertices=topology_implication("grid-edge-vertices",a,Y,logic_and_left(both)),endA=topology_implication("grid-edge-endpoints",a,Y,logic_and_left(both)),endB=topology_implication("grid-edge-endpoints",b,Y,logic_and_right(both));
  for(unsigned kind=0;kind<2;++kind) {
    Symbol h=term(boolean.And,g,kind?cs.y:cs.x);Theorem condition=logic_and_right(logic_assume(h)),split=kind?logic_and_left(condition):condition;ThmBody alt=topology_application(get_thm(split)->y,boolean.Or);Symbol choices[]={alt.x,alt.y};Theorem localResults[2];
    for(unsigned j=0;j<2;++j) {
      Symbol local=term(boolean.And,h,choices[j]);Theorem selected=logic_and_right(logic_assume(local)),type,ma,mb;
      Symbol point=kind?z:as[0];
      if(kind) {
        type=logic_weaken(local,j?logic_and_right(vertices):logic_and_left(vertices));
        type=fol_eq_rewrite_bounded(type,topology_guarded_argument(require_grid_vertex(topology_state),logic_eq_symmetry(selected),Y,false),NULL);
        ma=logic_weaken(local,logic_and_left(hit));mb=logic_weaken(local,logic_and_right(hit));
      } else {
        type=logic_weaken(local,logic_and_left(vertices));ma=logic_weaken(local,logic_and_left(endA));mb=logic_weaken(local,j?logic_and_right(endB):logic_and_left(endB));
        mb=fol_eq_rewrite_bounded(mb,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_left(selected)),tb,false),NULL);
      }
      localResults[j]=fol_exists_intro(law.y,point,bool_implications_conjoin(type,bool_implications_conjoin(ma,mb)));
    }
    branches[kind]=logic_or_cases(split,localResults[0],localResults[1]);
  }
  Theorem result=logic_or_cases(cases,branches[0],branches[1]);
  path_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_edge_cycle_saturated,(void),()) {
  const char *deps[]={"polygon-edge-degree-two","grid-edge-degree-two-substar","grid-edge-common-vertex","grid-edge-endpoints-selected","grid-polygon-indexed-edges"};for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  PathScopes scopes;path_scopes(&scopes);FolFold folds[5];polygon_family_scopes(folds);
  ThmBody law=traversal_law("grid-edge-cycle-saturated");Symbol g=law.x,grid=unary(boolean.P0,Y),w=unary(boolean.P1,Y),connected=require_edge_family_connected(topology_state),star=require_edge_star(topology_state);
  Theorem given=logic_assume(g),cycle=fol_rewrite(logic_and_left(given),topology_opened(require_grid_edge_cycle(topology_state),X,grid)),rest=logic_and_right(given),polygon=logic_and_left(rest),subset=logic_and_right(rest),details=logic_and_right(logic_and_right(cycle)),family=logic_and_left(details),connection=logic_and_left(logic_and_right(details)),degree=logic_and_right(logic_and_right(details));
  PolygonFamily view;polygon_family(&view,w,grid,polygon);Symbol small=view.family;
  Theorem smallDegree=topology_implication("polygon-edge-degree-two",w,grid,polygon);
  Theorem zero=topology_natural_zero_successor(view.n,view.natural),member=polygon_index_member(&view,boolean.False,zero);
  Theorem nonempty=set_member_nonempty(small,term(require_polygon_edge_trace(topology_state),w,boolean.False),member);
  Theorem conn=fol_rewrite(connection,topology_opened(connected,X,X)),rule=fol_all_eliminate(conn,small);ThmBody pre=topology_application(topology_application(get_thm(rule)->y,boolean.Impl).x,boolean.And),preRest=topology_application(pre.y,boolean.And);
  Symbol all=preRest.y,pair=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(pair,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x),p=unary(boolean.P0,pair),e=unary(boolean.P1,pair);
  Theorem premise=logic_and_right(logic_assume(h)),members=logic_and_left(premise),pm=logic_and_left(members),em=logic_and_right(members),meet=logic_and_right(premise);
  Theorem inBig=topology_subset_member(p,small,X,logic_weaken(h,subset),fol_align_conclusion_bounded(pm,set_in(p,small),NULL));
  Theorem selected[2];Symbol values[]={p,e};Theorem inputs[]={inBig,em};
  for(unsigned i=0;i<2;++i)selected[i]=topology_implication("grid-edge-endpoints-selected",X,term(boolean.Pair,grid,values[i]),bool_implications_conjoin(logic_weaken(h,family),inputs[i]));
  Symbol endpoints[]={term(require_grid_edge_endpoints(topology_state),p,grid),term(require_grid_edge_endpoints(topology_state),e,grid)},axis=require_axis_trace(topology_state),firstTrace=term(axis,unary(boolean.P0,endpoints[0]),unary(boolean.P1,endpoints[0]));
  Theorem change=topology_equal_chain(topology_guarded_argument(sets.Disjoint,logic_and_right(selected[0]),e,false),topology_guarded_argument(sets.Disjoint,logic_and_right(selected[1]),firstTrace,true));
  meet=fol_eq_rewrite_bounded(meet,logic_eq_argument(boolean.Not,change,Y,false),NULL);
  Theorem common=topology_implication("grid-edge-common-vertex",term(boolean.Pair,endpoints[0],endpoints[1]),grid,bool_implications_conjoin(bool_implications_conjoin(logic_and_left(selected[0]),logic_and_left(selected[1])),meet));
  Symbol v=fol_witness(get_thm(common)->y,true);Theorem commonParts=fol_exists_eliminate(common),vertex=logic_and_left(commonParts),hits=logic_and_right(commonParts),hit[2];
  for(unsigned i=0;i<2;++i)hit[i]=fol_eq_rewrite_bounded(i?logic_and_right(hits):logic_and_left(hits),topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(selected[i])),v,true),NULL);
  Theorem ps=fol_rewrite_reverse(bool_implications_conjoin(pm,hit[0]),star_member(p,small,v));
  Theorem es=fol_rewrite_reverse(bool_implications_conjoin(em,hit[1]),star_member(e,X,v));
  Theorem nonemptyStar=set_member_nonempty(term(star,small,v),p,fol_align_conclusion_bounded(ps,set_in(p,term(star,small,v)),NULL));
  Theorem sameStar=topology_implication("grid-edge-degree-two-substar",term(boolean.Pair,small,X),term(boolean.Pair,grid,v),bool_implications_conjoin(logic_weaken(h,subset),bool_implications_conjoin(logic_weaken(h,smallDegree),bool_implications_conjoin(logic_weaken(h,degree),bool_implications_conjoin(vertex,nonemptyStar)))));
  es=fol_eq_rewrite_bounded(es,topology_guarded_argument(sets.In,logic_eq_symmetry(sameStar),e,true),NULL);
  Theorem included=logic_and_left(fol_rewrite(es,star_member(e,small,v))),closed=fol_all_intro(all,logic_curry(included));
  Theorem result=fol_apply_bounded(rule,bool_implications_conjoin(subset,bool_implications_conjoin(nonempty,closed)),NULL);
  for(int j=4;j>=0;--j)fol_fold_end(folds+j);
  path_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_edge_cycle_traversal,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("grid-edge-cycle-contained"));
  require_topology_theorem(topology_state,jordan_challenge("grid-edge-cycle-saturated"));
  PathScopes scopes;path_scopes(&scopes);ThmBody law=traversal_law("grid-edge-cycle-traversal");Symbol g=law.x;
  Theorem contained=topology_implication("grid-edge-cycle-contained",X,Y,logic_assume(g));Symbol w=fol_witness(get_thm(contained)->y,true);Theorem parts=fol_exists_eliminate(contained);
  Theorem equal=topology_implication("grid-edge-cycle-saturated",X,term(boolean.Pair,Y,w),bool_implications_conjoin(logic_assume(g),parts));
  Theorem result=fol_exists_intro(law.y,w,bool_implications_conjoin(logic_and_left(parts),logic_eq_symmetry(equal)));
  path_end(&scopes);return result;
}
static Theorem polygon_adjacent_meet(PolygonFamily *v,Symbol k,Theorem bound) {
  Symbol g=get_thm(bound)->x,next=unary(require_natural_successor(topology_state),k),trace=require_polygon_edge_trace(topology_state),a=term(trace,v->w,k),b=term(trace,v->w,next),apply=require_graph_apply(topology_state),z=term(apply,v->w,next);
  Theorem natural=logic_weaken(g,v->natural),kb=fol_rewrite_reverse(logic_or_intro(bound,eq_value(k,v->n),false),topology_exact_truth(topology_walk_set_truth("successor-membership",v->n,k)));
  Theorem nb=topology_walk_next_member(v->n,k,natural,bound);nb=fol_eq_rewrite_bounded(nb,topology_guarded_argument(sets.In,topology_walk_next_as_successor(v->n,natural),next,true),NULL);
  Theorem first=logic_and_right(polygon_index_endpoints(v,k,kb)),second=logic_and_left(polygon_index_endpoints(v,next,nb));
  Theorem normalized=fol_eq_rewrite_bounded(bound,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_fixed_natural(v->n,natural)),k,true),NULL);
  Theorem edge=topology_implication("polygon-edge-step",v->w,k,normalized),end=fol_object_congruence(edge,unary(boolean.P1,context.Bvar0));
  first=fol_eq_rewrite_bounded(first,topology_guarded_argument(sets.In,end,a,false),NULL);
  second=fol_eq_rewrite_bounded(second,topology_guarded_argument(sets.In,logic_from_truth(g,topology_truth("polygon-edge-first",v->w,next)),b,false),NULL);
  first=fol_align_conclusion_bounded(first,set_in(z,a),NULL);second=fol_align_conclusion_bounded(second,set_in(z,b),NULL);
  Symbol local=term(boolean.And,g,set_disjoint(a,b));Theorem absent=set_disjoint_member(a,b,z,logic_and_right(logic_assume(local)),logic_weaken(local,first));
  return topology_negate_after_contradiction(logic_contradiction(logic_weaken(local,second),absent,boolean.False));
}
static Theorem polygon_image_origin(PolygonFamily *v,Symbol e,Theorem member,Symbol *index,Theorem *bound) {
  Theorem def=topology_opened(require_polygon_edge_set(topology_state),v->w,v->w);ThmBody image=topology_application(get_thm(def)->f,sets.Image);
  member=fol_rewrite(member,proof_congruence(sets.In,proof_refl(e),def));Theorem ex=fol_rewrite(member,set_image_membership(e,image.x,image.y));*index=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);
  *bound=fol_eq_rewrite_bounded(logic_and_left(parts),topology_guarded_argument(sets.In,topology_walk_next_as_successor(v->n,logic_weaken(get_thm(member)->x,v->natural)),*index,true),NULL);
  return logic_and_right(parts);
}
PROFILE_STATIC_PROOF(polygon_edge_connected,(void),()) {
  const char *deps[]={"finite-sequence-constant-at","polygon-edge-step","polygon-edge-first","grid-polygon-indexed-edges","grid-edge-endpoints"};for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  PathScopes scopes;path_scopes(&scopes);FolFold folds[5];polygon_family_scopes(folds);
  ThmBody law=traversal_law("polygon-edge-connected");Symbol g=law.x,connected=require_edge_family_connected(topology_state),trace=require_polygon_edge_trace(topology_state),apply=require_graph_apply(topology_state),edgeSet=unary(require_polygon_edge_set(topology_state),X);
  Theorem def=topology_opened(connected,edgeSet,edgeSet);Symbol all=get_thm(def)->f,s=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(s,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x);Theorem assumed=logic_and_right(logic_assume(h)),subset=logic_and_left(assumed),rest=logic_and_right(assumed),nonempty=logic_and_left(rest),closed=logic_and_right(rest);
  PolygonFamily view;polygon_family(&view,X,Y,logic_weaken(h,logic_assume(g)));
  Symbol body=set_in(term(trace,ctx_lift(X),context.Bvar0),ctx_lift(s)),labels=fun_graph(topology_state,view.domain,body),walk=term(boolean.Pair,view.n,labels),next=require_natural_successor(topology_state);
  Symbol steps=quant_all_implies(set_in(context.Bvar0,ctx_lift(view.n)),eq_value(term(apply,ctx_lift(labels),context.Bvar0),term(apply,ctx_lift(labels),unary(next,context.Bvar0))));
  Symbol k=fol_witness(steps,false);ThmBody step=topology_application(get_thm(fol_evaluate(k,fol_body(steps,false)))->f,boolean.Impl);Symbol local=term(boolean.And,h,step.x),nk=unary(next,k),a=term(trace,X,k),b=term(trace,X,nk);
  Theorem bound=fol_align_conclusion_bounded(logic_and_right(logic_assume(local)),set_in(k,view.n),NULL),natural=logic_weaken(local,view.natural),kb=fol_rewrite_reverse(logic_or_intro(bound,eq_value(k,view.n),false),topology_exact_truth(topology_walk_set_truth("successor-membership",view.n,k)));
  Theorem nb=topology_walk_next_member(view.n,k,natural,bound);nb=fol_eq_rewrite_bounded(nb,topology_guarded_argument(sets.In,topology_walk_next_as_successor(view.n,natural),nk,true),NULL);
  Theorem meet=polygon_adjacent_meet(&view,k,bound),members[]={polygon_index_member(&view,k,kb),polygon_index_member(&view,nk,nb)},directions[2];Symbol es[]={a,b};
  for(unsigned i=0;i<2;++i) {
    Symbol branch=term(boolean.And,local,set_in(es[i],s));Theorem intersects=logic_weaken(branch,meet);
    if(i)intersects=fol_rewrite(intersects,proof_diagonal_congruence(boolean.Not,set_disjoint_symmetric(a,b)));
    Theorem rule=fol_all_eliminate(logic_weaken(branch,closed),term(boolean.Pair,es[i],es[1-i]));
    Theorem known=bool_implications_conjoin(bool_implications_conjoin(logic_and_right(logic_assume(branch)),logic_weaken(branch,members[1-i])),intersects);
    directions[i]=logic_curry(fol_align_conclusion_bounded(fol_apply_bounded(rule,known,NULL),set_in(es[1-i],s),NULL));
  }
  Theorem same=logic_equivalence(directions[0],directions[1]),first=topology_finite_label_value(view.domain,body,k,kb),second=topology_finite_label_value(view.domain,body,nk,nb);
  same=topology_equal_chain(topology_equal_chain(first,same),logic_eq_symmetry(second));
  Theorem every=fol_all_intro(steps,logic_curry(same));
  Symbol e=set_nonempty_witness(s),j;Theorem sm=bool_implication_transitive(fol_align_conclusion_bounded(nonempty,unary(boolean.Not,eq_value(s,boolean.False)),NULL),set_nonempty_member(s));
  Theorem inFamily=topology_subset_member(e,s,edgeSet,fol_align_conclusion_bounded(subset,set_subset(s,edgeSet),NULL),sm),jb;
  Theorem eIs=polygon_image_origin(&view,e,inFamily,&j,&jb);
  Theorem present=fol_eq_rewrite_bounded(sm,topology_guarded_argument(sets.In,eIs,s,false),NULL);
  Theorem value=topology_finite_label_value(view.domain,body,j,jb);present=fol_eq_rewrite_bounded(present,logic_eq_symmetry(value),NULL);
  Theorem constant=topology_implication("finite-sequence-constant-at",walk,j,bool_implications_conjoin(bool_implications_conjoin(view.natural,every),jb));
  Theorem initial=fol_eq_rewrite_bounded(present,logic_eq_symmetry(constant),NULL);
  e=set_subset_witness(edgeSet,s);Symbol inner=term(boolean.And,h,set_in(e,edgeSet));Theorem eb=logic_and_right(logic_assume(inner)),ib;Symbol i;
  eIs=polygon_image_origin(&view,e,eb,&i,&ib);
  constant=topology_implication("finite-sequence-constant-at",walk,i,bool_implications_conjoin(bool_implications_conjoin(logic_weaken(inner,view.natural),logic_weaken(inner,every)),ib));
  Theorem included=fol_eq_rewrite_bounded(logic_weaken(inner,initial),constant,NULL);included=fol_eq_rewrite_bounded(included,topology_finite_label_value(view.domain,body,i,ib),NULL);
  included=fol_eq_rewrite_bounded(included,topology_guarded_argument(sets.In,logic_eq_symmetry(eIs),s,false),NULL);
  Theorem reverse=set_subset_intro(edgeSet,s,logic_curry(included));
  Theorem result=fol_rewrite(bool_implications_conjoin(subset,reverse),set_extensionality(s,edgeSet));result=fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),def);
  for(int i=4;i>=0;--i)fol_fold_end(folds+i);
  path_end(&scopes);return result;
}
static Theorem polygon_edge_cycle(void) {
  const char *deps[]={"polygon-edge-set-finite","polygon-edge-family","polygon-edge-connected","polygon-edge-degree-two","grid-polygon-indexed-edges"};for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  PathScopes scopes;path_scopes(&scopes);FolFold folds[5];polygon_family_scopes(folds);
  Symbol g=term(require_grid_polygon(topology_state),X,Y);Theorem polygon=logic_assume(g);PolygonFamily view;polygon_family(&view,X,Y,polygon);
  Theorem finite=logic_from_truth(g,topology_truth("polygon-edge-set-finite",X,X));
  Theorem member=polygon_index_member(&view,boolean.False,topology_natural_zero_successor(view.n,view.natural));
  Theorem nonempty=set_member_nonempty(view.family,term(require_polygon_edge_trace(topology_state),X,boolean.False),member);
  Theorem family=topology_implication("polygon-edge-family",X,Y,polygon),connected=topology_implication("polygon-edge-connected",X,Y,polygon),degree=topology_implication("polygon-edge-degree-two",X,Y,polygon);
  Theorem def=topology_opened(require_grid_edge_cycle(topology_state),view.family,Y),result=fol_rewrite_reverse(fol_align_conclusion_bounded(bool_implications_conjoin(finite,bool_implications_conjoin(nonempty,bool_implications_conjoin(family,bool_implications_conjoin(connected,degree)))),get_thm(def)->f,NULL),def);
  for(int i=4;i>=0;--i)fol_fold_end(folds+i);
  path_end(&scopes);return result;
}
/* Apply grid Jordan after reconstructing a traversal from structural data. */
static Theorem structural_edge_set_jordan(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-edge-cycle-traversal"));
  require_topology_theorem(topology_state,jordan_challenge("edge-set-polygon-jordan"));
  TraversalScopes scopes;traversal_scopes(&scopes);
  Symbol g=term(require_grid_edge_cycle(topology_state),X,Y);
  Theorem traversal=topology_implication("grid-edge-cycle-traversal",X,Y,logic_assume(g));
  Theorem result=topology_implication("edge-set-polygon-jordan",X,Y,traversal);
  traversal_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_edge_degree_two_away,(void),()) {
  const char *deps[]={"edge-star-monotone","edge-star-union","edge-star-empty","grid-edge-degree-two-local"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  PathScopes scopes;path_scopes(&scopes);
  ThmBody law=traversal_law("grid-edge-degree-two-away");Symbol g=law.x,a=boolean.P0,b=unary(boolean.P0,boolean.P1),d=unary(boolean.P1,boolean.P1),v=unary(boolean.P1,Y),star=require_edge_star(topology_state),sb=term(star,b,v),sa=term(star,a,v),united=set_union2(b,d);
  Theorem given=logic_assume(g),subset=logic_and_left(given),rest=logic_and_right(given),da=logic_and_left(rest);rest=logic_and_right(rest);Theorem db=logic_and_left(rest);rest=logic_and_right(rest);Theorem vertex=logic_and_left(rest);rest=logic_and_right(rest);Theorem nonempty=logic_and_left(rest),absent=logic_and_right(rest);
  Theorem local=topology_implication("edge-star-monotone",term(boolean.Pair,a,united),v,subset);
  Theorem same=logic_from_truth(g,topology_truth("edge-star-union",term(boolean.Pair,b,d),v));
  Theorem empty=topology_implication("edge-star-empty",d,v,absent);
  same=topology_equal_chain(same,fol_object_congruence(empty,set_union2(ctx_lift(sb),context.Bvar0)));
  same=topology_equal_chain(same,topology_exact_under(g,set_union_empty_right(sb)));
  local=fol_eq_rewrite_bounded(local,fol_object_congruence(same,set_subset(ctx_lift(sa),context.Bvar0)),NULL);
  Theorem result=topology_implication("grid-edge-degree-two-local",term(boolean.Pair,a,b),Y,bool_implications_conjoin(local,bool_implications_conjoin(da,bool_implications_conjoin(db,bool_implications_conjoin(vertex,nonempty)))));
  path_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_edge_interior_nonempty,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("grid-edge-arc"));
  require_topology_theorem(topology_state,jordan_challenge("arc-interior-nonempty"));
  Symbol arc=require_plane_arc(topology_state),curve=require_axis_curve(topology_state),image=require_curve_image(topology_state),apply=require_graph_apply(topology_state),interior=require_grid_edge_interior(topology_state);
  FolOperator ops[]={{arc,0,1},{curve,0,-1},{image,0,1},{apply,0,-1},{interior,0,1}};
  FolFold folds[5];fol_operators_begin(folds,5,ops);
  TraversalScopes scopes;traversal_scopes(&scopes);
  Symbol g=term(require_grid_edge(topology_state),X,Y),f=term(curve,boolean.P0,boolean.P1),im=unary(image,f),last=term(apply,f,boolean.True);
  Theorem data=topology_implication("grid-edge-arc",X,Y,logic_assume(g));
  Theorem rest=logic_and_right(data),ends=logic_and_left(rest),shape=logic_and_right(rest);
  Theorem ne=topology_implication("arc-interior-nonempty",f,f,logic_and_left(data));
  Theorem first=fol_object_congruence(logic_and_left(ends),set_difference(ctx_lift(im),set_upair(context.Bvar0,ctx_lift(last))));
  Theorem second=fol_object_congruence(logic_and_right(ends),set_difference(ctx_lift(im),set_upair(ctx_lift(boolean.P0),context.Bvar0)));
  Theorem third=fol_object_congruence(shape,set_difference(context.Bvar0,ctx_lift(set_upair(boolean.P0,boolean.P1))));
  proof_profile_enter("edge interior: transport endpoint-deleted image");
  Theorem same=topology_equal_chain(first,topology_equal_chain(second,third));
  FolFold representation;fol_unfold_begin(&representation,interior);
  same=topology_equal_chain(same,topology_exact_under(g,proof_symm(topology_opened(interior,X,X))));
  fol_fold_end(&representation);
  proof_profile_leave();proof_profile_enter("edge interior: transport nonemptiness");
  Theorem result=fol_eq_rewrite_bounded(ne,fol_predicate_congruence(same,unary(boolean.Not,eq_value(context.Bvar0,boolean.False))),NULL);
  proof_profile_leave();
  traversal_end(&scopes);fol_operators_end(folds,5);return result;
}
PROFILE_STATIC_PROOF(same_edge_trace,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("grid-edge-aligned"));
  require_topology_theorem(topology_state,jordan_challenge("axis-trace-symmetric"));
  TraversalScopes scopes;traversal_scopes(&scopes);
  Symbol a=boolean.P0,b=boolean.P1,axis=require_axis_trace(topology_state),same=require_same_grid_edge(topology_state);
  ThmBody law=traversal_law("same-edge-trace");Symbol g=law.x;
  Theorem given=logic_assume(g),edge=logic_and_left(given),cases=fol_rewrite(logic_and_right(given),topology_opened(same,a,b));
  Theorem aligned=topology_implication("grid-edge-aligned",a,Y,edge);
  Symbol p=unary(boolean.P0,a),q=unary(boolean.P1,a);
  Theorem reverse=topology_implication("axis-trace-symmetric",p,q,aligned),branches[2];
  ThmBody split=topology_application(get_thm(cases)->y,boolean.Or);Symbol condition[]={split.x,split.y};
  for(unsigned i=0;i<2;++i) {
    Symbol h=term(boolean.And,g,condition[i]);Theorem equal=logic_and_right(logic_assume(h));
    Theorem left=i?logic_and_right(equal):logic_and_left(equal),right=i?logic_and_left(equal):logic_and_right(equal);
    ThmBody l=topology_application(get_thm(left)->y,equality_axioms.Eq),r=topology_application(get_thm(right)->y,equality_axioms.Eq);
    Theorem changed=topology_equal_chain(topology_guarded_argument(axis,left,r.x,false),topology_guarded_argument(axis,right,l.y,true));
    branches[i]=i?topology_equal_chain(logic_weaken(h,reverse),changed):changed;
  }
  Theorem result=logic_or_cases(cases,branches[0],branches[1]);
  traversal_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_edge_support_reflection,(void),()) {
  const char *deps[]={"grid-edge-endpoints-selected","grid-edge-interior-nonempty","edge-interior-membership","grid-edge-interior-disjoint","same-edge-trace"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  Symbol inside=require_grid_edge_interior(topology_state),same=require_same_grid_edge(topology_state);
  FolOperator ops[]={{inside,0,1},{same,0,-1}};FolFold folds[2];fol_operators_begin(folds,2,ops);
  TraversalScopes scopes;traversal_scopes(&scopes);
  ThmBody law=traversal_law("grid-edge-support-reflection");Symbol g=law.x,a=boolean.P0,b=boolean.P1;
  Theorem given=logic_assume(g),families=logic_and_left(given),included=logic_and_right(given);
  included=fol_align_conclusion_bounded(included,set_subset(set_bigunion(a),set_bigunion(b)),NULL);
  Symbol e=set_subset_witness(a,b),h=term(boolean.And,g,set_in(e,a));Theorem member=logic_and_right(logic_assume(h));
  Theorem chosen=topology_implication("grid-edge-endpoints-selected",a,term(boolean.Pair,Y,e),bool_implications_conjoin(logic_weaken(h,logic_and_left(families)),member));
  Symbol p=term(require_grid_edge_endpoints(topology_state),e,Y),interior=unary(inside,p),z=set_nonempty_witness(interior);
  Theorem edge=logic_and_left(chosen),nonempty=topology_implication("grid-edge-interior-nonempty",p,Y,edge);
  Theorem point=bool_implication_transitive(nonempty,set_nonempty_member(interior));
  Theorem inTrace=fol_eq_rewrite_bounded(point,logic_from_truth(h,topology_truth("edge-interior-membership",p,z)),NULL);
  inTrace=fol_eq_rewrite_bounded(logic_and_left(inTrace),topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(chosen)),z,true),NULL);
  Theorem big=set_bigunion_membership(z,a);
  Theorem inSupport=fol_rewrite_reverse(fol_exists_intro(get_thm(big)->f,e,bool_implications_conjoin(member,inTrace)),big);
  inSupport=topology_subset_member(z,set_bigunion(a),set_bigunion(b),logic_weaken(h,included),inSupport);
  Theorem ex=fol_rewrite(inSupport,set_bigunion_membership(z,b));Symbol other=fol_witness(get_thm(ex)->y,true);
  Theorem parts=fol_exists_eliminate(ex),otherMember=logic_and_left(parts),hit=logic_and_right(parts);
  Theorem selected=topology_implication("grid-edge-endpoints-selected",b,term(boolean.Pair,Y,other),bool_implications_conjoin(logic_weaken(h,logic_and_right(families)),otherMember));
  Symbol q=term(require_grid_edge_endpoints(topology_state),other,Y),equal=term(same,q,p),k=term(boolean.And,h,unary(boolean.Not,equal));
  hit=fol_eq_rewrite_bounded(hit,topology_guarded_argument(sets.In,logic_and_right(selected),z,true),NULL);
  Theorem disjoint=topology_implication("grid-edge-interior-disjoint",term(boolean.Pair,q,p),Y,bool_implications_conjoin(bool_implications_conjoin(logic_weaken(k,logic_and_left(selected)),logic_weaken(k,edge)),logic_and_right(logic_assume(k))));
  Symbol qtrace=term(require_axis_trace(topology_state),unary(boolean.P0,q),unary(boolean.P1,q));
  Theorem absent=set_disjoint_member(qtrace,interior,z,disjoint,logic_weaken(k,hit));
  Theorem matching=topology_negate_after_contradiction(logic_contradiction(logic_weaken(k,point),absent,boolean.False));
  matching=fol_rewrite(matching,proof_equation_symm(proof_instantiate(boolean.involution,equal,Y)));
  Theorem equalTraces=topology_implication("same-edge-trace",term(boolean.Pair,q,p),Y,bool_implications_conjoin(logic_and_left(selected),matching));
  Theorem equalEdges=topology_equal_chain(logic_and_right(selected),topology_equal_chain(equalTraces,logic_eq_symmetry(logic_and_right(chosen))));
  Theorem result=fol_eq_rewrite_bounded(otherMember,topology_guarded_argument(sets.In,equalEdges,b,false),NULL);
  result=set_subset_intro(a,b,logic_curry(result));
  traversal_end(&scopes);fol_operators_end(folds,2);return result;
}
PROFILE_STATIC_PROOF(grid_edge_support_equality,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("grid-edge-support-reflection"));
  TraversalScopes scopes;traversal_scopes(&scopes);
  ThmBody law=traversal_law("grid-edge-support-equality");Symbol g=law.x,a=boolean.P0,b=boolean.P1;
  Theorem given=logic_assume(g),families=logic_and_left(given),equal=logic_and_right(given),dirs[2];
  Symbol from[]={a,b},to[]={b,a};
  for(unsigned i=0;i<2;++i) {
    Theorem subset=logic_from_truth(g,set_subset_reflexive(set_bigunion(from[i])));
    subset=fol_eq_rewrite_bounded(subset,topology_guarded_argument(sets.Subset,i?logic_eq_symmetry(equal):equal,set_bigunion(from[i]),true),NULL);
    Theorem fs=i?bool_implications_conjoin(logic_and_right(families),logic_and_left(families)):families;
    dirs[i]=topology_implication("grid-edge-support-reflection",term(boolean.Pair,from[i],to[i]),Y,bool_implications_conjoin(fs,subset));
  }
  Theorem result=fol_rewrite(bool_implications_conjoin(dirs[0],dirs[1]),set_extensionality(a,b));
  traversal_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_edge_families_apart,(void),()) {
  const char *deps[]={"grid-edge-endpoints-selected","grid-edge-interior-nonempty","edge-interior-membership","grid-edge-set-incidence"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  TraversalScopes scopes;traversal_scopes(&scopes);FolFold fold;Symbol interior=require_grid_edge_interior(topology_state);proof_recipes_add_constructor(interior);(void)fol_prove_unary(interior);fol_fold_begin(&fold,interior);
  ThmBody law=traversal_law("grid-edge-families-apart");Symbol g=law.x,a=boolean.P0,b=boolean.P1,grid=unary(boolean.P0,Y),ends=unary(boolean.P1,Y),u=unary(boolean.P0,ends),v=unary(boolean.P1,ends);
  Theorem given=logic_assume(g),families=logic_and_left(given),tail=logic_and_right(given),vertices=logic_and_left(tail),subset=logic_and_right(tail);
  Theorem def=set_disjoint_definition(a,b);Symbol all=get_thm(def)->f,e=fol_witness(all,false),h=term(boolean.And,g,set_in(e,a)),k=term(boolean.And,h,set_in(e,b));
  Theorem emA=logic_and_right(logic_and_left(logic_assume(k))),emB=logic_and_right(logic_assume(k));
  Theorem chosen=topology_implication("grid-edge-endpoints-selected",a,term(boolean.Pair,grid,e),bool_implications_conjoin(logic_weaken(k,logic_and_left(families)),emA));
  Theorem edge=logic_and_left(chosen),shape=logic_and_right(chosen);Symbol p=term(require_grid_edge_endpoints(topology_state),e,grid),inside=unary(interior,p),z=set_nonempty_witness(inside);
  Theorem nonempty=topology_implication("grid-edge-interior-nonempty",p,grid,edge),zm=bool_implication_transitive(nonempty,set_nonempty_member(inside));
  Theorem detail=fol_eq_rewrite_bounded(zm,logic_from_truth(k,topology_truth("edge-interior-membership",p,z)),NULL),onTrace=logic_and_left(detail),notEnd=logic_and_right(detail);
  Theorem onEdge=fol_eq_rewrite_bounded(onTrace,topology_guarded_argument(sets.In,logic_eq_symmetry(shape),z,true),NULL),support[2];Symbol familiesAt[]={a,b};Theorem members[]={emA,emB};
  for(unsigned i=0;i<2;++i) {
    Theorem membership=set_bigunion_membership(z,familiesAt[i]);
    support[i]=fol_rewrite_reverse(fol_exists_intro(get_thm(membership)->f,e,bool_implications_conjoin(members[i],onEdge)),membership);
  }
  Theorem intersection=fol_rewrite_reverse(bool_implications_conjoin(support[0],support[1]),set_intersection_membership(z,set_bigunion(a),set_bigunion(b)));
  Theorem endpoint=topology_subset_member(z,set_intersect2(set_bigunion(a),set_bigunion(b)),set_upair(u,v),fol_align_conclusion_bounded(logic_weaken(k,subset),set_subset(set_intersect2(set_bigunion(a),set_bigunion(b)),set_upair(u,v)),NULL),intersection);
  Theorem cases=fol_rewrite(endpoint,set_upair_membership(z,u,v)),branches[2];Symbol points[]={u,v},vertex=require_grid_vertex(topology_state);
  for(unsigned i=0;i<2;++i) {
    Symbol branch=term(boolean.And,k,eq_value(z,points[i]));
    Theorem typed=logic_weaken(branch,i?logic_and_right(vertices):logic_and_left(vertices));
    typed=fol_eq_rewrite_bounded(typed,topology_guarded_argument(vertex,logic_eq_symmetry(logic_and_right(logic_assume(branch))),grid,false),NULL);
    Theorem incidence=topology_implication("grid-edge-set-incidence",p,term(boolean.Pair,grid,z),bool_implications_conjoin(logic_weaken(branch,edge),typed));
    Theorem inEnds=fol_eq_rewrite_bounded(logic_weaken(branch,onTrace),incidence,NULL);
    branches[i]=logic_contradiction(inEnds,logic_weaken(branch,notEnd),boolean.False);
  }
  Theorem absent=topology_negate_after_contradiction(logic_or_cases(cases,branches[0],branches[1]));
  Theorem result=fol_rewrite_reverse(fol_all_intro(all,logic_curry(absent)),def);
  fol_fold_end(&fold);traversal_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_edge_family_union,(void),()) {
  TraversalScopes scopes;traversal_scopes(&scopes);
  ThmBody law=traversal_law("grid-edge-family-union");Symbol g=law.x,a=boolean.P0,b=boolean.P1,u=set_union2(a,b),family=require_grid_edge_family(topology_state);
  Theorem given=logic_assume(g),facts[]={logic_and_left(given),logic_and_right(given)};
  Theorem def=topology_opened(family,u,Y);Symbol all=get_thm(def)->f,e=fol_witness(all,false),h=term(boolean.And,g,set_in(e,u));
  Theorem cases=fol_rewrite(logic_and_right(logic_assume(h)),set_union2_membership(e,a,b)),branches[2];Symbol sides[]={a,b};
  for(unsigned i=0;i<2;++i) {
    Symbol k=term(boolean.And,h,set_in(e,sides[i]));
    Theorem quantified=fol_rewrite(logic_weaken(k,facts[i]),topology_opened(family,sides[i],Y));
    branches[i]=fol_apply_bounded(fol_all_eliminate(quantified,e),logic_and_right(logic_assume(k)),NULL);
  }
  Theorem result=fol_rewrite_reverse(fol_all_intro(all,logic_curry(logic_or_cases(cases,branches[0],branches[1]))),def);
  traversal_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(walk_edge_family,(void),()) {
  TraversalScopes scopes;traversal_scopes(&scopes);
  Symbol edges=require_walk_edges(topology_state),es=require_walk_edge_set(topology_state),family=require_grid_edge_family(topology_state),apply=require_graph_apply(topology_state),axis=require_axis_trace(topology_state),next=require_natural_successor(topology_state);
  FolOperator ops[]={{edges,2,-1},{es,0,1},{apply,0,-1},{next,0,1}};FolFold folds[4];fol_operators_begin(folds,4,ops);
  ThmBody law=traversal_law("walk-edge-family");Symbol g=law.x,body=term(require_grid_edge(topology_state),context.Bvar0,ctx_lift(Y)),eSet=unary(es,X);
  Theorem given=logic_assume(g),natural=fol_align_conclusion_bounded(logic_and_left(given),unary(require_natural(topology_state),topology_walk_count(X)),NULL),every=fol_rewrite(logic_and_right(given),topology_opened(edges,X,body)),fixed=topology_walk_fixed_natural(topology_walk_count(X),natural);
  Theorem def=topology_opened(family,eSet,Y);Symbol all=get_thm(def)->f,e=fol_witness(all,false),h=term(boolean.And,g,set_in(e,eSet));
  Theorem imageDef=topology_opened(es,X,X);ThmBody image=topology_application(get_thm(imageDef)->f,sets.Image);
  Theorem memberEq=topology_chain(proof_congruence(sets.In,proof_refl(e),imageDef),set_image_membership(e,image.x,image.y));
  Theorem ex=fol_rewrite(logic_and_right(logic_assume(h)),memberEq);Symbol i=fol_witness(get_thm(ex)->y,true);
  Theorem parts=fol_exists_eliminate(ex),member=logic_and_left(parts),equal=logic_and_right(parts);
  member=fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,logic_weaken(h,fixed),i,true),NULL);
  Theorem edge=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,every),i),member,NULL);
  Symbol p=term(apply,X,i),q=term(apply,X,unary(next,i));
  equal=fol_align_conclusion_bounded(equal,eq_value(e,term(axis,p,q)),NULL);
  ThmBody at=topology_application(get_thm(fol_evaluate(e,fol_body(all,false)))->f,boolean.Impl);
  Theorem result=fol_exists_intro(at.y,term(boolean.Pair,p,q),bool_implications_conjoin(edge,equal));
  result=fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),def);
  fol_operators_end(folds,4);traversal_end(&scopes);return result;
}

static Theorem grid_edge_no_leaves_star_other(void) {
  PathScopes scopes;path_scopes(&scopes);Symbol op=require_grid_edge_no_leaves(topology_state);
  ThmBody law=traversal_law("grid-edge-no-leaves-star-other");Symbol g=law.x,es=boolean.P0,v=boolean.P1,grid=unary(boolean.P0,Y),e=unary(boolean.P1,Y);
  Theorem given=logic_assume(g),all=fol_rewrite(logic_and_left(given),topology_opened(op,es,grid));
  Theorem result=fol_apply_bounded(fol_all_eliminate(all,term(boolean.Pair,v,e)),logic_and_right(given),NULL);
  result=fol_align_conclusion_bounded(result,law.y,NULL);path_end(&scopes);return result;
}
static Theorem grid_edge_degree_two_no_leaves(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-edge-star-other"));
  PathScopes scopes;path_scopes(&scopes);Symbol op=require_grid_edge_no_leaves(topology_state);
  ThmBody law=traversal_law("grid-edge-degree-two-no-leaves");Symbol g=law.x;
  Theorem def=topology_opened(op,X,Y);Symbol all=get_thm(def)->f,p=fol_witness(all,false),v=unary(boolean.P0,p),e=unary(boolean.P1,p);
  ThmBody at=topology_application(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem result=topology_implication("grid-edge-star-other",term(boolean.Pair,X,v),term(boolean.Pair,Y,e),bool_implications_conjoin(logic_weaken(h,logic_assume(g)),logic_and_right(logic_assume(h))));
  result=fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion_bounded(result,at.y,NULL))),def);path_end(&scopes);return result;
}
static Theorem grid_family_support_complex(void) {
  require_topology_theorem(topology_state,jordan_challenge("axis-trace-complex"));TraversalScopes scopes;traversal_scopes(&scopes);Symbol g=term(require_grid_edge_family(topology_state),X,Y),support=set_bigunion(X),complexes=require_complex_set(topology_state),z=set_subset_witness(support,complexes),h=term(boolean.And,g,set_in(z,support));
  Theorem ex=fol_rewrite(logic_and_right(logic_assume(h)),set_bigunion_membership(z,X));Symbol edge=fol_witness(get_thm(ex)->y,true);Theorem on=fol_exists_eliminate(ex),all=fol_rewrite(logic_weaken(h,logic_assume(g)),topology_opened(require_grid_edge_family(topology_state),X,Y));ex=fol_apply_bounded(fol_all_eliminate(all,edge),logic_and_left(on),NULL);Symbol ends=fol_witness(get_thm(ex)->y,true);Theorem geometry=fol_exists_eliminate(ex),same=logic_and_right(geometry);Symbol a=unary(boolean.P0,ends),b=unary(boolean.P1,ends),trace=term(require_axis_trace(topology_state),a,b);
  Theorem member=fol_eq_rewrite_bounded(logic_and_right(on),topology_guarded_argument(sets.In,same,z,true),NULL),typed=topology_subset_member(z,trace,complexes,logic_from_truth(h,topology_truth("axis-trace-complex",a,b)),member),result=set_subset_intro(support,complexes,logic_curry(typed));traversal_end(&scopes);return result;
}
static Theorem grid_family_support_compact(void) {
  const char *deps[]={"compact-finite-union","axis-trace-compact"};
  for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  TraversalScopes scopes;traversal_scopes(&scopes);FolFold fold;Symbol compact=require_plane_compact(topology_state);fol_fold_begin(&fold,compact);
  Symbol g=term(boolean.And,unary(require_finite(topology_state),X),term(require_grid_edge_family(topology_state),X,Y));
  Symbol every=quant_all_implies(set_in(context.Bvar0,ctx_lift(X)),unary(compact,context.Bvar0)),e=fol_witness(every,false),h=term(boolean.And,g,set_in(e,X));
  Theorem all=fol_rewrite(logic_weaken(h,logic_and_right(logic_assume(g))),topology_opened(require_grid_edge_family(topology_state),X,Y));
  Theorem ex=fol_apply_bounded(fol_all_eliminate(all,e),logic_and_right(logic_assume(h)),NULL);Symbol ends=fol_witness(get_thm(ex)->y,true);Theorem geometry=fol_exists_eliminate(ex);
  Theorem cmp=logic_from_truth(h,topology_truth("axis-trace-compact",unary(boolean.P0,ends),unary(boolean.P1,ends)));
  cmp=fol_eq_rewrite_bounded(cmp,fol_predicate_congruence(logic_eq_symmetry(logic_and_right(geometry)),unary(compact,context.Bvar0)),NULL);
  Theorem result=topology_implication("compact-finite-union",X,Y,bool_implications_conjoin(logic_and_left(logic_assume(g)),fol_all_intro(every,logic_curry(cmp))));
  fol_fold_end(&fold);traversal_end(&scopes);return result;
}
TopologyDerivation topology_edge_traversal_derivation(const char *name) {
  if(!strcmp(name,"grid-family-support-compact"))return grid_family_support_compact;
  if(!strcmp(name,"grid-edge-no-leaves-star-other"))return grid_edge_no_leaves_star_other;
  if(!strcmp(name,"grid-edge-degree-two-no-leaves"))return grid_edge_degree_two_no_leaves;
  if(!strcmp(name,"grid-edge-no-leaves-other-end"))return grid_edge_no_leaves_other_end;
  if(!strcmp(name,"grid-edge-no-leaves-cycle"))return grid_edge_no_leaves_cycle;
  if(!strcmp(name,"grid-edge-support-equality"))return grid_edge_support_equality;
  if(!strcmp(name,"grid-edge-families-apart"))return grid_edge_families_apart;
  if(!strcmp(name,"grid-edge-family-union"))return grid_edge_family_union;
  if(!strcmp(name,"walk-edge-family"))return walk_edge_family;
  if(!strcmp(name,"grid-edge-interior-nonempty"))return grid_edge_interior_nonempty;
  if(!strcmp(name,"same-edge-trace"))return same_edge_trace;
  if(!strcmp(name,"grid-edge-support-reflection"))return grid_edge_support_reflection;
  if(!strcmp(name,"grid-edge-degree-two-away"))return grid_edge_degree_two_away;
  if(!strcmp(name,"grid-edge-degree-two-local"))return grid_edge_degree_two_local;
  if(!strcmp(name,"polygon-edge-connected"))return polygon_edge_connected;
  if(!strcmp(name,"polygon-edge-cycle"))return polygon_edge_cycle;
  if(!strcmp(name,"grid-edge-cycle-saturated"))return grid_edge_cycle_saturated;
  if(!strcmp(name,"grid-edge-cycle-traversal"))return grid_edge_cycle_traversal;
  if(!strcmp(name,"grid-edge-degree-two-substar"))return grid_edge_degree_two_substar;
  if(!strcmp(name,"grid-family-support-complex"))return grid_family_support_complex;
  if(!strcmp(name,"grid-edge-common-vertex"))return grid_edge_common_vertex;
  if(!strcmp(name,"polygon-support-grid-index"))return polygon_support_grid_index;
  if(!strcmp(name,"polygon-edge-degree-two"))return polygon_edge_degree_two;
  if(!strcmp(name,"polygon-star-at-index"))return polygon_star_at_index;
  if(!strcmp(name,"polygon-edge-trace-injective"))return polygon_edge_trace_injective;
  if(!strcmp(name,"grid-edge-trace-equality"))return grid_edge_trace_equality;
  if(!strcmp(name,"grid-edge-cycle-contained"))return grid_edge_cycle_contained;
  if(!strcmp(name,"grid-edge-path-other-end"))return grid_edge_path_other_end;
  if(!strcmp(name,"grid-edge-path-cycle-suffix"))return grid_edge_path_cycle_suffix;
  if(!strcmp(name,"polygon-edge-set-contained"))return polygon_edge_set_contained;
  if(!strcmp(name,"grid-edge-star-other"))return grid_edge_star_other;
  if(!strcmp(name,"grid-edge-star-neighbor"))return grid_edge_star_neighbor;
  if(!strcmp(name,"grid-edge-path-exists"))return grid_edge_path_exists;
  if(!strcmp(name,"grid-edge-maximal-path"))return grid_edge_maximal_path;
  if(!strcmp(name,"grid-edge-path-append"))return grid_edge_path_append;
  if(!strcmp(name,"grid-edge-endpoints-selected"))return grid_edge_endpoints_selected;
  if(!strcmp(name,"grid-edge-vertices-finite"))return grid_edge_vertices_finite;
  if(!strcmp(name,"polygon-edge-family"))return polygon_edge_family;
  if(!strcmp(name,"grid-edge-vertices-member"))return grid_edge_vertices_member;
  if(!strcmp(name,"structural-edge-set-jordan"))return structural_edge_set_jordan;
  return NULL;
}
