#include "prover/topology/internal.h"

/* The geometry ends at aligned edges. Finite-sequence constancy and the
   existing open-set rectilinearization theorem handle all longer paths. */
typedef struct { FolFold uniform[12], named[19], graph; } PathParityScopes;
static void path_parity_scopes(PathParityScopes *s) {
  topology_uniform_scopes(s->uniform);
  Symbol ops[]={require_polygon_parity(topology_state),require_polygon_trace(topology_state),require_grid_polygon(topology_state),require_axis_aligned(topology_state),require_axis_trace(topology_state),require_rectilinear_walk(topology_state),require_walk_in(topology_state),require_walk_trace(topology_state),require_walk_start(topology_state),require_walk_end(topology_state),require_natural(topology_state),require_successor(topology_state),require_natural_successor(topology_state),require_to_nat(topology_state),require_plane_complement(topology_state),require_rectilinear_joined(topology_state),require_path_joined(topology_state),require_path_component(topology_state),require_plane_open(topology_state)};
  for(unsigned k=0;k<19;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(s->named+k,ops[k]);}
  fol_fold_binder_begin(&s->graph,require_function_graph(topology_state),2);
}
static void path_parity_end(PathParityScopes *s) {
  fol_fold_end(&s->graph);for(int k=18;k>=0;--k)fol_fold_end(s->named+k);topology_uniform_end(s->uniform);
}
static Symbol path_parity_guard(const char *name) {
  Symbol challenge=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
}
static Theorem path_parity_open(Theorem fact,Symbol f,Symbol x,Symbol y) {
  Theorem definition=topology_opened(f,x,y);
  return logic_rewrite(topology_matched(fact,get_thm(definition)->out),definition);
}
PROFILE_STATIC_PROOF(polygon_parity_aligned_move, (void), ()) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-parity-vertical-move"));
  require_topology_theorem(topology_state,jordan_challenge("polygon-parity-disjoint-move"));
  PathParityScopes scopes;path_parity_scopes(&scopes);
  Symbol move=unary(boolean.P1,Y),a=unary(boolean.P0,move),b=unary(boolean.P1,move),g=path_parity_guard("polygon-parity-aligned-move");
  Theorem given=logic_assume(g),polygon=logic_and_left(given),rest=logic_and_right(given),apart=logic_and_right(rest),cases=path_parity_open(logic_and_left(rest),require_axis_aligned(topology_state),a,b),branches[2];
  ThmBody options=topology_application(get_thm(cases)->y,boolean.Or);Symbol choices[]={options.x,options.y};
  for(unsigned k=0;k<2;++k){
    Symbol h=term(boolean.And,g,choices[k]);Theorem motion=bool_implications_conjoin(logic_and_right(logic_assume(h)),logic_weaken(h,apart));
    branches[k]=k?topology_implication("polygon-parity-disjoint-move",X,move,motion):topology_implication("polygon-parity-vertical-move",X,Y,bool_implications_conjoin(logic_weaken(h,polygon),motion));
  }
  Symbol target=eq_value(term(require_polygon_parity(topology_state),X,a),term(require_polygon_parity(topology_state),X,b));
  Theorem result=logic_or_cases(cases,topology_matched(branches[0],target),topology_matched(branches[1],target));path_parity_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(polygon_parity_walk, (void), ()) {
  proof_profile_enter("parity walk: prerequisites");
  const char *deps[]={"polygon-parity-aligned-move","finite-sequence-constant","walk-edge-in-trace"};for(unsigned k=0;k<3;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-member"));require_set_theory_theorem(topology_state,set_theory_challenge("ordinal-successor-comparison"));(void)fun_graph_value(topology_state,X,Y,X);
  proof_profile_leave();proof_profile_enter("parity walk: complement setup");
  PathParityScopes scopes;path_parity_scopes(&scopes);
  Symbol w=boolean.P0,grid=boolean.P1,n=topology_walk_count(Y),f=(Y),parity=require_polygon_parity(topology_state),apply=require_graph_apply(topology_state),boundary=unary(require_polygon_trace(topology_state),w),outside=unary(require_plane_complement(topology_state),boundary),trace=unary(require_walk_trace(topology_state),Y),domain=unary(require_successor(topology_state),n),body=term(parity,ctx_lift(w),term(apply,ctx_lift(f),context.Bvar0)),graph=term(require_function_graph(topology_state),domain,body),g=path_parity_guard("polygon-parity-walk");
  Theorem given=logic_assume(g),polygon=logic_and_left(given),inside=path_parity_open(logic_and_right(given),require_walk_in(topology_state),Y,outside),valid=fol_rewrite(logic_and_left(inside),topology_walk_structure(Y)),natural=logic_and_left(valid),edges=logic_and_right(logic_and_right(logic_and_right(logic_and_right(valid)))),contained=logic_and_right(inside);
  /* Disjointness is inherited from the whole complement; no pointwise
     geometry or complement membership reasoning is repeated per edge. */
  Theorem apart=logic_from_truth(g,set_disjoint_difference(boundary,require_complex_set(topology_state)));
  Theorem complement=topology_opened(require_plane_complement(topology_state),boundary,boundary);
  complement=topology_chain(complement,fol_equal(get_thm(complement)->f,set_difference(require_complex_set(topology_state),boundary)));
  apart=logic_rewrite_reverse(apart,proof_congruence(sets.Disjoint,proof_refl(boundary),complement));
  proof_profile_leave();proof_profile_enter("parity walk: label domain");
  Symbol constant=definition_require(topology_state,&jordan_challenge("finite-sequence-constant")->recipe);ThmBody rule=topology_application(get_thm(topology_opened(constant,n,graph))->f,boolean.Impl),premise=topology_application(rule.x,boolean.And);
  Symbol all=premise.y,k=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x),nk=unary(require_natural_successor(topology_state),k),a=term(apply,f,k),b=term(apply,f,nk),edge=term(require_axis_trace(topology_state),a,b);
  Theorem nn=logic_weaken(h,natural),member=topology_matched(logic_and_right(logic_assume(h)),set_in(k,n)),oldBound,nextBound;topology_finite_index_bounds(n,k,nn,member,&oldBound,&nextBound);
  proof_profile_leave();proof_profile_enter("parity walk: edge transfer");
  Theorem aligned=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,edges),k),member,NULL);
  Theorem index=logic_eq_rewrite(member,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_fixed_natural(n,nn)),k,true));
  Theorem edgeSubset=topology_implication("walk-edge-in-trace",Y,k,index),outsideEdge=topology_subset_chain(edge,trace,outside,edgeSubset,logic_weaken(h,contained));
  Theorem disjoint=bool_implication_transitive(bool_implications_conjoin(logic_weaken(h,apart),outsideEdge),set_disjoint_subset(boundary,outside,edge));
  Theorem step=topology_implication("polygon-parity-aligned-move",w,term(boolean.Pair,grid,term(boolean.Pair,a,b)),bool_implications_conjoin(logic_weaken(h,polygon),bool_implications_conjoin(aligned,disjoint)));
  proof_profile_leave();proof_profile_enter("parity walk: finite sequence and endpoints");
  Theorem left=topology_finite_label_value(domain,body,k,oldBound),right=topology_finite_label_value(domain,body,nk,topology_matched(nextBound,set_in(nk,domain))),equal=topology_equal_chain(topology_equal_chain(left,step),logic_eq_symmetry(right));
  Theorem every=fol_all_intro(all,logic_curry(topology_matched(equal,at.y))),endpoints=topology_implication("finite-sequence-constant",n,graph,topology_matched(bool_implications_conjoin(natural,every),rule.x));
  Theorem zero=topology_natural_zero_successor(n,natural),self=logic_from_truth(g,proof_equation(eq_reflexive(n))),last=logic_rewrite_reverse(logic_or_intro(self,set_in(n,n),true),topology_exact_truth(topology_walk_set_truth("successor-membership",n,n)));
  left=topology_finite_label_value(domain,body,boolean.False,zero);right=topology_finite_label_value(domain,body,n,last);
  Theorem result=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(left),endpoints),right);
  Theorem start=topology_exact_under(g,topology_opened(require_walk_start(topology_state),Y,Y)),end=topology_equal_chain(topology_exact_under(g,topology_opened(require_walk_end(topology_state),Y,Y)),topology_guarded_argument(apply,topology_walk_fixed_natural(n,natural),f,true));
  result=topology_equal_chain(topology_guarded_argument(parity,start,w,true),topology_equal_chain(result,logic_eq_symmetry(topology_guarded_argument(parity,end,w,true))));path_parity_end(&scopes);proof_profile_leave();return result;
}
PROFILE_STATIC_PROOF(polygon_parity_rectilinear_joined, (void), ()) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-parity-walk"));
  PathParityScopes scopes;path_parity_scopes(&scopes);
  Symbol w=boolean.P0,outside=unary(require_plane_complement(topology_state),unary(require_polygon_trace(topology_state),w)),parity=require_polygon_parity(topology_state),g=path_parity_guard("polygon-parity-rectilinear-joined");
  Theorem given=logic_assume(g),ex=path_parity_open(logic_and_right(given),require_rectilinear_joined(topology_state),Y,outside);Symbol walk=fol_witness(get_thm(ex)->y,true);Theorem chosen=fol_exists_eliminate(ex),ends=logic_and_right(chosen);
  Theorem result=topology_implication("polygon-parity-walk",X,walk,bool_implications_conjoin(logic_and_left(given),logic_and_left(chosen)));
  result=topology_equal_chain(logic_eq_symmetry(topology_guarded_argument(parity,logic_and_left(ends),w,true)),topology_equal_chain(result,topology_guarded_argument(parity,logic_and_right(ends),w,true)));path_parity_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(polygon_parity_path_joined, (void), ()) {
  const char *deps[]={"polygon-parity-rectilinear-joined","grid-polygon-complement-open","open-path-joined-rectilinear"};for(unsigned k=0;k<3;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  PathParityScopes scopes;path_parity_scopes(&scopes);
  Symbol outside=unary(require_plane_complement(topology_state),unary(require_polygon_trace(topology_state),boolean.P0)),g=path_parity_guard("polygon-parity-path-joined");Theorem given=logic_assume(g),polygon=logic_and_left(given);
  Theorem open=topology_implication("grid-polygon-complement-open",boolean.P0,boolean.P1,polygon),joined=topology_implication("open-path-joined-rectilinear",Y,outside,bool_implications_conjoin(open,logic_and_right(given))),result=topology_implication("polygon-parity-rectilinear-joined",X,Y,bool_implications_conjoin(polygon,joined));path_parity_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(polygon_parity_component, (void), ()) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-parity-path-joined"));
  PathParityScopes scopes;path_parity_scopes(&scopes);
  Symbol a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),outside=unary(require_plane_complement(topology_state),unary(require_polygon_trace(topology_state),boolean.P0)),g=path_parity_guard("polygon-parity-component");Theorem given=logic_assume(g),joined=logic_and_right(logic_rewrite(topology_matched(logic_and_right(given),get_thm(topology_component_member(b,a,outside))->out),topology_component_member(b,a,outside))),result=topology_implication("polygon-parity-path-joined",X,term(boolean.Pair,a,b),bool_implications_conjoin(logic_and_left(given),joined));path_parity_end(&scopes);return result;
}

/* Equality with the complementary parity contradicts equality of parities.
   Boolean cases avoid assuming an arbitrary Boolean value is already rounded. */
PROFILE_STATIC_PROOF(polygon_opposite_parity_separated, (void), ()) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-parity-path-joined"));
  PathParityScopes scopes;path_parity_scopes(&scopes);
  Symbol w=boolean.P0,b=unary(boolean.P1,Y),q=term(require_polygon_parity(topology_state),w,b),nq=unary(boolean.Not,q),outside=unary(require_plane_complement(topology_state),unary(require_polygon_trace(topology_state),w)),joined=term(require_path_joined(topology_state),Y,outside),g=path_parity_guard("polygon-opposite-parity-separated"),h=term(boolean.And,g,joined);
  Theorem given=logic_weaken(h,logic_assume(g)),same=topology_implication("polygon-parity-path-joined",X,Y,bool_implications_conjoin(logic_and_left(given),logic_and_right(logic_assume(h))));
  Theorem impossible=topology_matched(topology_equal_chain(logic_eq_symmetry(same),logic_and_right(given)),eq_value(q,nq));
  Theorem cases=logic_from_truth(h,proof_equation(proof_symm(bool_or_complement(q)))),branches[2];Symbol choices[]={q,nq};
  for(unsigned k=0;k<2;++k){
    Symbol local=term(boolean.And,h,choices[k]);Theorem assumption=logic_and_right(logic_assume(local)),equality=logic_weaken(local,impossible);
    if(k)equality=logic_eq_symmetry(equality);
    Theorem other=logic_eq_rewrite(assumption,equality);
    branches[k]=logic_contradiction(k?other:assumption,k?assumption:other,boolean.False);
  }
  Theorem result=topology_negate_after_contradiction(logic_or_cases(cases,branches[0],branches[1]));path_parity_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(polygon_vertical_distinct_components, (void), ()) {
  proof_profile_enter("vertical separation: prerequisites");
  const char *deps[]={"polygon-vertical-complement-parity","polygon-opposite-parity-separated","open-separated-components","grid-polygon-complement-open"};
  for(unsigned k=0;k<4;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  proof_profile_leave();proof_profile_enter("vertical separation: witness and components");
  PathParityScopes scopes;path_parity_scopes(&scopes);
  Symbol w=boolean.P0,grid=unary(boolean.P0,Y),data=unary(boolean.P1,Y),coords=unary(boolean.P1,data),height=unary(boolean.P1,coords),outside=unary(require_plane_complement(topology_state),unary(require_polygon_trace(topology_state),w)),g=path_parity_guard("polygon-vertical-distinct-components"),pair=require_complex_pair(topology_state);
  FolFold pairFold;proof_recipes_add_constructor(pair);fol_fold_begin(&pairFold,pair);
  Theorem given=logic_assume(g),polygon=logic_and_left(given),ex=topology_implication("polygon-vertical-complement-parity",X,Y,given);
  Symbol witness=fol_witness(get_thm(ex)->y,true),a=term(pair,unary(boolean.P0,witness),height),b=term(pair,unary(boolean.P1,witness),height),points=term(boolean.Pair,a,b);
  Theorem at=fol_exists_eliminate(ex),rest=logic_and_right(logic_and_right(at)),members=logic_and_left(rest),opposite=logic_and_right(rest);
  Theorem separated=topology_implication("polygon-opposite-parity-separated",term(boolean.Pair,w,grid),points,bool_implications_conjoin(polygon,opposite));
  Theorem open=topology_implication("grid-polygon-complement-open",w,grid,polygon),properties=topology_implication("open-separated-components",outside,points,bool_implications_conjoin(open,bool_implications_conjoin(members,separated)));
  Theorem different=logic_and_right(logic_and_right(logic_and_right(logic_and_right(properties))));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("polygon-vertical-distinct-components")->recipe),target=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).y;
  Theorem result=fol_exists_intro(target,points,bool_implications_conjoin(members,bool_implications_conjoin(separated,different)));fol_fold_end(&pairFold);path_parity_end(&scopes);proof_profile_leave();return result;
}
PROFILE_STATIC_PROOF(polygon_vertical_complement_disconnected, (void), ()) {
  const char *deps[]={"polygon-vertical-distinct-components","open-separated-disconnected","grid-polygon-complement-open"};
  for(unsigned k=0;k<3;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  PathParityScopes scopes;path_parity_scopes(&scopes);FolFold connected;fol_fold_begin(&connected,require_plane_connected(topology_state));
  Symbol w=boolean.P0,grid=unary(boolean.P0,Y),outside=unary(require_plane_complement(topology_state),unary(require_polygon_trace(topology_state),w)),g=path_parity_guard("polygon-vertical-complement-disconnected");
  Theorem given=logic_assume(g),ex=topology_implication("polygon-vertical-distinct-components",X,Y,given);Symbol points=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex),members=logic_and_left(at),separated=logic_and_left(logic_and_right(at)),open=topology_implication("grid-polygon-complement-open",w,grid,logic_and_left(given));
  Theorem result=topology_implication("open-separated-disconnected",outside,points,bool_implications_conjoin(open,bool_implications_conjoin(members,separated)));
  fol_fold_end(&connected);path_parity_end(&scopes);return result;
}

/* Given exact expanded-round equations for two propositions, retain their
 * equality as a small Boolean iff rather than unfolding their definitions. */
static Theorem parity_boolean_equality(Symbol a,Symbol b,Theorem ra,Theorem rb) {
  Symbol iff=require_iff(topology_state);
  Theorem equation=proof_congruence(equality_axioms.Eq,proof_symm(ra),proof_symm(rb));
  equation=topology_chain(equation,eq_round_iff(a,b));
  equation=topology_chain(equation,ite_round_boolean(iff,a,b));
  return topology_chain(equation,proof_congruence(iff,ra,rb));
}
PROFILE_STATIC_PROOF(polygon_opposite_parity_point,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("grid-polygon-parity-witness"));
  require_topology_theorem(topology_state,jordan_challenge("polygon-parity-rounded"));
  PathParityScopes scopes;path_parity_scopes(&scopes);
  Symbol grid=unary(boolean.P0,Y),z=unary(boolean.P1,Y),g=term(require_grid_polygon(topology_state),X,grid),parity=require_polygon_parity(topology_state);
  Theorem ex=topology_implication("grid-polygon-parity-witness",X,grid,logic_assume(g));
  Symbol pair=fol_witness(get_thm(ex)->y,true),points[]={unary(boolean.P0,pair),unary(boolean.P1,pair),z},values[3];Theorem rounded[3];
  Theorem parts=fol_exists_eliminate(ex),members=logic_and_left(parts);
  for(unsigned i=0;i<3;++i){values[i]=term(parity,X,points[i]);Theorem r=topology_exact_truth(topology_truth("polygon-parity-rounded",X,points[i]));rounded[i]=topology_chain(proof_symm(ite_round_definition(values[i])),r);}
  Theorem negB=topology_chain(ite_round_not(values[1]),proof_diagonal_congruence(boolean.Not,rounded[1])),negZ=topology_chain(ite_round_not(values[2]),proof_diagonal_congruence(boolean.Not,rounded[2]));
  Theorem premise=parity_boolean_equality(values[0],unary(boolean.Not,values[1]),rounded[0],negB),choices[2];
  for(unsigned i=0;i<2;++i)choices[i]=parity_boolean_equality(values[i],unary(boolean.Not,values[2]),rounded[i],negZ);
  Symbol conclusion=term(boolean.Or,get_thm(choices[0])->f,get_thm(choices[1])->f);
  Theorem taut=logic_from_truth(g,boolean_tautology(term(boolean.Impl,get_thm(premise)->f,conclusion),3,values));
  Theorem alternatives=fol_apply_bounded(taut,fol_rewrite(logic_and_right(parts),premise),NULL);
  alternatives=fol_rewrite_reverse(alternatives,proof_congruence(boolean.Or,choices[0],choices[1]));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("polygon-opposite-parity-point")->recipe),target=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).y;
  Theorem branches[2];for(unsigned i=0;i<2;++i){Symbol h=term(boolean.And,g,get_thm(choices[i])->out);Theorem member=i?logic_and_right(members):logic_and_left(members);branches[i]=fol_exists_intro(target,points[i],bool_implications_conjoin(logic_weaken(h,member),logic_and_right(logic_assume(h))));}
  Theorem result=logic_or_cases(alternatives,branches[0],branches[1]);path_parity_end(&scopes);return result;
}
TopologyDerivation topology_path_parity_derivation(const char *name) {
  if(!strcmp(name,"polygon-opposite-parity-point"))return polygon_opposite_parity_point;
  if(!strcmp(name,"polygon-opposite-parity-separated"))return polygon_opposite_parity_separated;
  if(!strcmp(name,"polygon-vertical-distinct-components"))return polygon_vertical_distinct_components;
  if(!strcmp(name,"polygon-vertical-complement-disconnected"))return polygon_vertical_complement_disconnected;
  if(!strcmp(name,"polygon-parity-aligned-move"))return polygon_parity_aligned_move;
  if(!strcmp(name,"polygon-parity-walk"))return polygon_parity_walk;
  if(!strcmp(name,"polygon-parity-rectilinear-joined"))return polygon_parity_rectilinear_joined;
  if(!strcmp(name,"polygon-parity-path-joined"))return polygon_parity_path_joined;
  if(!strcmp(name,"polygon-parity-component"))return polygon_parity_component;
  return NULL;
}
