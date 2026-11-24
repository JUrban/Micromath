#include "frame-view.h"

/* Final assembly uses opaque component/label interfaces throughout. */
typedef struct {FolFold uniform[12],named[8];} IntegrationScopes;
static void integration_scopes(IntegrationScopes *s) {
  topology_uniform_scopes(s->uniform);
  Symbol ops[]={require_grid_polygon(topology_state),require_polygon_trace(topology_state),require_plane_complement(topology_state),require_path_joined(topology_state),require_path_component(topology_state),require_at_most_two_path_components(topology_state),require_two_path_components(topology_state),require_two_plane_components(topology_state)};
  for(unsigned i=0;i<8;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(s->named+i,ops[i]);}
}
static void integration_end(IntegrationScopes *s) {
  for(int i=7;i>=0;--i)fol_fold_end(s->named+i);
  topology_uniform_end(s->uniform);
}
PROFILE_STATIC_PROOF(grid_polygon_at_most_two,(void),()) {
  topology_polygon_frame_prepare();
  const char *deps[]={"framed-grid-common-boundary-pair","framed-grid-boundary-reachability","component-pair-upper-bound","grid-polygon-complement-open"};
  for(unsigned j=0;j<4;++j)require_topology_theorem(topology_state,jordan_challenge(deps[j]));
  IntegrationScopes scopes;integration_scopes(&scopes);FolFold folds[5];
  Symbol ops[]={require_grid_edge_components(topology_state),require_polygon_edge(topology_state),require_plane_open(topology_state),require_grid_cells(topology_state),require_rectangle_exterior(topology_state)};
  for(unsigned j=0;j<5;++j)fol_fold_begin(folds+j,ops[j]);
  Symbol g=term(require_grid_polygon(topology_state),X,Y),outside=unary(require_plane_complement(topology_state),unary(require_polygon_trace(topology_state),X));
  proof_profile_enter("grid upper bound: shared frame");
  PolygonFrameView frame=topology_polygon_frame_view(X,Y,logic_assume(g));
  proof_profile_leave();proof_profile_enter("grid upper bound: combine boundary contracts");
  Theorem pair=topology_implication("framed-grid-common-boundary-pair",X,term(boolean.Pair,frame.grid,frame.outer),topology_polygon_frame_pair_premise(&frame));
  Symbol uv=fol_witness(get_thm(pair)->y,true),U=unary(boolean.P0,uv),V=unary(boolean.P1,uv);
  Theorem labels=fol_exists_eliminate(pair);
  Theorem reach=topology_implication("framed-grid-boundary-reachability",term(boolean.Pair,frame.outer,X),term(boolean.Pair,frame.grid,frame.inner),topology_polygon_frame_reachability_premise(&frame));
  Theorem reached=fol_exists_eliminate(reach),every=logic_and_right(logic_and_right(logic_and_right(reached)));
  Theorem rule=logic_from_truth(g,topology_truth("component-pair-upper-bound",outside,term(boolean.Pair,U,V)));
  ThmBody implication=topology_application(get_thm(rule)->y,boolean.Impl),premise=topology_application(implication.x,boolean.And);
  Symbol all=premise.y,z=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x);Theorem member=logic_and_right(logic_assume(h));
  Theorem hit=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,every),z),member,NULL);
  Symbol index=fol_witness(get_thm(hit)->y,true);Theorem selected=fol_exists_eliminate(hit),inLabel=logic_and_right(selected);
  Theorem equal=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,labels),index),logic_and_left(selected),NULL);
  Symbol component=term(require_path_component(topology_state),z,outside);
  Theorem inPair=fol_eq_rewrite_bounded(inLabel,topology_guarded_argument(sets.In,equal,component,true),NULL);
  Theorem cover=fol_all_intro(all,logic_curry(fol_align_conclusion_bounded(inPair,at.y,NULL)));
  Theorem open=topology_implication("grid-polygon-complement-open",X,Y,logic_assume(g));
  Theorem typed=logic_and_left(fol_rewrite(open,topology_opened(require_plane_open(topology_state),outside,outside)));
  Theorem result=fol_apply_bounded(rule,bool_implications_conjoin(typed,cover),NULL);
  proof_profile_leave();for(int j=4;j>=0;--j)fol_fold_end(folds+j);integration_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_polygon_jordan_from_bound,(void),()) {
  const char *deps[]={"grid-polygon-distinct-components","grid-polygon-complement-open","two-path-components-from-bound","two-path-components"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  IntegrationScopes scopes;integration_scopes(&scopes);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("grid-polygon-jordan-from-bound")->recipe);
  ThmBody statement=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=statement.x;
  Theorem given=logic_assume(g),polygon=logic_and_left(given),bound=logic_and_right(given);
  Symbol outside=unary(require_plane_complement(topology_state),unary(require_polygon_trace(topology_state),X));
  Theorem existence=topology_implication("grid-polygon-distinct-components",X,Y,polygon);
  Symbol selected=fol_witness(get_thm(existence)->y,true),points=term(boolean.Pair,unary(boolean.P0,selected),unary(boolean.P1,selected));Theorem witness=fol_exists_eliminate(existence);
  Theorem members=logic_and_left(witness),unjoined=logic_and_left(logic_and_right(witness));
  Theorem pair=topology_implication("two-path-components-from-bound",outside,points,bool_implications_conjoin(bound,bool_implications_conjoin(members,unjoined)));
  Theorem open=topology_implication("grid-polygon-complement-open",X,Y,polygon);
  Theorem pieces=topology_implication("two-path-components",outside,points,bool_implications_conjoin(open,pair));
  Symbol component=require_path_component(topology_state),a=term(component,unary(boolean.P0,points),outside),b=term(component,unary(boolean.P1,points),outside);
  Theorem result=fol_exists_intro(statement.y,term(boolean.Pair,a,b),pieces);
  integration_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_polygon_jordan,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("grid-polygon-at-most-two"));
  require_topology_theorem(topology_state,jordan_challenge("grid-polygon-jordan-from-bound"));
  IntegrationScopes scopes;integration_scopes(&scopes);
  Theorem polygon=logic_assume(term(require_grid_polygon(topology_state),X,Y));
  Theorem upper=topology_implication("grid-polygon-at-most-two",X,Y,polygon);
  Theorem result=topology_implication("grid-polygon-jordan-from-bound",X,Y,bool_implications_conjoin(polygon,upper));
  integration_end(&scopes);return result;
}
/* Membership in a collapsed unordered pair becomes one equality. This small
 * conversion is kept separate from geometric reasoning and never opens a
 * path-component definition. */
static Theorem integration_collapsed_pair(Symbol value,Symbol a,Symbol b,
                                         Theorem member,Theorem same) {
  Theorem choices=fol_rewrite(member,set_upair_membership(value,a,b));
  Theorem change=topology_guarded_argument(equality_axioms.Eq,logic_eq_symmetry(same),value,true);
  ThmBody eq=topology_application(get_thm(change)->y,equality_axioms.Eq);
  Theorem rewrite=topology_guarded_argument(boolean.Or,change,eq.y,true);
  choices=fol_eq_rewrite_bounded(choices,rewrite,NULL);
  return fol_rewrite(choices,bool_or_idempotent(eq.y));
}
PROFILE_STATIC_PROOF(framed_grid_boundary_components,(void),()) {
  const char *deps[]={"framed-grid-common-boundary-pair","framed-grid-boundary-reachability","grid-polygon-distinct-components"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  IntegrationScopes scopes;integration_scopes(&scopes);FolFold folds[7];
  Symbol ops[]={require_grid_edge_components(topology_state),require_polygon_edge(topology_state),require_open_rectangle(topology_state),require_closed_rectangle(topology_state),require_grid_cells(topology_state),require_rectangle_exterior(topology_state),require_finite(topology_state)};
  for(unsigned i=0;i<7;++i)fol_fold_begin(folds+i,ops[i]);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("framed-grid-boundary-components")->recipe);
  ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=law.x;
  Symbol grid=unary(boolean.P0,Y),boxes=unary(boolean.P1,Y),outer=unary(boolean.P0,boxes),inner=unary(boolean.P1,boxes);
  Symbol trace=unary(require_polygon_trace(topology_state),X),outside=unary(require_plane_complement(topology_state),trace);
  Symbol inside=term(require_closed_rectangle(topology_state),unary(boolean.P0,inner),unary(boolean.P1,inner)),enclosure=term(require_open_rectangle(topology_state),unary(boolean.P0,outer),unary(boolean.P1,outer));
  Theorem given=logic_assume(g),polygon=logic_and_left(given),rest=logic_and_right(given),frame=logic_and_left(rest),inclusions=logic_and_right(rest);
  Theorem chain=set_subset_transitive(trace,inside,enclosure);
  Theorem contained=bool_implication_transitive(fol_align_conclusion_bounded(inclusions,get_thm(chain)->x,NULL),chain);
  Theorem pair=topology_implication("framed-grid-common-boundary-pair",X,term(boolean.Pair,grid,outer),bool_implications_conjoin(polygon,bool_implications_conjoin(frame,contained)));
  Symbol uv=fol_witness(get_thm(pair)->y,true),u=unary(boolean.P0,uv),v=unary(boolean.P1,uv);
  Theorem labels=fol_exists_eliminate(pair);
  Theorem reach=topology_implication("framed-grid-boundary-reachability",term(boolean.Pair,outer,X),term(boolean.Pair,grid,inner),bool_implications_conjoin(bool_implications_conjoin(frame,polygon),inclusions));
  Theorem reached=fol_exists_eliminate(reach),every=logic_and_right(logic_and_right(logic_and_right(reached)));
  ThmBody goal=topology_application(get_thm(fol_evaluate(uv,fol_body(law.y,true)))->f,boolean.And);
  ThmBody both=topology_application(goal.y,boolean.And);Symbol all=both.y,z=fol_witness(all,false);
  ThmBody at=topology_application(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x);Theorem member=logic_and_right(logic_assume(h));
  Theorem hit=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,every),z),member,NULL);
  Symbol index=fol_witness(get_thm(hit)->y,true);Theorem selected=fol_exists_eliminate(hit);
  Theorem label=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,labels),index),logic_and_left(selected),NULL);
  Symbol component=require_path_component(topology_state),cz=term(component,z,outside);
  Theorem inPair=fol_eq_rewrite_bounded(logic_and_right(selected),topology_guarded_argument(sets.In,label,cz,true),NULL);
  Theorem cover=fol_all_intro(all,logic_curry(fol_align_conclusion_bounded(inPair,at.y,NULL)));
  Theorem two=topology_implication("grid-polygon-distinct-components",X,grid,polygon);
  Symbol pq=fol_witness(get_thm(two)->y,true),p=unary(boolean.P0,pq),q=unary(boolean.P1,pq);
  Theorem points=fol_exists_eliminate(two),members=logic_and_left(points),different=logic_and_right(logic_and_right(points));
  Theorem first=fol_apply_bounded(fol_all_eliminate(cover,p),logic_and_left(members),NULL),second=fol_apply_bounded(fol_all_eliminate(cover,q),logic_and_right(members),NULL);
  Symbol k=term(boolean.And,g,eq_value(u,v));Theorem same=logic_and_right(logic_assume(k));
  Theorem pEqual=integration_collapsed_pair(term(component,p,outside),u,v,logic_weaken(k,first),same);
  Theorem qEqual=integration_collapsed_pair(term(component,q,outside),u,v,logic_weaken(k,second),same);
  Theorem equal=topology_equal_chain(pEqual,logic_eq_symmetry(qEqual));
  Theorem distinct=topology_negate_after_contradiction(logic_contradiction(equal,logic_weaken(k,different),boolean.False));
  Theorem result=fol_exists_intro(law.y,uv,bool_implications_conjoin(distinct,bool_implications_conjoin(labels,cover)));
  for(int i=6;i>=0;--i)fol_fold_end(folds+i);
  integration_end(&scopes);return result;
}
typedef struct {IntegrationScopes base;FolFold extra[14],edges;} CommonGridScopes;
static void common_grid_scopes(CommonGridScopes *s) {
  integration_scopes(&s->base);
  Symbol ops[]={require_grid_vertex(topology_state),require_grid_edge(topology_state),require_rectilinear_walk(topology_state),require_vertex_simple_walk(topology_state),require_coordinate_grid(topology_state),require_function_image(topology_state),require_finite(topology_state),require_walk_start(topology_state),require_walk_end(topology_state),require_graph_apply(topology_state),require_natural(topology_state),require_to_nat(topology_state),require_natural_successor(topology_state),require_successor(topology_state)};
  (void)fol_prove_unary(ops[7]);(void)fol_prove_unary(ops[8]);
  for(unsigned i=0;i<14;++i)fol_fold_begin(s->extra+i,ops[i]);
  fol_fold_binder_begin(&s->edges,require_walk_edges(topology_state),2);
}
static void common_grid_end(CommonGridScopes *s) {
  fol_fold_end(&s->edges);for(int i=13;i>=0;--i)fol_fold_end(s->extra+i);integration_end(&s->base);
}
static ThmBody integration_statement(const char *name) {
  Symbol c=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
}
PROFILE_STATIC_PROOF(grid_polygon_restrict,(void),()) {
  const char *deps[]={"grid-edge-restrict","walk-vertex-range","walk-endpoints-range"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  CommonGridScopes scopes;common_grid_scopes(&scopes);
  ThmBody law=integration_statement("grid-polygon-restrict");Symbol g=law.x;
  Symbol old=unary(boolean.P0,Y),mesh=unary(boolean.P1,Y),polygon=require_grid_polygon(topology_state),edges=require_walk_edges(topology_state),edge=require_grid_edge(topology_state),apply=require_graph_apply(topology_state),next=require_natural_successor(topology_state),n=topology_walk_count(X);
  Theorem given=logic_assume(g),conditions=logic_and_right(given),axes=logic_and_left(conditions),vertices=logic_and_right(conditions);
  Theorem parts=fol_rewrite(logic_and_left(given),topology_opened(polygon,X,old)),simple=logic_and_left(parts),rest=logic_and_right(parts),tail=logic_and_right(rest),closing=logic_and_left(tail);
  Theorem valid=logic_and_left(fol_rewrite(simple,topology_opened(require_vertex_simple_walk(topology_state),X,X))),nn=topology_polygon_natural(simple);
  Symbol oldBody=term(edge,context.Bvar0,ctx_lift(old)),newBody=term(edge,context.Bvar0,ctx_lift(mesh));
  Theorem oldAll=fol_rewrite(logic_and_left(rest),topology_opened(edges,X,oldBody)),newDef=topology_opened(edges,X,newBody);
  Symbol all=get_thm(newDef)->f,k=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x);Theorem index=logic_and_right(logic_assume(h)),number=logic_weaken(h,nn);
  Theorem oldAt=fol_all_eliminate(logic_weaken(h,oldAll),k),rawIndex=index;
  if(!fol_match(get_thm(index)->y,set_in(k,n)))
    index=fol_eq_rewrite_bounded(index,topology_guarded_argument(sets.In,topology_walk_fixed_natural(n,number),k,true),NULL);
  Symbol expected=topology_application(get_thm(oldAt)->y,boolean.Impl).x;
  Theorem first=fol_apply_bounded(oldAt,fol_match(get_thm(rawIndex)->y,expected)?rawIndex:index,NULL);
  Symbol indices[]={k,unary(next,k)},points[]={term(apply,X,k),term(apply,X,unary(next,k))};
  Theorem bounds[]={topology_walk_successor_member(n,k,number,logic_or_intro(index,eq_value(k,n),false)),topology_walk_next_member(n,k,number,index)},onGrid[2];
  for(unsigned i=0;i<2;++i){
    bounds[i]=fol_eq_rewrite_bounded(bounds[i],topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,number),indices[i],true),NULL);
    Theorem range=topology_implication("walk-vertex-range",X,indices[i],bool_implications_conjoin(logic_weaken(h,valid),bounds[i]));
    onGrid[i]=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,vertices),points[i]),range,NULL);
  }
  Theorem step=topology_implication("grid-edge-restrict",term(boolean.Pair,points[0],points[1]),Y,bool_implications_conjoin(first,bool_implications_conjoin(logic_weaken(h,axes),bool_implications_conjoin(onGrid[0],onGrid[1]))));
  Theorem every=fol_all_intro(all,logic_curry(fol_align_conclusion_bounded(step,at.y,NULL))),newEdges=fol_rewrite_reverse(every,newDef);
  Symbol ends[]={unary(require_walk_end(topology_state),X),unary(require_walk_start(topology_state),X)};
  Theorem endMembers=topology_implication("walk-endpoints-range",X,Y,valid);
  for(unsigned i=0;i<2;++i)onGrid[i]=fol_apply_bounded(fol_all_eliminate(vertices,ends[i]),i?logic_and_left(endMembers):logic_and_right(endMembers),NULL);
  Theorem endEdge=topology_implication("grid-edge-restrict",term(boolean.Pair,ends[0],ends[1]),Y,bool_implications_conjoin(closing,bool_implications_conjoin(axes,bool_implications_conjoin(onGrid[0],onGrid[1]))));
  Theorem result=bool_implications_conjoin(simple,bool_implications_conjoin(newEdges,bool_implications_conjoin(endEdge,logic_and_right(tail))));
  Theorem def=topology_opened(polygon,X,mesh);result=fol_rewrite_reverse(fol_align_conclusion_bounded(result,get_thm(def)->f,NULL),def);
  common_grid_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(two_polygons_common_grid,(void),()) {
  const char *deps[]={"grid-polygon-restrict","grid-polygon-vertex-image","coordinate-grid-contained","coordinate-grid-member","coordinate-grid-finite","coordinate-grid-real","walk-vertices-finite"};
  for(unsigned i=0;i<7;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-union"));
  CommonGridScopes scopes;common_grid_scopes(&scopes);
  ThmBody law=integration_statement("two-polygons-common-grid");Symbol g=law.x;
  Symbol w[]={boolean.P0,boolean.P1},range[]={unary(require_function_image(topology_state),w[0]),unary(require_function_image(topology_state),w[1])};
  Symbol cloud=set_union2(range[0],range[1]),mesh=unary(require_coordinate_grid(topology_state),cloud),vertex=require_grid_vertex(topology_state);
  Theorem given=logic_assume(g),polygon[]={logic_and_left(given),logic_and_right(given)},vertices[2],finite[2];
  for(unsigned i=0;i<2;++i){
    vertices[i]=topology_implication("grid-polygon-vertex-image",w[i],Y,polygon[i]);
    Theorem simple=logic_and_left(fol_rewrite(polygon[i],topology_opened(require_grid_polygon(topology_state),w[i],Y)));
    Theorem valid=logic_and_left(fol_rewrite(simple,topology_opened(require_vertex_simple_walk(topology_state),w[i],w[i])));
    finite[i]=topology_implication("walk-vertices-finite",w[i],Y,valid);
  }
  Theorem rule=logic_from_truth(g,topology_truth("coordinate-grid-contained",cloud,Y));
  Symbol all=topology_application(get_thm(rule)->y,boolean.Impl).x,z=fol_witness(all,false);
  ThmBody at=topology_application(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem cases=fol_rewrite(logic_and_right(logic_assume(h)),set_union2_membership(z,range[0],range[1])),branches[2];
  for(unsigned i=0;i<2;++i){Symbol k=term(boolean.And,h,set_in(z,range[i]));branches[i]=fol_apply_bounded(fol_all_eliminate(logic_weaken(k,vertices[i]),z),logic_and_right(logic_assume(k)),NULL);}
  Theorem every=fol_all_intro(all,logic_curry(fol_align_conclusion_bounded(logic_or_cases(cases,branches[0],branches[1]),at.y,NULL)));
  Theorem axes=fol_apply_bounded(rule,every,NULL),retained[2];
  for(unsigned i=0;i<2;++i){
    Theorem restriction=logic_from_truth(g,topology_truth("grid-polygon-restrict",w[i],term(boolean.Pair,Y,mesh)));
    ThmBody need=topology_application(topology_application(get_thm(restriction)->y,boolean.Impl).x,boolean.And);
    Symbol targetAll=topology_application(need.y,boolean.And).y,q=fol_witness(targetAll,false);
    ThmBody qa=topology_application(get_thm(fol_evaluate(q,fol_body(targetAll,false)))->f,boolean.Impl);Symbol k=term(boolean.And,g,qa.x);
    Theorem member=logic_and_right(logic_assume(k)),onOld=fol_apply_bounded(fol_all_eliminate(logic_weaken(k,vertices[i]),q),member,NULL);
    Theorem typed=logic_and_left(fol_rewrite(onOld,topology_opened(vertex,q,Y)));
    Theorem inCloud=fol_rewrite_reverse(logic_or_intro(member,set_in(q,range[1-i]),i!=0),set_union2_membership(q,range[0],range[1]));
    Theorem onNew=topology_implication("coordinate-grid-member",cloud,q,bool_implications_conjoin(inCloud,typed));
    Theorem allNew=fol_all_intro(targetAll,logic_curry(fol_align_conclusion_bounded(onNew,qa.y,NULL)));
    retained[i]=fol_apply_bounded(restriction,bool_implications_conjoin(polygon[i],bool_implications_conjoin(axes,allNew)),NULL);
  }
  Theorem finiteUnion=fol_apply_bounded(logic_from_truth(g,topology_cardinal_truth("finite-union",range[0],range[1])),bool_implications_conjoin(finite[0],finite[1]),NULL);
  Theorem finiteGrid=topology_implication("coordinate-grid-finite",cloud,Y,finiteUnion),real=logic_from_truth(g,topology_truth("coordinate-grid-real",cloud,Y));
  Theorem result=bool_implications_conjoin(bool_implications_conjoin(finiteGrid,real),bool_implications_conjoin(retained[0],retained[1]));
  common_grid_end(&scopes);return result;
}
TopologyDerivation topology_grid_integration_derivation(const char *name) {
  if(!strcmp(name,"grid-polygon-restrict"))return grid_polygon_restrict;
  if(!strcmp(name,"two-polygons-common-grid"))return two_polygons_common_grid;
  if(!strcmp(name,"grid-polygon-at-most-two"))return grid_polygon_at_most_two;
  if(!strcmp(name,"grid-polygon-jordan-from-bound"))return grid_polygon_jordan_from_bound;
  if(!strcmp(name,"grid-polygon-jordan"))return grid_polygon_jordan;
  if(!strcmp(name,"framed-grid-boundary-components"))return framed_grid_boundary_components;
  return NULL;
}
