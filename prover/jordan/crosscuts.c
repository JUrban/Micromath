#include "prover/topology/internal.h"
#include "definitions/jordan/crosscuts.h"
#include "definitions/jordan/edge-sets.h"
#include "definitions/jordan/edge-traversal.h"

typedef struct {FolFold uniform[12],named[8],edges;} CrosscutScopes;
static void crosscut_scopes(CrosscutScopes *s) {
  topology_uniform_scopes(s->uniform);
  Symbol ops[]={require_grid_crosscut(topology_state),require_walk_interior(topology_state),require_walk_arc(topology_state),require_walk_trace(topology_state),require_polygon_trace(topology_state),require_vertex_simple_walk(topology_state),require_walk_start(topology_state),require_walk_end(topology_state)};
  for(unsigned j=0;j<8;++j){proof_recipes_add_constructor(ops[j]);fol_fold_begin(s->named+j,ops[j]);}
  fol_fold_binder_begin(&s->edges,require_walk_edges(topology_state),2);
}
static void crosscut_end(CrosscutScopes *s) {
  fol_fold_end(&s->edges);for(int j=7;j>=0;--j)fol_fold_end(s->named+j);topology_uniform_end(s->uniform);
}
PROFILE_STATIC_PROOF(grid_crosscut_arc,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("simple-grid-walk-arc"));
  require_topology_theorem(topology_state,jordan_challenge("walk-distinct-endpoints-nonzero"));
  CrosscutScopes scopes;crosscut_scopes(&scopes);Symbol cut=require_grid_crosscut(topology_state),g=term(cut,X,Y);
  Theorem parts=fol_rewrite(logic_assume(g),topology_opened(cut,X,Y)),rest=logic_and_right(parts);
  Theorem nonzero=topology_implication("walk-distinct-endpoints-nonzero",X,Y,logic_and_left(logic_and_right(rest)));
  Theorem result=topology_implication("simple-grid-walk-arc",X,unary(boolean.P1,Y),bool_implications_conjoin(logic_and_left(parts),bool_implications_conjoin(logic_and_left(rest),nonzero)));
  crosscut_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_crosscut_interior_disjoint,(void),()) {
  CrosscutScopes scopes;crosscut_scopes(&scopes);
  Symbol cut=require_grid_crosscut(topology_state),g=term(cut,X,Y),inside=unary(require_walk_interior(topology_state),X),trace=unary(require_walk_trace(topology_state),X),polygon=unary(require_polygon_trace(topology_state),unary(boolean.P0,Y));
  Theorem parts=fol_rewrite(logic_assume(g),topology_opened(cut,X,Y)),meet=logic_and_right(logic_and_right(logic_and_right(parts)));
  Theorem def=set_disjoint_definition(inside,polygon);Symbol all=get_thm(def)->f,p=fol_witness(all,false);
  ThmBody at=topology_application(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem interior=topology_opened(require_walk_interior(topology_state),X,X);ThmBody selected=topology_application(get_thm(interior)->f,require_select(topology_state));
  Theorem member=fol_rewrite(logic_and_right(logic_assume(h)),proof_congruence(sets.In,proof_refl(p),interior));
  member=fol_rewrite(member,set_select_membership(p,selected.x,selected.y));
  member=fol_rewrite(member,proof_congruence(boolean.And,proof_refl(set_in(p,selected.x)),fol_evaluate(p,selected.y)));
  Symbol k=term(boolean.And,h,set_in(p,polygon));Theorem inTrace=fol_align_conclusion_bounded(logic_weaken(k,logic_and_left(member)),set_in(p,trace),NULL);
  Theorem common=fol_rewrite_reverse(bool_implications_conjoin(inTrace,logic_and_right(logic_assume(k))),set_intersection_membership(p,trace,polygon));
  Theorem atEnds=fol_eq_rewrite_bounded(common,topology_guarded_argument(sets.In,logic_weaken(k,meet),p,true),NULL);
  Theorem absent=fol_align_conclusion_bounded(logic_weaken(k,logic_and_right(member)),unary(boolean.Not,get_thm(atEnds)->y),NULL);
  Theorem denied=topology_negate_after_contradiction(logic_contradiction(atEnds,absent,boolean.False));
  Theorem result=fol_rewrite_reverse(fol_all_intro(all,logic_curry(denied)),def);
  crosscut_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(walk_arc_interior_equality,(void),()) {
  CrosscutScopes scopes;crosscut_scopes(&scopes);
  Symbol arc=require_walk_arc(topology_state),g=term(arc,X,Y),apply=require_graph_apply(topology_state),image=unary(require_curve_image(topology_state),X),start=unary(require_walk_start(topology_state),Y),end=unary(require_walk_end(topology_state),Y),f1=term(apply,X,boolean.True);
  Theorem parts=fol_rewrite(logic_assume(g),topology_opened(arc,X,Y)),rest=logic_and_right(parts),ends=logic_and_left(rest);
  Theorem first=fol_object_congruence(logic_and_left(ends),set_difference(ctx_lift(image),term(sets.Upair,context.Bvar0,ctx_lift(f1))));
  Theorem second=fol_object_congruence(logic_and_right(ends),set_difference(ctx_lift(image),term(sets.Upair,ctx_lift(start),context.Bvar0)));
  Theorem third=fol_object_congruence(logic_and_right(rest),set_difference(context.Bvar0,ctx_lift(set_upair(start,end))));
  Theorem same=topology_equal_chain(topology_equal_chain(first,second),third);
  same=topology_equal_chain(same,topology_exact_under(g,proof_symm(topology_opened(require_walk_interior(topology_state),Y,Y))));
  Theorem result=same;
  crosscut_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(walk_arc_interior_connected,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("arc-interior-connected"));
  require_topology_theorem(topology_state,jordan_challenge("walk-arc-interior-equality"));
  CrosscutScopes scopes;crosscut_scopes(&scopes);FolFold connectedFold;
  fol_fold_begin(&connectedFold,require_plane_connected(topology_state));
  Symbol arc=require_walk_arc(topology_state),g=term(arc,X,Y);
  Theorem given=logic_assume(g),parts=fol_rewrite(given,topology_opened(arc,X,Y));
  Theorem result=topology_implication("arc-interior-connected",X,X,logic_and_left(parts));
  Theorem same=topology_implication("walk-arc-interior-equality",X,Y,given);
  result=fol_eq_rewrite_bounded(result,fol_predicate_congruence(same,unary(require_plane_connected(topology_state),context.Bvar0)),NULL);
  fol_fold_end(&connectedFold);crosscut_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(walk_arc_interior_closure,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("arc-interior-closure"));
  require_topology_theorem(topology_state,jordan_challenge("walk-arc-interior-equality"));
  CrosscutScopes scopes;crosscut_scopes(&scopes);FolFold fold;Symbol closure=require_plane_closure(topology_state);proof_recipes_add_constructor(closure);fol_fold_begin(&fold,closure);
  Symbol arc=require_walk_arc(topology_state),g=term(arc,X,Y),image=unary(require_curve_image(topology_state),X);
  Theorem given=logic_assume(g),parts=fol_rewrite(given,topology_opened(arc,X,Y));
  Theorem result=topology_implication("arc-interior-closure",X,X,logic_and_left(parts));
  Theorem same=topology_implication("walk-arc-interior-equality",X,Y,given);
  Theorem change=fol_object_congruence(same,unary(closure,context.Bvar0));
  result=fol_eq_rewrite_bounded(result,topology_guarded_argument(sets.Subset,change,image,true),NULL);
  result=fol_eq_rewrite_bounded(result,topology_guarded_argument(sets.Subset,logic_and_right(logic_and_right(parts)),unary(closure,unary(require_walk_interior(topology_state),Y)),false),NULL);
  fol_fold_end(&fold);crosscut_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_crosscut_interior_closure,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("grid-crosscut-arc"));
  require_topology_theorem(topology_state,jordan_challenge("walk-arc-interior-closure"));
  CrosscutScopes scopes;crosscut_scopes(&scopes);Symbol g=term(require_grid_crosscut(topology_state),X,Y);
  Theorem ex=topology_implication("grid-crosscut-arc",X,Y,logic_assume(g));Symbol f=fol_witness(get_thm(ex)->y,true);
  Theorem result=topology_implication("walk-arc-interior-closure",f,X,fol_exists_eliminate(ex));
  crosscut_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_crosscut_attachment_component,(void),()) {
  const char *deps[]={"grid-crosscut-interior-connected","grid-crosscut-interior-closure","connected-closure-component","path-component-equal","path-component-self"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  CrosscutScopes scopes;crosscut_scopes(&scopes);FolFold folds[4];
  Symbol component=require_path_component(topology_state),closure=require_plane_closure(topology_state),open=require_plane_open(topology_state),joined=require_path_joined(topology_state);
  FolOperator ops[]={{component,0,-1},{closure,0,1},{open,0,1},{joined,0,-1}};fol_operators_begin(folds,4,ops);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("grid-crosscut-attachment-component")->recipe);ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=law.x,cutData=unary(boolean.P0,Y),data=unary(boolean.P1,Y),u=unary(boolean.P0,data),points=unary(boolean.P1,data),z=unary(boolean.P0,points),a=unary(boolean.P1,points),inside=unary(require_walk_interior(topology_state),X),trace=unary(require_walk_trace(topology_state),X);
  Theorem given=logic_assume(g),cut=logic_and_left(given),tail=logic_and_right(given),opened=logic_and_left(tail);tail=logic_and_right(tail);Theorem sub=logic_and_left(tail);tail=logic_and_right(tail);Theorem zm=logic_and_left(tail);tail=logic_and_right(tail);Theorem am=logic_and_left(tail),inU=logic_and_right(tail);
  Theorem connected=topology_implication("grid-crosscut-interior-connected",X,cutData,cut),dense=topology_implication("grid-crosscut-interior-closure",X,cutData,cut);
  Theorem adherent=topology_subset_member(a,trace,unary(closure,inside),fol_align_conclusion_bounded(dense,set_subset(trace,unary(closure,inside)),NULL),fol_align_conclusion_bounded(am,set_in(a,trace),NULL));
  Theorem onSide=topology_implication("connected-closure-component",term(boolean.Pair,a,inside),u,bool_implications_conjoin(opened,bool_implications_conjoin(connected,bool_implications_conjoin(sub,bool_implications_conjoin(inU,adherent)))));
  Symbol ca=term(component,a,u),cz=term(component,z,u);
  Theorem zSide=topology_subset_member(z,inside,ca,onSide,fol_align_conclusion_bounded(zm,set_in(z,inside),NULL));
  Theorem connection=logic_and_right(fol_rewrite(zSide,topology_component_member(z,a,u)));
  Theorem equal=topology_implication("path-component-equal",term(boolean.Pair,a,z),u,connection);
  Theorem typed=logic_and_left(fol_rewrite(opened,topology_opened(open,u,u)));
  Theorem ac=topology_subset_member(a,u,require_complex_set(topology_state),typed,fol_align_conclusion_bounded(inU,set_in(a,u),NULL));
  Theorem self=topology_implication("path-component-self",a,u,bool_implications_conjoin(ac,inU));
  Theorem result=fol_eq_rewrite_bounded(self,topology_guarded_argument(sets.In,equal,a,true),NULL);
  (void)cz;fol_operators_end(folds,4);crosscut_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_crosscut_interior_nonempty,(void),()) {
  const char *deps[]={"grid-crosscut-arc","arc-interior-nonempty","walk-arc-interior-equality"};
  for(unsigned j=0;j<3;++j)require_topology_theorem(topology_state,jordan_challenge(deps[j]));
  CrosscutScopes scopes;crosscut_scopes(&scopes);Symbol g=term(require_grid_crosscut(topology_state),X,Y);
  Theorem ex=topology_implication("grid-crosscut-arc",X,Y,logic_assume(g));Symbol f=fol_witness(get_thm(ex)->y,true);Theorem given=fol_exists_eliminate(ex);
  Theorem parts=fol_rewrite(given,topology_opened(require_walk_arc(topology_state),f,X));
  Theorem result=topology_implication("arc-interior-nonempty",f,f,logic_and_left(parts));
  Theorem same=topology_implication("walk-arc-interior-equality",f,X,given);
  result=fol_eq_rewrite_bounded(result,fol_predicate_congruence(same,unary(boolean.Not,eq_value(context.Bvar0,boolean.False))),NULL);
  crosscut_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_crosscut_side,(void),()) {
  const char *deps[]={"grid-crosscut-interior-connected","grid-crosscut-interior-nonempty","grid-crosscut-interior-disjoint","grid-polygon-complement-open","connected-subset-component"};
  for(unsigned j=0;j<5;++j)require_topology_theorem(topology_state,jordan_challenge(deps[j]));
  CrosscutScopes scopes;crosscut_scopes(&scopes);FolFold more[4];
  Symbol connected=require_plane_connected(topology_state),outsideOp=require_plane_complement(topology_state),component=require_path_component(topology_state),open=require_plane_open(topology_state),ops[]={connected,outsideOp,component,open};
  for(unsigned j=0;j<4;++j){proof_recipes_add_constructor(ops[j]);fol_fold_begin(more+j,ops[j]);}
  Symbol challenge=definition_require(topology_state,&jordan_challenge("grid-crosscut-side")->recipe);ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=law.x;
  Theorem given=logic_assume(g),cut=logic_and_left(given),polygon=logic_and_right(given);
  Symbol interior=unary(require_walk_interior(topology_state),X),boundary=unary(require_polygon_trace(topology_state),unary(boolean.P0,Y)),outside=unary(outsideOp,boundary),plane=require_complex_set(topology_state);
  Theorem connection=topology_implication("grid-crosscut-interior-connected",X,Y,cut),ne=topology_implication("grid-crosscut-interior-nonempty",X,Y,cut),disjoint=topology_implication("grid-crosscut-interior-disjoint",X,Y,cut);
  Theorem opened=topology_implication("grid-polygon-complement-open",unary(boolean.P0,Y),unary(boolean.P1,Y),polygon);
  Theorem typed=logic_and_left(fol_rewrite(connection,topology_opened(connected,interior,interior)));
  Symbol z=set_subset_witness(interior,outside),h=term(boolean.And,g,set_in(z,interior));Theorem member=logic_and_right(logic_assume(h));
  Theorem valid=topology_subset_member(z,interior,plane,logic_weaken(h,typed),member),absent=set_disjoint_member(interior,boundary,z,logic_weaken(h,disjoint),member);
  Theorem inOutside=fol_rewrite_reverse(bool_implications_conjoin(valid,absent),topology_complement_member(z,boundary));
  Theorem subset=set_subset_intro(interior,outside,logic_curry(inOutside));
  Symbol p=set_nonempty_witness(interior);Theorem pm=bool_implication_transitive(ne,set_nonempty_member(interior));
  Theorem side=topology_implication("connected-subset-component",term(boolean.Pair,p,interior),outside,bool_implications_conjoin(opened,bool_implications_conjoin(connection,bool_implications_conjoin(subset,pm))));
  Theorem pOutside=topology_subset_member(p,interior,outside,subset,pm);
  Theorem result=fol_exists_intro(law.y,p,bool_implications_conjoin(pOutside,side));
  for(int j=3;j>=0;--j)fol_fold_end(more+j);
  crosscut_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_crosscut_interior_connected,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("grid-crosscut-arc"));
  require_topology_theorem(topology_state,jordan_challenge("walk-arc-interior-connected"));
  CrosscutScopes scopes;crosscut_scopes(&scopes);
  Symbol g=term(require_grid_crosscut(topology_state),X,Y);
  Theorem ex=topology_implication("grid-crosscut-arc",X,Y,logic_assume(g));
  Symbol f=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex);
  Theorem result=topology_implication("walk-arc-interior-connected",f,X,at);
  crosscut_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_crosscut_opposite_component,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("path-component-disjoint"));
  CrosscutScopes scopes;crosscut_scopes(&scopes);FolFold more[3];
  Symbol component=require_path_component(topology_state),complement=require_plane_complement(topology_state),joined=require_path_joined(topology_state),ops[]={component,complement,joined};
  for(unsigned i=0;i<3;++i)fol_fold_begin(more+i,ops[i]);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("grid-crosscut-opposite-component")->recipe);
  ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=law.x;
  Symbol data=unary(boolean.P0,Y),points=unary(boolean.P1,Y),p=unary(boolean.P0,points),q=unary(boolean.P1,points);
  Symbol wall=unary(require_polygon_trace(topology_state),unary(boolean.P0,data)),outside=unary(complement,wall),side=term(component,p,outside),other=term(component,q,outside),trace=unary(require_walk_trace(topology_state),X),interior=unary(require_walk_interior(topology_state),X),target=unary(complement,set_union2(wall,trace));
  Theorem given=logic_assume(g),cut=logic_and_left(given),rest=logic_and_right(given),included=logic_and_left(rest);
  Theorem separationRule=logic_from_truth(g,topology_truth("path-component-disjoint",points,outside));
  Theorem separated=logic_and_right(rest);
  Symbol expected=topology_application(get_thm(separationRule)->y,boolean.Impl).x;
  if(!fol_match(get_thm(separated)->y,expected))
    separated=fol_rewrite(separated,proof_diagonal_congruence(boolean.Not,topology_opened(joined,points,outside)));
  Theorem disjoint=fol_apply_bounded(separationRule,separated,NULL);
  disjoint=fol_rewrite(disjoint,set_disjoint_symmetric(side,other));
  Theorem cutParts=fol_rewrite(cut,topology_opened(require_grid_crosscut(topology_state),X,data)),meet=logic_and_right(logic_and_right(logic_and_right(cutParts)));
  Symbol z=set_subset_witness(other,target),h=term(boolean.And,g,set_in(z,other));Theorem member=logic_and_right(logic_assume(h));
  Theorem ambient=logic_and_left(fol_rewrite(member,topology_component_member(z,q,outside)));
  Theorem exterior=fol_rewrite(ambient,topology_complement_member(z,wall)),notWall=logic_and_right(exterior);
  Theorem notSide=set_disjoint_member(other,side,z,logic_weaken(h,disjoint),member);
  Symbol k=term(boolean.And,h,set_in(z,trace));Theorem onCut=logic_and_right(logic_assume(k));
  ThmBody endpointEq=topology_application(get_thm(meet)->y,equality_axioms.Eq);Symbol ends=endpointEq.y;
  Symbol l=term(boolean.And,k,set_in(z,ends));
  Theorem common=fol_eq_rewrite_bounded(logic_and_right(logic_assume(l)),topology_guarded_argument(sets.In,logic_eq_symmetry(logic_weaken(l,meet)),z,true),NULL);
  common=fol_rewrite(fol_align_conclusion_bounded(common,set_in(z,set_intersect2(trace,wall)),NULL),set_intersection_membership(z,trace,wall));
  Theorem notEnd=topology_negate_after_contradiction(logic_contradiction(logic_and_right(common),logic_weaken(l,notWall),boolean.False));
  Theorem insideDef=topology_opened(require_walk_interior(topology_state),X,X);ThmBody selection=topology_application(get_thm(insideDef)->f,require_select(topology_state));
  Theorem insideMember=topology_chain(proof_congruence(sets.In,proof_refl(z),insideDef),set_select_membership(z,selection.x,selection.y));
  insideMember=topology_chain(insideMember,proof_congruence(boolean.And,proof_refl(set_in(z,selection.x)),fol_evaluate(z,selection.y)));
  Theorem inInterior=fol_rewrite_reverse(fol_align_conclusion_bounded(bool_implications_conjoin(onCut,notEnd),get_thm(insideMember)->f,NULL),insideMember);
  Theorem inSide=topology_subset_member(z,interior,side,logic_weaken(k,included),inInterior);
  Theorem notTrace=topology_negate_after_contradiction(logic_contradiction(inSide,logic_weaken(k,notSide),boolean.False));
  Symbol atoms[]={set_in(z,wall),set_in(z,trace)},premise=term(boolean.And,unary(boolean.Not,atoms[0]),unary(boolean.Not,atoms[1]));
  Theorem denyUnion=logic_from_truth(h,boolean_tautology(term(boolean.Impl,premise,unary(boolean.Not,term(boolean.Or,atoms[0],atoms[1]))),2,atoms));
  denyUnion=fol_apply_bounded(denyUnion,bool_implications_conjoin(notWall,notTrace),NULL);
  denyUnion=fol_rewrite_reverse(denyUnion,proof_diagonal_congruence(boolean.Not,set_union2_membership(z,wall,trace)));
  Theorem inTarget=fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(exterior),denyUnion),topology_complement_member(z,set_union2(wall,trace)));
  Theorem result=set_subset_intro(other,target,logic_curry(inTarget));
  for(int i=2;i>=0;--i)fol_fold_end(more+i);
  crosscut_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_crosscut_boundary_star,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("walk-edge-set-support"));
  require_topology_theorem(topology_state,jordan_challenge("edge-star-empty"));
  CrosscutScopes scopes;crosscut_scopes(&scopes);
  FolOperator ops[]={{require_walk_edge_set(topology_state),0,1},{require_edge_star(topology_state),0,-1}};
  FolFold folds[2];fol_operators_begin(folds,2,ops);
  Symbol c=definition_require(topology_state,&jordan_challenge("grid-crosscut-boundary-star")->recipe);
  ThmBody law=topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
  Symbol g=law.x,data=unary(boolean.P0,Y),v=unary(boolean.P1,Y),w=unary(boolean.P0,data),trace=unary(require_walk_trace(topology_state),X),boundary=unary(require_polygon_trace(topology_state),w),es=unary(require_walk_edge_set(topology_state),X),support=set_bigunion(es),start=unary(require_walk_start(topology_state),X),singleton=set_singleton(start),united=set_union2(singleton,support);
  Theorem given=logic_assume(g),cut=logic_and_left(given),atBoundary=logic_and_left(logic_and_right(given)),away=logic_and_right(logic_and_right(given));
  Theorem parts=fol_rewrite(cut,topology_opened(require_grid_crosscut(topology_state),X,data));
  Theorem meet=logic_and_right(logic_and_right(logic_and_right(parts)));
  Symbol h=term(boolean.And,g,set_in(v,support));
  Theorem member=fol_rewrite_reverse(logic_or_intro(logic_and_right(logic_assume(h)),set_in(v,singleton),true),set_union2_membership(v,singleton,support));
  Theorem same=logic_from_truth(h,topology_truth("walk-edge-set-support",X,X));
  same=fol_align_conclusion_bounded(same,eq_value(trace,united),NULL);
  member=fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,logic_eq_symmetry(same),v,true),NULL);
  member=fol_rewrite_reverse(bool_implications_conjoin(member,logic_weaken(h,atBoundary)),set_intersection_membership(v,trace,boundary));
  member=fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,logic_weaken(h,meet),v,true),NULL);
  Theorem absent=fol_align_conclusion_bounded(logic_weaken(h,away),unary(boolean.Not,get_thm(member)->y),NULL);
  absent=topology_negate_after_contradiction(logic_contradiction(member,absent,boolean.False));
  Theorem result=topology_implication("edge-star-empty",es,v,absent);
  fol_operators_end(folds,2);crosscut_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(polygon_crosscut_star_transfer,(void),()) {
  const char *deps[]={"polygon-edge-degree-two","polygon-edge-set-support","edge-star-support","grid-crosscut-boundary-star","grid-edge-degree-two-away"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  CrosscutScopes scopes;crosscut_scopes(&scopes);
  FolOperator ops[]={{require_polygon_edge_set(topology_state),0,1},{require_walk_edge_set(topology_state),0,1},{require_edge_star(topology_state),0,-1},{require_grid_edge_degree_two(topology_state),0,-1},{require_grid_polygon(topology_state),0,-1},{require_grid_vertex(topology_state),0,-1}};
  FolFold folds[6];fol_operators_begin(folds,6,ops);
  Symbol c=definition_require(topology_state,&jordan_challenge("polygon-crosscut-star-transfer")->recipe);ThmBody law=topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
  Symbol g=law.x,w=boolean.P0,j=boolean.P1,grid=unary(boolean.P0,Y),p=unary(boolean.P0,unary(boolean.P1,Y)),v=unary(boolean.P1,unary(boolean.P1,Y)),ew=unary(ops[0].operation,w),ej=unary(ops[0].operation,j),ep=unary(ops[1].operation,p);
  Theorem given=logic_assume(g),polygons=logic_and_left(given),rest=logic_and_right(given),cut=logic_and_left(rest);rest=logic_and_right(rest);Theorem inclusion=logic_and_left(rest);rest=logic_and_right(rest);Theorem vertex=logic_and_left(rest);rest=logic_and_right(rest);Theorem atW=logic_and_left(rest);rest=logic_and_right(rest);Theorem atJ=logic_and_left(rest),away=logic_and_right(rest);
  Theorem degrees[2];degrees[0]=topology_implication("polygon-edge-degree-two",w,grid,logic_and_left(polygons));degrees[1]=topology_implication("polygon-edge-degree-two",j,grid,logic_and_right(polygons));
  Theorem support=topology_implication("polygon-edge-set-support",j,grid,logic_and_right(polygons));
  Theorem member=fol_eq_rewrite_bounded(atJ,topology_guarded_argument(sets.In,logic_eq_symmetry(support),v,true),NULL);
  Theorem nonempty=fol_eq_rewrite_bounded(member,logic_from_truth(g,topology_truth("edge-star-support",ej,v)),NULL);
  Theorem empty=topology_implication("grid-crosscut-boundary-star",p,term(boolean.Pair,term(boolean.Pair,w,grid),v),bool_implications_conjoin(cut,bool_implications_conjoin(atW,away)));
  Symbol present=set_in(v,set_bigunion(ep)),h=term(boolean.And,g,present);
  Theorem contradict=fol_eq_rewrite_bounded(logic_and_right(logic_assume(h)),logic_from_truth(h,topology_truth("edge-star-support",ep,v)),NULL);
  empty=fol_align_conclusion_bounded(logic_weaken(h,empty),topology_application(get_thm(contradict)->y,boolean.Not).x,NULL);
  Theorem absent=topology_negate_after_contradiction(logic_contradiction(empty,contradict,boolean.False));
  Theorem premise=bool_implications_conjoin(inclusion,bool_implications_conjoin(degrees[1],bool_implications_conjoin(degrees[0],bool_implications_conjoin(vertex,bool_implications_conjoin(nonempty,absent)))));
  Theorem result=topology_implication("grid-edge-degree-two-away",term(boolean.Pair,ej,term(boolean.Pair,ew,ep)),term(boolean.Pair,grid,v),premise);
  fol_operators_end(folds,6);crosscut_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(polygon_crosscut_edge_containment,(void),()) {
  const char *deps[]={"polygon-edge-family","walk-edge-family","grid-edge-family-union","polygon-edge-set-support","nontrivial-walk-edge-set-support","walk-distinct-endpoints-nonzero","grid-edge-support-reflection"};
  for(unsigned i=0;i<7;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  CrosscutScopes scopes;crosscut_scopes(&scopes);
  FolOperator ops[]={{require_polygon_edge_set(topology_state),0,1},{require_walk_edge_set(topology_state),0,1},{require_grid_edge_family(topology_state),0,-1},{require_grid_polygon(topology_state),0,-1},{require_rectilinear_walk(topology_state),0,1}};
  FolFold folds[5];fol_operators_begin(folds,5,ops);
  Symbol c=definition_require(topology_state,&jordan_challenge("polygon-crosscut-edge-containment")->recipe);
  ThmBody law=topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
  Symbol g=law.x,w=boolean.P0,j=boolean.P1,grid=unary(boolean.P0,Y),p=unary(boolean.P1,Y),ew=unary(ops[0].operation,w),ej=unary(ops[0].operation,j),ep=unary(ops[1].operation,p),united=set_union2(ew,ep);
  Theorem given=logic_assume(g),polygons=logic_and_left(given),rest=logic_and_right(given),cut=logic_and_left(rest),included=logic_and_right(rest);
  Theorem pw=logic_and_left(polygons),pj=logic_and_right(polygons);
  Theorem parts=fol_rewrite(cut,topology_opened(require_grid_crosscut(topology_state),p,term(boolean.Pair,w,grid))),simple=logic_and_left(parts);rest=logic_and_right(parts);
  Theorem edges=logic_and_left(rest),neq=logic_and_left(logic_and_right(rest));
  Theorem valid=logic_and_left(fol_rewrite(simple,topology_opened(require_vertex_simple_walk(topology_state),p,p))),natural=logic_and_left(fol_rewrite(valid,topology_opened(ops[4].operation,p,p)));
  Theorem nonzero=topology_implication("walk-distinct-endpoints-nonzero",p,p,neq);
  Theorem pSupport=topology_implication("nontrivial-walk-edge-set-support",p,p,bool_implications_conjoin(valid,nonzero));
  Theorem pFamily=topology_implication("walk-edge-family",p,grid,bool_implications_conjoin(natural,edges));
  Theorem wFamily=topology_implication("polygon-edge-family",w,grid,pw),jFamily=topology_implication("polygon-edge-family",j,grid,pj);
  Theorem unionFamily=topology_implication("grid-edge-family-union",term(boolean.Pair,ew,ep),grid,bool_implications_conjoin(wFamily,pFamily));
  Theorem wSupport=topology_implication("polygon-edge-set-support",w,grid,pw),jSupport=topology_implication("polygon-edge-set-support",j,grid,pj);
  Theorem same=topology_exact_under(g,set_bigunion_union(ew,ep));
  same=topology_equal_chain(same,topology_guarded_argument(sets.Union2,wSupport,set_bigunion(ep),false));
  same=topology_equal_chain(same,topology_guarded_argument(sets.Union2,pSupport,unary(require_polygon_trace(topology_state),w),true));
  included=fol_eq_rewrite_bounded(included,topology_guarded_argument(sets.Subset,logic_eq_symmetry(jSupport),topology_application(get_thm(included)->y,sets.Subset).y,false),NULL);
  included=fol_eq_rewrite_bounded(included,topology_guarded_argument(sets.Subset,logic_eq_symmetry(same),set_bigunion(ej),true),NULL);
  Theorem result=topology_implication("grid-edge-support-reflection",term(boolean.Pair,ej,united),grid,bool_implications_conjoin(bool_implications_conjoin(jFamily,unionFamily),included));
  fol_operators_end(folds,5);crosscut_end(&scopes);return result;
}
TopologyDerivation topology_crosscut_derivation(const char *name) {
  if(!strcmp(name,"polygon-crosscut-edge-containment"))return polygon_crosscut_edge_containment;
  if(!strcmp(name,"polygon-crosscut-star-transfer"))return polygon_crosscut_star_transfer;
  if(!strcmp(name,"grid-crosscut-boundary-star"))return grid_crosscut_boundary_star;
  if(!strcmp(name,"grid-crosscut-opposite-component"))return grid_crosscut_opposite_component;
  if(!strcmp(name,"grid-crosscut-attachment-component"))return grid_crosscut_attachment_component;
  if(!strcmp(name,"walk-arc-interior-closure"))return walk_arc_interior_closure;
  if(!strcmp(name,"grid-crosscut-interior-closure"))return grid_crosscut_interior_closure;
  if(!strcmp(name,"walk-arc-interior-equality"))return walk_arc_interior_equality;
  if(!strcmp(name,"grid-crosscut-interior-nonempty"))return grid_crosscut_interior_nonempty;
  if(!strcmp(name,"grid-crosscut-side"))return grid_crosscut_side;
  if(!strcmp(name,"walk-arc-interior-connected"))return walk_arc_interior_connected;
  if(!strcmp(name,"grid-crosscut-interior-connected"))return grid_crosscut_interior_connected;
  if(!strcmp(name,"grid-crosscut-arc"))return grid_crosscut_arc;
  if(!strcmp(name,"grid-crosscut-interior-disjoint"))return grid_crosscut_interior_disjoint;
  return NULL;
}
