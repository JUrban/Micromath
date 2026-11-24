#include "internal.h"
/* The boundary argument is independent of grids.  It is reused for each
 * closed cell, and exterior monotonicity then handles unions of cells. */
static Theorem br_member(Symbol p,Symbol inside,Symbol enclosure,Symbol obstacle,Theorem boundary,Theorem inK,Theorem offS) {
  Symbol g=get_thm(inK)->x,bad=term(boolean.And,g,unary(boolean.Not,set_in(p,inside)));
  Theorem inBoundary=fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(bad,inK),logic_and_right(logic_assume(bad))),set_difference_membership(p,enclosure,inside));
  Theorem on=topology_subset_member(p,set_difference(enclosure,inside),obstacle,logic_weaken(bad,boundary),inBoundary);
  Theorem notNot=topology_negate_after_contradiction(logic_contradiction(on,logic_weaken(bad,offS),boolean.False));
  return fol_rewrite(notNot,proof_equation_symm(proof_instantiate(boolean.involution,set_in(p,inside),Y)));
}
static Theorem bounded_region_barrier(void) {
  const char *deps[]={"path-component-connected","path-component-subset","path-component-self","open-relative","relative-open-restrict","bounded-subset","connected-subset-component"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold base[12],folds[8];topology_uniform_scopes(base);
  FolOperator ops[]={{require_plane_open(topology_state),0,1},{require_plane_closed(topology_state),0,1},{require_plane_bounded(topology_state),0,1},{require_plane_complement(topology_state),0,1},{require_path_component(topology_state),0,2},{require_plane_connected(topology_state),0,1},{require_plane_open_in(topology_state),0,2},{require_intersection(topology_state),0,2}};fol_operators_begin(folds,8,ops);
  Symbol c=definition_require(topology_state,&jordan_challenge("bounded-region-barrier")->recipe);ThmBody law=topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
  Symbol g=law.x,I=boolean.P0,K=boolean.P1,S=unary(boolean.P0,Y),p=unary(boolean.P1,Y),comp=require_plane_complement(topology_state),outside=unary(comp,S),ext=unary(comp,K),ambient=set_union2(I,ext),cc=term(require_path_component(topology_state),p,outside);
  Theorem given=logic_assume(g),op=logic_and_left(given),rest=logic_and_right(given),closed=logic_and_left(rest);rest=logic_and_right(rest);Theorem bounded=logic_and_left(rest);rest=logic_and_right(rest);Theorem contained=logic_and_left(rest);rest=logic_and_right(rest);Theorem boundary=logic_and_left(rest),pm=logic_and_right(rest);
  contained=topology_matched(contained,set_subset(I,K));bounded=topology_matched(bounded,unary(require_plane_bounded(topology_state),K));
  Symbol h=term(boolean.And,g,set_in(p,outside));Theorem po=logic_and_right(logic_assume(h)),parts=fol_rewrite(po,topology_complement_member(p,S)),pc=logic_and_left(parts),off=logic_and_right(parts),pi=br_member(p,I,K,S,logic_weaken(h,boundary),logic_weaken(h,pm),off);
  Symbol z=set_subset_witness(outside,ambient),local=term(boolean.And,h,set_in(z,outside));Theorem zo=fol_rewrite(logic_and_right(logic_assume(local)),topology_complement_member(z,S));
  Symbol test=set_in(z,K),yes=term(boolean.And,local,test),no=term(boolean.And,local,unary(boolean.Not,test));Theorem branches[2];
  branches[0]=logic_or_intro(br_member(z,I,K,S,logic_weaken(yes,boundary),logic_and_right(logic_assume(yes)),logic_weaken(yes,logic_and_right(zo))),set_in(z,ext),false);
  branches[1]=logic_or_intro(fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(no,logic_and_left(zo)),logic_and_right(logic_assume(no))),topology_complement_member(z,K)),set_in(z,I),true);
  Theorem inUnion=logic_or_cases(logic_from_truth(local,proof_symm(bool_or_complement(test))),branches[0],branches[1]);
  Theorem cover=set_subset_intro(outside,ambient,logic_curry(fol_rewrite_reverse(inUnion,set_union2_membership(z,I,ext))));
  Theorem typed=topology_opened(comp,S,S);ThmBody sel=topology_application(get_thm(typed)->f,require_select(topology_state));
  typed=logic_from_truth(h,topology_chain(proof_equation(set_select_subset(sel.x,sel.y)),proof_congruence(sets.Subset,proof_symm(typed),proof_refl(require_complex_set(topology_state)))));
  Theorem conn=topology_implication("path-component-connected",p,outside,typed),self=topology_implication("path-component-self",p,outside,bool_implications_conjoin(pc,po));
  Theorem ccSub=topology_subset_chain(cc,outside,ambient,logic_from_truth(h,topology_truth("path-component-subset",p,outside)),cover);
  Theorem opens[2]={logic_weaken(h,op),logic_and_right(fol_rewrite(logic_weaken(h,closed),topology_opened(require_plane_closed(topology_state),K,K)))},relative[2];Symbol sides[]={I,ext};
  for(unsigned k=0;k<2;++k){
    z=set_subset_witness(sides[k],ambient);local=term(boolean.And,h,set_in(z,sides[k]));
    Theorem membership=logic_or_intro(logic_and_right(logic_assume(local)),set_in(z,sides[1-k]),k!=0);
    Theorem sub=set_subset_intro(sides[k],ambient,logic_curry(fol_rewrite_reverse(membership,set_union2_membership(z,I,ext))));
    relative[k]=topology_implication("open-relative",sides[k],ambient,bool_implications_conjoin(opens[k],sub));
  }
  Theorem disjointDef=set_disjoint_definition(I,ext);Symbol all=get_thm(disjointDef)->f;z=fol_witness(all,false);local=term(boolean.And,h,set_in(z,I));Symbol bad=term(boolean.And,local,set_in(z,ext));
  Theorem inK=topology_subset_member(z,I,K,logic_weaken(bad,contained),logic_weaken(bad,logic_and_right(logic_assume(local)))),notK=logic_and_right(fol_rewrite(logic_and_right(logic_assume(bad)),topology_complement_member(z,K)));
  Theorem notExt=topology_negate_after_contradiction(logic_contradiction(inK,notK,boolean.False));
  Theorem disjoint=fol_rewrite_reverse(fol_all_intro(all,logic_curry(notExt)),disjointDef);
  Theorem separation=bool_implications_conjoin(bool_implications_conjoin(relative[0],relative[1]),bool_implications_conjoin(disjoint,logic_from_truth(h,proof_equation(eq_reflexive(ambient)))));
  Theorem subI=topology_connected_subset_side(p,cc,ambient,I,ext,conn,ccSub,self,pi,separation),subK=topology_subset_chain(cc,I,K,subI,logic_weaken(h,contained));
  Theorem bound=topology_implication("bounded-subset",K,cc,bool_implications_conjoin(logic_weaken(h,bounded),subK));
  Theorem result=logic_curry(bound);Symbol atoms[]={set_in(p,outside),unary(require_plane_bounded(topology_state),cc)};result=fol_rewrite(result,boolean_equation(get_thm(result)->y,law.y,2,atoms));
  fol_operators_end(folds,8);topology_uniform_end(base);return result;
}
static Theorem exterior_antitone(void) {
  const char *deps[]={"plane-complement-antitone","path-component-monotone","bounded-subset"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[3];FolOperator ops[]={{require_plane_complement(topology_state),0,1},{require_path_component(topology_state),0,2},{require_plane_bounded(topology_state),0,1}};fol_operators_begin(folds,3,ops);
  Symbol a=boolean.P0,b=boolean.P1,comp=require_plane_complement(topology_state),bounded=require_plane_bounded(topology_state),ca=unary(comp,a),cb=unary(comp,b),pa=term(require_path_component(topology_state),Y,ca),pb=term(require_path_component(topology_state),Y,cb);
  Symbol g=set_subset(a,b),outside=term(boolean.And,set_in(Y,cb),unary(boolean.Not,unary(bounded,pb))),h=term(boolean.And,g,outside);
  Theorem antitone=topology_implication("plane-complement-antitone",a,b,logic_assume(g)),given=logic_and_right(logic_assume(h)),pm=topology_subset_member(Y,cb,ca,logic_weaken(h,antitone),logic_and_left(given));
  Theorem sub=topology_implication("path-component-monotone",term(boolean.Pair,cb,ca),Y,logic_weaken(h,antitone));Symbol bad=term(boolean.And,h,unary(bounded,pa));
  Theorem bound=topology_implication("bounded-subset",pa,pb,bool_implications_conjoin(logic_and_right(logic_assume(bad)),logic_weaken(bad,sub))),absent=topology_negate_after_contradiction(logic_contradiction(bound,logic_weaken(bad,logic_and_right(given)),boolean.False));
  Theorem result=logic_curry(bool_implications_conjoin(pm,absent));fol_operators_end(folds,3);return result;
}
static Theorem rectangle_enclosed_exterior(void) {
  const char *deps[]={"closed-rectangle-closed","rectangle-exterior-connected","rectangle-exterior-unbounded","open-connected-path-connected","path-connected-subset-component","plane-complement-antitone","bounded-subset"};for(unsigned i=0;i<7;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[6];FolOperator ops[]={{require_closed_rectangle(topology_state),0,2},{require_rectangle_exterior(topology_state),0,2},{require_plane_complement(topology_state),0,1},{require_path_component(topology_state),0,2},{require_plane_bounded(topology_state),0,1},{require_plane_closed(topology_state),0,1}};fol_operators_begin(folds,6,ops);
  Symbol c=definition_require(topology_state,&jordan_challenge("rectangle-enclosed-exterior")->recipe);ThmBody law=topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);Symbol g=law.x,box=term(require_closed_rectangle(topology_state),boolean.P0,boolean.P1),ext=term(require_rectangle_exterior(topology_state),boolean.P0,boolean.P1),S=unary(boolean.P0,Y),p=unary(boolean.P1,Y),outside=unary(require_plane_complement(topology_state),S),cc=term(require_path_component(topology_state),p,outside),bounded=require_plane_bounded(topology_state);
  Theorem given=logic_assume(g),extAlias=topology_opened(require_rectangle_exterior(topology_state),boolean.P0,boolean.P1),sub=topology_implication("plane-complement-antitone",S,box,logic_and_left(given));sub=fol_rewrite_reverse(sub,proof_congruence(sets.Subset,extAlias,proof_refl(outside)));
  Theorem closed=logic_from_truth(g,topology_truth("closed-rectangle-closed",boolean.P0,boolean.P1)),open=logic_and_right(fol_rewrite(closed,topology_opened(require_plane_closed(topology_state),box,box)));open=fol_rewrite_reverse(open,proof_diagonal_congruence(require_plane_open(topology_state),extAlias));
  Theorem connected=logic_from_truth(g,topology_truth("rectangle-exterior-connected",boolean.P0,boolean.P1)),paths=topology_implication("open-connected-path-connected",ext,ext,bool_implications_conjoin(open,connected)),contained=topology_implication("path-connected-subset-component",term(boolean.Pair,p,ext),outside,bool_implications_conjoin(paths,bool_implications_conjoin(sub,logic_and_right(given)))),point=topology_subset_member(p,ext,outside,sub,logic_and_right(given));
  Symbol bad=term(boolean.And,g,unary(bounded,cc));Theorem impossible=topology_implication("bounded-subset",cc,ext,bool_implications_conjoin(logic_and_right(logic_assume(bad)),logic_weaken(bad,contained))),unbounded=logic_from_truth(bad,topology_truth("rectangle-exterior-unbounded",boolean.P0,boolean.P1)),no=topology_negate_after_contradiction(logic_contradiction(impossible,unbounded,boolean.False));
  Theorem result=bool_implications_conjoin(point,no);fol_operators_end(folds,6);return result;
}
TopologyDerivation topology_bounded_region_derivation(const char *name) {
  if(!strcmp(name,"rectangle-enclosed-exterior"))return rectangle_enclosed_exterior;
  if(!strcmp(name,"bounded-region-barrier"))return bounded_region_barrier;
  if(!strcmp(name,"exterior-antitone"))return exterior_antitone;
  return NULL;
}
