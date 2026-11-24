#include "prover/topology/internal.h"

/* Crossing indicators written as endpoint differences.  This interface keeps
 * half-open endpoint conventions explicit for subsequent vertex cancellation. */
static Theorem ray_crossing_height_form(void) {
  FolFold folds[12];topology_uniform_scopes(folds);
  Symbol cross=require_ray_crossing(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),le=require_real_le(topology_state),lt=require_real_less(topology_state),xor=require_xor(topology_state),height=unary(im,Y),ends[]={unary(im,boolean.P0),unary(im,boolean.P1)},indicators[]={term(le,ends[0],height),term(le,ends[1],height)};
  Theorem spans[2];for(unsigned k=0;k<2;++k)spans[k]=proof_congruence(boolean.And,proof_refl(indicators[k]),topology_opened(lt,height,ends[1-k]));
  Theorem shape=proof_congruence(boolean.Or,spans[0],spans[1]);shape=topology_chain(shape,boolean_equation(get_thm(shape)->f,term(xor,indicators[0],indicators[1]),2,indicators));
  Symbol vertical=eq_value(unary(re,boolean.P0),unary(re,boolean.P1)),side=term(lt,unary(re,Y),unary(re,boolean.P0));
  shape=proof_congruence(boolean.And,proof_refl(vertical),proof_congruence(boolean.And,proof_refl(side),shape));
  Theorem def=topology_opened(cross,X,Y);def=topology_chain(def,fol_equal(get_thm(def)->f,get_thm(shape)->out));Theorem result=eq_introduce(topology_chain(def,shape));
  topology_uniform_end(folds);return result;
}
static Theorem ray_crossing_height_invariant(void) {
  require_topology_theorem(topology_state,jordan_challenge("ray-crossing-height-form"));
  FolFold folds[12],named[2];topology_uniform_scopes(folds);
  Symbol ops[]={require_ray_crossing(topology_state),require_xor(topology_state)};for(unsigned k=0;k<2;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol cross=require_ray_crossing(topology_state),re=require_complex_real_part(topology_state),lt=require_real_less(topology_state),xor=require_xor(topology_state),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),challenge=definition_require(topology_state,&jordan_challenge("ray-crossing-height-invariant")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),levels=logic_and_right(given),side=topology_guarded_argument(lt,logic_and_left(given),unary(re,boolean.P0),false),changed=logic_eq_congruence(xor,logic_and_left(levels),logic_and_right(levels));
  Symbol vertical=eq_value(unary(re,boolean.P0),unary(re,boolean.P1));changed=logic_eq_congruence(boolean.And,topology_exact_under(g,proof_refl(vertical)),logic_eq_congruence(boolean.And,side,changed));
  Theorem left=topology_exact_truth(topology_truth("ray-crossing-height-form",X,a)),right=topology_exact_truth(topology_truth("ray-crossing-height-form",X,b));
  Theorem result=topology_equal_chain(topology_exact_under(g,left),topology_equal_chain(changed,topology_exact_under(g,proof_symm(right))));
  (void)cross;fol_fold_end(named+1);fol_fold_end(named);topology_uniform_end(folds);return result;
}
static Theorem polygon_crossings_invariant(void) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-crossings-membership"));
  FolFold folds[12],named[3];topology_uniform_scopes(folds);
  Symbol cross=require_ray_crossing(topology_state),indexed=require_polygon_edge(topology_state),crossings=require_polygon_crossings(topology_state),ops[]={cross,indexed,crossings};for(unsigned k=0;k<3;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),points[]={a,b},setsAt[]={term(crossings,X,a),term(crossings,X,b)},challenge=definition_require(topology_state,&jordan_challenge("polygon-crossings-invariant")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;Theorem subsets[2];
  for(unsigned k=0;k<2;++k){
    Symbol j=set_subset_witness(setsAt[k],setsAt[1-k]),h=term(boolean.And,g,set_in(j,setsAt[k]));
    Theorem from=topology_exact_truth(topology_truth("polygon-crossings-membership",X,term(boolean.Pair,j,points[k]))),to=topology_exact_truth(topology_truth("polygon-crossings-membership",X,term(boolean.Pair,j,points[1-k])));
    Theorem parts=logic_rewrite(topology_matched(logic_and_right(logic_assume(h)),get_thm(from)->out),from),bound=logic_and_left(parts),equal=fol_all_eliminate(logic_and_left(logic_assume(h)),j);
    equal=logic_apply(equal,topology_matched(bound,topology_application(get_thm(equal)->y,boolean.Impl).x));if(k)equal=logic_eq_symmetry(equal);
    Theorem ray=logic_eq_rewrite(topology_matched(logic_and_right(parts),topology_application(get_thm(equal)->y,equality_axioms.Eq).x),equal);
    Theorem member=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(bound,ray),get_thm(to)->f),to);
    subsets[k]=set_subset_intro(setsAt[k],setsAt[1-k],logic_curry(topology_matched(member,set_in(j,setsAt[1-k]))));
  }
  Theorem result=logic_rewrite(bool_implications_conjoin(subsets[0],subsets[1]),set_extensionality(setsAt[0],setsAt[1]));
  for(int k=2;k>=0;--k)fol_fold_end(named+k);
  topology_uniform_end(folds);return result;
}

/* The changed threshold region is precisely (oldHeight,newHeight]. */
static Theorem real_threshold_gap(void) {
  require_real_theorem(topology_state,real_challenge("real-le-transitive"));
  FolFold folds[12];topology_uniform_scopes(folds);
  Symbol le=require_real_le(topology_state),lt=require_real_less(topology_state),a=boolean.P0,b=boolean.P1,p=term(le,Y,a),q=term(le,Y,b),g=term(boolean.And,term(le,a,b),unary(boolean.Not,term(boolean.And,term(lt,a,Y),q))),h=term(boolean.And,g,p),k=term(boolean.And,g,q);
  Theorem forward=logic_curry(topology_transitive(Y,a,b,logic_and_right(logic_assume(h)),logic_and_left(logic_and_left(logic_assume(h)))));
  Theorem absent=logic_and_right(logic_and_left(logic_assume(k))),shape=proof_diagonal_congruence(boolean.Not,proof_congruence(boolean.And,topology_opened(lt,a,Y),proof_refl(q)));absent=logic_rewrite(absent,shape);
  Symbol atoms[]={p,q},premise=term(boolean.And,get_thm(absent)->y,q);
  Theorem law=boolean_tautology(term(boolean.Impl,premise,p),2,atoms),backward=logic_apply(logic_from_truth(k,law),bool_implications_conjoin(absent,logic_and_right(logic_assume(k))));
  Theorem result=logic_equivalence(forward,logic_curry(backward));topology_uniform_end(folds);return result;
}
static Theorem ray_crossing_vertical_gap(void) {
  require_topology_theorem(topology_state,jordan_challenge("real-threshold-gap"));require_topology_theorem(topology_state,jordan_challenge("ray-crossing-height-invariant"));
  FolFold folds[12],named;topology_uniform_scopes(folds);Symbol cross=require_ray_crossing(topology_state);proof_recipes_add_constructor(cross);fol_fold_begin(&named,cross);
  Symbol im=require_complex_imag_part(topology_state),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),lo=unary(im,a),hi=unary(im,b),challenge=definition_require(topology_state,&jordan_challenge("ray-crossing-vertical-gap")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),rest=logic_and_right(given),order=logic_and_left(rest),gaps=logic_and_right(rest),equal[2];
  for(unsigned k=0;k<2;++k)equal[k]=topology_implication("real-threshold-gap",term(boolean.Pair,lo,hi),unary(im,k?boolean.P1:boolean.P0),bool_implications_conjoin(order,k?logic_and_right(gaps):logic_and_left(gaps)));
  Theorem result=topology_implication("ray-crossing-height-invariant",X,Y,bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(equal[0],equal[1])));
  fol_fold_end(&named);topology_uniform_end(folds);return result;
}
static Theorem polygon_crossings_vertical_gap(void) {
  require_topology_theorem(topology_state,jordan_challenge("ray-crossing-vertical-gap"));require_topology_theorem(topology_state,jordan_challenge("polygon-crossings-invariant"));
  FolFold folds[12],named[5];topology_uniform_scopes(folds);Symbol cross=require_ray_crossing(topology_state),edge=require_polygon_edge(topology_state),crossings=require_polygon_crossings(topology_state),ops[]={cross,edge,crossings,require_complex_real_part(topology_state),require_complex_imag_part(topology_state)};for(unsigned k=0;k<5;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol challenge=definition_require(topology_state,&jordan_challenge("polygon-crossings-vertical-gap")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;Theorem given=logic_assume(g),rest=logic_and_right(given),every=logic_and_right(rest);
  Theorem rule=topology_truth("polygon-crossings-invariant",X,Y);ThmBody arrow=topology_application(get_thm(rule)->f,boolean.Impl);Symbol all=arrow.x,j=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(j,fol_body(all,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem gaps=fol_all_eliminate(logic_weaken(h,every),j);gaps=logic_apply(gaps,topology_matched(logic_and_right(logic_assume(h)),topology_application(get_thm(gaps)->y,boolean.Impl).x));
  Theorem equal=topology_implication("ray-crossing-vertical-gap",term(edge,X,j),Y,bool_implications_conjoin(logic_weaken(h,logic_and_left(given)),bool_implications_conjoin(logic_weaken(h,logic_and_left(rest)),gaps)));
  Theorem allEqual=fol_all_intro(all,logic_curry(topology_matched(equal,at.y))),result=logic_apply(logic_from_truth(g,rule),allEqual);
  for(int k=4;k>=0;--k)fol_fold_end(named+k);
  topology_uniform_end(folds);return result;
}
static Theorem polygon_parity_vertical_gap(void) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-crossings-vertical-gap"));
  Symbol parity=require_polygon_parity(topology_state),setParity=require_set_parity(topology_state),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y);
  Theorem law=topology_truth("polygon-crossings-vertical-gap",X,Y);ThmBody arrow=topology_application(get_thm(law)->f,boolean.Impl);Theorem equal=proof_as_application(law,boolean.Impl,arrow.x,arrow.y);
  FolFold fold;fol_fold_begin(&fold,setParity);Theorem result=fol_object_congruence(equal,unary(setParity,context.Bvar0));
  Theorem left=topology_opened(parity,X,a),right=topology_opened(parity,X,b);ThmBody sides=topology_application(get_thm(result)->y,equality_axioms.Eq);left=topology_chain(left,fol_equal(get_thm(left)->f,sides.x));right=topology_chain(right,fol_equal(get_thm(right)->f,sides.y));
  result=topology_equal_chain(topology_exact_under(arrow.x,left),topology_equal_chain(result,topology_exact_under(arrow.x,proof_symm(right))));fol_fold_end(&fold);return result;
}

/* Identify the changed indices once, before applying cardinal parity. */
static Theorem polygon_crossings_two_changes(void) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-crossings-membership"));require_cardinal_theorem(topology_state,cardinal_challenge("symmetric-difference-membership"));
  FolFold folds[12],named[5];topology_uniform_scopes(folds);Symbol cross=require_ray_crossing(topology_state),edge=require_polygon_edge(topology_state),crossings=require_polygon_crossings(topology_state),sym=require_symmetric_difference(topology_state),next=require_natural_successor(topology_state),xor=require_xor(topology_state),ops[]={cross,edge,crossings,sym,next};for(unsigned k=0;k<5;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol indices=unary(boolean.P0,Y),points=unary(boolean.P1,Y),i=unary(boolean.P0,indices),j=unary(boolean.P1,indices),a=unary(boolean.P0,points),b=unary(boolean.P1,points),ca=term(crossings,X,a),cb=term(crossings,X,b),difference=term(sym,ca,cb),pair=set_upair(i,j),domain=unary(next,topology_walk_count(X)),challenge=definition_require(topology_state,&jordan_challenge("polygon-crossings-two-changes")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),every=logic_and_right(logic_and_right(given)),law=set_upair_subset(i,j,domain),bounds=bool_implication_transitive(topology_matched(logic_and_left(given),get_thm(law)->x),law),subsets[2];Symbol sources[]={difference,pair};
  for(unsigned side=0;side<2;++side){
    Symbol z=set_subset_witness(sources[side],sources[1-side]),h=term(boolean.And,g,set_in(z,sources[side])),indexed=term(edge,X,z),atoms[]={set_in(z,domain),term(cross,indexed,a),term(cross,indexed,b)};
    Theorem member=logic_and_right(logic_assume(h)),shape=topology_exact_truth(topology_cardinal_truth("symmetric-difference-membership",term(boolean.Pair,ca,cb),z));
    Theorem ma=topology_exact_truth(topology_truth("polygon-crossings-membership",X,term(boolean.Pair,z,a))),mb=topology_exact_truth(topology_truth("polygon-crossings-membership",X,term(boolean.Pair,z,b)));
    shape=topology_chain(shape,proof_congruence(xor,ma,mb));Symbol before=term(xor,term(boolean.And,atoms[0],atoms[1]),term(boolean.And,atoms[0],atoms[2])),after=term(boolean.And,atoms[0],term(xor,atoms[1],atoms[2]));
    shape=topology_chain(shape,fol_equal(get_thm(shape)->f,before));shape=topology_chain(shape,boolean_equation(before,after,3,atoms));
    Theorem bound,ray;if(side)bound=topology_subset_member(z,pair,domain,logic_weaken(h,bounds),member);else{Theorem parts=logic_rewrite(topology_matched(member,get_thm(shape)->out),shape);bound=logic_and_left(parts);ray=logic_and_right(parts);}
    Theorem changed=fol_all_eliminate(logic_weaken(h,every),z);changed=logic_apply(changed,topology_matched(bound,topology_application(get_thm(changed)->y,boolean.Impl).x));
    if(side){ray=logic_eq_rewrite(topology_matched(member,topology_application(get_thm(changed)->y,equality_axioms.Eq).y),logic_eq_symmetry(changed));member=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(bound,ray),get_thm(shape)->f),shape);}
    else member=logic_eq_rewrite(topology_matched(ray,topology_application(get_thm(changed)->y,equality_axioms.Eq).x),changed);
    subsets[side]=set_subset_intro(sources[side],sources[1-side],logic_curry(topology_matched(member,set_in(z,sources[1-side]))));
  }
  Theorem result=logic_rewrite(bool_implications_conjoin(subsets[0],subsets[1]),set_extensionality(difference,pair));for(int k=4;k>=0;--k)fol_fold_end(named+k);
  topology_uniform_end(folds);return result;
}
static Theorem polygon_parity_two_changes(void) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-crossings-two-changes"));require_topology_theorem(topology_state,jordan_challenge("polygon-crossings-finite"));require_cardinal_theorem(topology_state,cardinal_challenge("set-parity-distinct-pair"));require_cardinal_theorem(topology_state,cardinal_challenge("finite-parity-equality"));
  FolFold folds[12],named[5];topology_uniform_scopes(folds);Symbol crossings=require_polygon_crossings(topology_state),sym=require_symmetric_difference(topology_state),sp=require_set_parity(topology_state),parity=require_polygon_parity(topology_state),xor=require_xor(topology_state),ops[]={crossings,sym,sp,parity,xor};for(unsigned k=0;k<5;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol indices=unary(boolean.P0,Y),points=unary(boolean.P1,Y),i=unary(boolean.P0,indices),j=unary(boolean.P1,indices),a=unary(boolean.P0,points),b=unary(boolean.P1,points),ca=term(crossings,X,a),cb=term(crossings,X,b),challenge=definition_require(topology_state,&jordan_challenge("polygon-parity-two-changes")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),changed=topology_implication("polygon-crossings-two-changes",X,Y,given),transport=fol_object_congruence(changed,unary(sp,context.Bvar0)),rule=topology_cardinal_truth("set-parity-distinct-pair",i,j);ThmBody formula=topology_application(get_thm(rule)->f,boolean.Impl);
  Theorem even=logic_apply(logic_from_truth(g,rule),topology_matched(logic_and_left(logic_and_right(given)),formula.x));even=topology_equal_chain(transport,even);Theorem negative=logic_eq_congruence(boolean.Not,even,even);negative=topology_equal_chain(negative,topology_exact_under(g,bool_evaluate(unary(boolean.Not,boolean.False))));
  Theorem no=logic_eq_rewrite(logic_from_truth(g,proof_refl(boolean.True)),logic_eq_symmetry(negative));
  Theorem finite=bool_implications_conjoin(logic_from_truth(g,topology_truth("polygon-crossings-finite",X,a)),logic_from_truth(g,topology_truth("polygon-crossings-finite",X,b)));rule=topology_cardinal_truth("finite-parity-equality",ca,cb);formula=topology_application(get_thm(rule)->f,boolean.Impl);Theorem criterion=logic_apply(logic_from_truth(g,rule),topology_matched(finite,formula.x));
  Theorem same=logic_eq_rewrite(topology_matched(no,topology_application(get_thm(criterion)->y,equality_axioms.Eq).y),logic_eq_symmetry(criterion));
  Theorem left=topology_opened(parity,X,a),right=topology_opened(parity,X,b);ThmBody sides=topology_application(get_thm(same)->y,equality_axioms.Eq);left=topology_chain(left,fol_equal(get_thm(left)->f,sides.x));right=topology_chain(right,fol_equal(get_thm(right)->f,sides.y));Theorem result=topology_equal_chain(topology_exact_under(g,left),topology_equal_chain(same,topology_exact_under(g,proof_symm(right))));
  for(int k=4;k>=0;--k)fol_fold_end(named+k);
  topology_uniform_end(folds);return result;
}

/* Unlike the gap lemma, this records changes, including endpoint equality. */
static Theorem real_threshold_change(void) {
  require_real_theorem(topology_state,real_challenge("real-le-transitive"));
  FolFold folds[12];topology_uniform_scopes(folds);
  Symbol le=require_real_le(topology_state),lt=require_real_less(topology_state),xor=require_xor(topology_state),a=boolean.P0,b=boolean.P1,g=term(le,a,b),p=term(le,Y,a),q=term(le,Y,b),h=term(boolean.And,g,p),different=term(xor,p,q),gap=term(boolean.And,unary(boolean.Not,p),q),atoms[]={p,q};
  Theorem monotone=logic_curry(topology_transitive(Y,a,b,logic_and_right(logic_assume(h)),logic_and_left(logic_assume(h))));
  Theorem forward=logic_apply(logic_from_truth(g,boolean_tautology(term(boolean.Impl,term(boolean.Impl,p,q),term(boolean.Impl,different,gap)),2,atoms)),monotone);
  Theorem backward=logic_from_truth(g,boolean_tautology(term(boolean.Impl,gap,different),2,atoms));
  Theorem result=logic_equivalence(forward,backward),shape=proof_congruence(boolean.And,topology_opened(lt,a,Y),proof_refl(q));
  result=topology_equal_chain(result,topology_exact_under(g,proof_symm(shape)));
  topology_uniform_end(folds);return result;
}
static Theorem ray_crossing_vertical_change(void) {
  require_topology_theorem(topology_state,jordan_challenge("real-threshold-change"));require_topology_theorem(topology_state,jordan_challenge("ray-crossing-height-form"));
  FolFold folds[12],named[2];topology_uniform_scopes(folds);
  Symbol cross=require_ray_crossing(topology_state),xor=require_xor(topology_state),ops[]={cross,xor};for(unsigned k=0;k<2;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),le=require_real_le(topology_state),lt=require_real_less(topology_state),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),lo=unary(im,a),hi=unary(im,b),u=unary(im,boolean.P0),v=unary(im,boolean.P1),vertical=eq_value(unary(re,boolean.P0),unary(re,boolean.P1)),side=term(lt,unary(re,a),unary(re,boolean.P0));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("ray-crossing-vertical-change")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x,pa=term(le,u,lo),qa=term(le,v,lo),pb=term(le,u,hi),qb=term(le,v,hi);
  Theorem given=logic_assume(g),sideEq=topology_guarded_argument(lt,logic_and_left(given),unary(re,boolean.P0),false);
  Theorem left=topology_exact_truth(topology_truth("ray-crossing-height-form",X,a)),right=topology_exact_truth(topology_truth("ray-crossing-height-form",X,b));
  Theorem sameSide=logic_eq_congruence(boolean.And,topology_exact_under(g,proof_refl(vertical)),logic_eq_congruence(boolean.And,logic_eq_symmetry(sideEq),topology_exact_under(g,proof_refl(term(xor,pb,qb)))));
  Theorem changed=logic_eq_congruence(xor,topology_exact_under(g,left),topology_equal_chain(topology_exact_under(g,right),sameSide));
  Symbol atA=term(xor,pa,qa),atB=term(xor,pb,qb),middle=term(boolean.And,vertical,term(boolean.And,side,term(xor,atA,atB))),outerAtoms[]={vertical,side,atA,atB};
  changed=topology_equal_chain(changed,topology_exact_under(g,boolean_equation(topology_application(get_thm(changed)->y,equality_axioms.Eq).y,middle,4,outerAtoms)));
  Symbol atoms[]={pa,qa,pb,qb};
  Theorem regroup=boolean_equation(term(xor,atA,atB),term(xor,term(xor,pa,pb),term(xor,qa,qb)),4,atoms);
  regroup=proof_congruence(boolean.And,proof_refl(vertical),proof_congruence(boolean.And,proof_refl(side),regroup));
  changed=topology_equal_chain(changed,topology_exact_under(g,regroup));
  Theorem first=topology_implication("real-threshold-change",term(boolean.Pair,lo,hi),u,logic_and_right(given)),second=topology_implication("real-threshold-change",term(boolean.Pair,lo,hi),v,logic_and_right(given));
  Theorem delta=logic_eq_congruence(xor,first,second);delta=logic_eq_congruence(boolean.And,topology_exact_under(g,proof_refl(vertical)),logic_eq_congruence(boolean.And,topology_exact_under(g,proof_refl(side)),delta));
  Theorem result=topology_equal_chain(changed,delta);
  fol_fold_end(named+1);fol_fold_end(named);topology_uniform_end(folds);return result;
}

/* The horizontal-run obstruction to cancellation is an actual intersection. */
static Theorem horizontal_edge_vertical_intersection(void) {
  require_topology_theorem(topology_state,jordan_challenge("horizontal-segment-covers"));require_topology_theorem(topology_state,jordan_challenge("vertical-segment-covers"));
  require_complex_theorem(topology_state,complex_challenge("cpx-real-valid"));require_complex_theorem(topology_state,complex_challenge("cpx-imag-valid"));
  require_real_theorem(topology_state,real_challenge("real-le-transitive"));require_real_theorem(topology_state,real_challenge("real-le-linear"));
  FolFold folds[12],coordinates[8],axis[3],imageFold;topology_axis_scopes(folds,coordinates,axis);proof_recipes_add_constructor(require_curve_image(topology_state));fol_fold_begin(&imageFold,require_curve_image(topology_state));
  Symbol re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),x=unary(re,a),height=unary(im,boolean.P0),lo=unary(im,a),hi=unary(im,b),left=unary(re,boolean.P0),right=unary(re,boolean.P1),point=term(require_complex_pair(topology_state),x,height),challenge=definition_require(topology_state,&jordan_challenge("horizontal-edge-vertical-intersection")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),alignment=logic_and_left(given),bounds=logic_and_right(given),horizontal=logic_and_left(bounds),vertical=logic_and_right(bounds);
  Theorem distinct=topology_strict_unequal(left,right,topology_weak_strict(left,x,right,logic_and_left(horizontal),logic_and_right(horizontal))),selected=topology_axis_trace_selected(boolean.P0,boolean.P1,false,distinct);
  Theorem typed=logic_from_truth(g,complex_truth(topology_state,"cpx-real-valid",a,a)),def=topology_interval_member(x,left,right);
  Theorem within=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(typed,bool_implications_conjoin(logic_and_left(horizontal),topology_strict_to_weak(x,right,logic_and_right(horizontal)))),get_thm(def)->f),def);
  Theorem edge=topology_implication("horizontal-segment-covers",term(boolean.Pair,left,right),term(boolean.Pair,height,x),within),change=topology_guarded_argument(sets.In,logic_eq_symmetry(selected),point,true);
  edge=logic_eq_rewrite(topology_matched(edge,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  selected=topology_axis_trace_selected(a,b,true,logic_and_right(alignment));typed=logic_from_truth(g,complex_truth(topology_state,"cpx-imag-valid",boolean.P0,boolean.P0));def=topology_interval_member(height,lo,hi);
  within=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(typed,bool_implications_conjoin(topology_strict_to_weak(lo,height,logic_and_left(vertical)),logic_and_right(vertical))),get_thm(def)->f),def);
  Theorem move=topology_implication("vertical-segment-covers",term(boolean.Pair,lo,hi),term(boolean.Pair,x,height),within);change=topology_guarded_argument(sets.In,logic_eq_symmetry(selected),point,true);
  move=logic_eq_rewrite(topology_matched(move,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem result=bool_implications_conjoin(edge,move);fol_fold_end(&imageFold);topology_axis_end(folds,coordinates,axis);return result;
}

/* Under a gap premise, the side at the second endpoint implies the first. */
static Theorem horizontal_gap_side_direction(Symbol u,Symbol v,Symbol a,Symbol b,Theorem aligned,Theorem disjoint,Theorem gap) {
  Symbol re=require_complex_real_part(topology_state),lt=require_real_less(topology_state),trace=require_axis_trace(topology_state),x=unary(re,a),left=unary(re,u),right=unary(re,v),p=term(lt,x,left),q=term(lt,x,right),g=get_thm(aligned)->x,h=term(boolean.And,g,q),k=term(boolean.And,h,unary(boolean.Not,p));
  Theorem negative=logic_and_right(logic_assume(k)),lower=logic_rewrite(negative,topology_chain(proof_diagonal_congruence(boolean.Not,topology_opened(lt,x,left)),proof_equation_symm(proof_instantiate(boolean.involution,term(require_real_le(topology_state),left,x),Y))));
  Theorem horizontal=bool_implications_conjoin(lower,logic_extract(k,q)),premise=bool_implications_conjoin(logic_weaken(k,aligned),bool_implications_conjoin(horizontal,logic_weaken(k,gap)));
  Theorem common=topology_implication("horizontal-edge-vertical-intersection",term(boolean.Pair,u,v),term(boolean.Pair,a,b),premise),edge=logic_and_left(common),move=logic_and_right(common);
  Symbol edgeTrace=term(trace,u,v),moveTrace=term(trace,a,b),point=topology_application(get_thm(edge)->y,sets.In).x;
  Theorem excluded=set_disjoint_member(edgeTrace,moveTrace,point,topology_matched(logic_weaken(k,disjoint),set_disjoint(edgeTrace,moveTrace)),topology_matched(edge,set_in(point,edgeTrace)));
  Theorem result=topology_negate_after_contradiction(logic_contradiction(topology_matched(move,set_in(point,moveTrace)),excluded,boolean.False));
  result=logic_rewrite(result,proof_equation_symm(proof_instantiate(boolean.involution,p,Y)));return logic_curry(result);
}
static Theorem horizontal_edge_gap_sides(void) {
  require_topology_theorem(topology_state,jordan_challenge("horizontal-edge-vertical-intersection"));require_topology_theorem(topology_state,jordan_challenge("axis-trace-symmetric"));
  FolFold folds[12],coordinates[8],axis[3];topology_axis_scopes(folds,coordinates,axis);
  Symbol re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),lt=require_real_less(topology_state),le=require_real_le(topology_state),trace=require_axis_trace(topology_state),alignedOp=require_axis_aligned(topology_state),u=boolean.P0,v=boolean.P1,a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),challenge=definition_require(topology_state,&jordan_challenge("horizontal-edge-gap-sides")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),aligned=logic_and_left(given),rest=logic_and_right(given),disjoint=logic_and_left(rest),gap=logic_and_right(rest),same=logic_and_left(aligned),backward=horizontal_gap_side_direction(u,v,a,b,aligned,disjoint,gap);
  Theorem alignDef=topology_opened(alignedOp,u,v),edgeAligned=logic_rewrite_reverse(topology_matched(logic_or_intro(same,eq_value(unary(re,u),unary(re,v)),true),get_thm(alignDef)->f),alignDef),reverse=topology_implication("axis-trace-symmetric",u,v,edgeAligned);
  Theorem change=topology_guarded_argument(sets.Disjoint,reverse,term(trace,a,b),false),reverseDisjoint=logic_eq_rewrite(topology_matched(disjoint,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem lower=topology_guarded_argument(lt,same,unary(im,a),true),upper=topology_guarded_argument(le,same,unary(im,b),false),gapChange=logic_eq_congruence(boolean.And,lower,upper),reverseGap=logic_eq_rewrite(topology_matched(gap,topology_application(get_thm(gapChange)->y,equality_axioms.Eq).x),gapChange);
  Theorem reverseAligned=bool_implications_conjoin(logic_eq_symmetry(same),logic_and_right(aligned)),forward=horizontal_gap_side_direction(v,u,a,b,reverseAligned,reverseDisjoint,reverseGap);
  Theorem result=logic_equivalence(forward,backward);topology_axis_end(folds,coordinates,axis);return result;
}

static Theorem horizontal_edge_endpoint_change(void) {
  require_topology_theorem(topology_state,jordan_challenge("horizontal-edge-gap-sides"));
  FolFold folds[12],named;topology_uniform_scopes(folds);Symbol delta=require_ray_endpoint_change(topology_state);proof_recipes_add_constructor(delta);fol_fold_begin(&named,delta);
  Symbol im=require_complex_imag_part(topology_state),lt=require_real_less(topology_state),le=require_real_le(topology_state),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),challenge=definition_require(topology_state,&jordan_challenge("horizontal-edge-endpoint-change")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),aligned=logic_and_left(given),same=logic_and_left(aligned),disjoint=logic_and_right(given),lower=topology_guarded_argument(lt,same,unary(im,a),true),upper=topology_guarded_argument(le,same,unary(im,b),false),gapEq=logic_eq_congruence(boolean.And,lower,upper),defs[2]={topology_opened(delta,boolean.P0,Y),topology_opened(delta,boolean.P1,Y)},directions[2];
  for(unsigned k=0;k<2;++k){
    Symbol claim=term(delta,k?boolean.P1:boolean.P0,Y),h=term(boolean.And,g,claim);Theorem parts=logic_rewrite(logic_and_right(logic_assume(h)),defs[k]),gap=logic_and_right(parts),firstGap=gap;
    if(k)firstGap=logic_eq_rewrite(topology_matched(gap,topology_application(get_thm(gapEq)->y,equality_axioms.Eq).y),logic_eq_symmetry(logic_weaken(h,gapEq)));
    Theorem premise=bool_implications_conjoin(logic_weaken(h,aligned),bool_implications_conjoin(logic_weaken(h,disjoint),firstGap)),sides=topology_implication("horizontal-edge-gap-sides",X,Y,premise);
    if(k)sides=logic_eq_symmetry(sides);
    Theorem side=logic_eq_rewrite(topology_matched(logic_and_left(parts),topology_application(get_thm(sides)->y,equality_axioms.Eq).x),sides),otherGap=k?firstGap:logic_eq_rewrite(topology_matched(gap,topology_application(get_thm(gapEq)->y,equality_axioms.Eq).x),logic_weaken(h,gapEq));
    Theorem result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(side,otherGap),get_thm(defs[1-k])->f),defs[1-k]);directions[k]=logic_curry(topology_matched(result,term(delta,k?boolean.P0:boolean.P1,Y)));
  }
  Theorem result=logic_equivalence(directions[0],directions[1]);fol_fold_end(&named);topology_uniform_end(folds);return result;
}

static Theorem crossing_excluded_equation(Theorem excluded) {
  Symbol g=get_thm(excluded)->x,p=topology_application(get_thm(excluded)->y,boolean.Not).x,h=term(boolean.And,g,p),atoms[]={p};
  Theorem forward=logic_curry(logic_contradiction(logic_and_right(logic_assume(h)),logic_weaken(h,excluded),boolean.False)),backward=logic_from_truth(g,boolean_tautology(term(boolean.Impl,boolean.False,p),1,atoms));
  return logic_equivalence(forward,backward);
}
static Theorem ray_crossing_endpoint_change(void) {
  const char *deps[]={"horizontal-edge-endpoint-change","ray-crossing-vertical-change","ray-crossing-horizontal-excluded"};for(unsigned k=0;k<3;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  FolFold folds[12],named[3];topology_uniform_scopes(folds);Symbol cross=require_ray_crossing(topology_state),delta=require_ray_endpoint_change(topology_state),xor=require_xor(topology_state),ops[]={cross,delta,xor};for(unsigned k=0;k<3;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(named+k,ops[k]);}
  Symbol re=require_complex_real_part(topology_state),lt=require_real_less(topology_state),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),challenge=definition_require(topology_state,&jordan_challenge("ray-crossing-endpoint-change")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem alignDef=topology_opened(require_axis_aligned(topology_state),boolean.P0,boolean.P1);
  Theorem given=logic_assume(g),choices=logic_rewrite(topology_matched(logic_and_left(given),get_thm(alignDef)->out),alignDef),rest=logic_and_right(given),movement=logic_and_left(rest),disjoint=logic_and_right(rest),branches[2];ThmBody cases=topology_application(get_thm(choices)->y,boolean.Or);Symbol conditions[]={cases.x,cases.y};
  Theorem defs[]={topology_opened(delta,boolean.P0,Y),topology_opened(delta,boolean.P1,Y)};
  for(unsigned k=0;k<2;++k){
    Symbol h=term(boolean.And,g,conditions[k]);Theorem condition=logic_and_right(logic_assume(h));
    if(!k){
      Theorem changed=topology_implication("ray-crossing-vertical-change",X,Y,logic_weaken(h,movement));ThmBody equality=topology_application(get_thm(changed)->y,equality_axioms.Eq),mask=topology_application(equality.y,boolean.And);Symbol inner=mask.y,atoms[]={mask.x,inner},assumeInner=term(boolean.And,h,inner);
      Theorem forward=logic_from_truth(h,boolean_tautology(term(boolean.Impl,equality.y,inner),2,atoms)),backward=logic_curry(bool_implications_conjoin(topology_matched(logic_weaken(assumeInner,condition),mask.x),logic_and_right(logic_assume(assumeInner))));
      changed=topology_equal_chain(changed,logic_equivalence(forward,backward));
      Theorem side=topology_guarded_argument(lt,condition,unary(re,a),true);ThmBody d0=topology_application(get_thm(defs[0])->f,boolean.And),d1=topology_application(get_thm(defs[1])->f,boolean.And);side=topology_matched(side,eq_value(d0.x,d1.x));
      Theorem right=topology_equal_chain(topology_exact_under(h,defs[1]),logic_eq_congruence(boolean.And,logic_eq_symmetry(side),topology_exact_under(h,proof_refl(d1.y)))),target=logic_eq_congruence(xor,topology_exact_under(h,defs[0]),right);
      Symbol distributeAtoms[]={d0.x,d0.y,d1.y},canonical=term(boolean.And,d0.x,term(xor,d0.y,d1.y));Theorem distribute=boolean_equation(topology_application(get_thm(target)->y,equality_axioms.Eq).y,canonical,3,distributeAtoms);target=topology_equal_chain(target,topology_exact_under(h,topology_chain(distribute,fol_equal(canonical,inner))));branches[k]=topology_equal_chain(changed,logic_eq_symmetry(target));
    }else{
      Theorem no[2];Symbol origins[]={a,b};for(unsigned j=0;j<2;++j)no[j]=crossing_excluded_equation(topology_implication("ray-crossing-horizontal-excluded",X,origins[j],condition));
      Theorem left=logic_eq_congruence(xor,no[0],no[1]);left=topology_equal_chain(left,topology_exact_under(h,bool_evaluate(term(xor,boolean.False,boolean.False))));
      Theorem premise=bool_implications_conjoin(bool_implications_conjoin(condition,logic_weaken(h,logic_and_left(movement))),logic_weaken(h,disjoint)),equal=topology_implication("horizontal-edge-endpoint-change",X,Y,premise);Symbol first=term(delta,boolean.P0,Y),atoms[]={first};
      Theorem right=logic_eq_congruence(xor,topology_exact_under(h,proof_refl(first)),logic_eq_symmetry(equal));right=topology_equal_chain(right,topology_exact_under(h,boolean_equation(term(xor,first,first),boolean.False,1,atoms)));branches[k]=topology_equal_chain(left,logic_eq_symmetry(right));
    }
  }
  Symbol conclusion=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).y;
  Theorem result=logic_or_cases(choices,topology_matched(branches[0],conclusion),topology_matched(branches[1],conclusion));
  for(int k=2;k>=0;--k)fol_fold_end(named+k);
  topology_uniform_end(folds);return result;
}

TopologyDerivation topology_vertical_crossings_derivation(const char *name) {
  if(!strcmp(name,"ray-crossing-endpoint-change"))return ray_crossing_endpoint_change;
  if(!strcmp(name,"horizontal-edge-endpoint-change"))return horizontal_edge_endpoint_change;
  if(!strcmp(name,"horizontal-edge-gap-sides"))return horizontal_edge_gap_sides;
  if(!strcmp(name,"horizontal-edge-vertical-intersection"))return horizontal_edge_vertical_intersection;
  if(!strcmp(name,"real-threshold-change"))return real_threshold_change;
  if(!strcmp(name,"ray-crossing-vertical-change"))return ray_crossing_vertical_change;
  if(!strcmp(name,"real-threshold-gap"))return real_threshold_gap;
  if(!strcmp(name,"ray-crossing-vertical-gap"))return ray_crossing_vertical_gap;
  if(!strcmp(name,"polygon-crossings-vertical-gap"))return polygon_crossings_vertical_gap;
  if(!strcmp(name,"polygon-parity-vertical-gap"))return polygon_parity_vertical_gap;
  if(!strcmp(name,"ray-crossing-height-form"))return ray_crossing_height_form;
  if(!strcmp(name,"ray-crossing-height-invariant"))return ray_crossing_height_invariant;
  if(!strcmp(name,"polygon-crossings-two-changes"))return polygon_crossings_two_changes;
  if(!strcmp(name,"polygon-parity-two-changes"))return polygon_parity_two_changes;
  if(!strcmp(name,"polygon-crossings-invariant"))return polygon_crossings_invariant;
  return NULL;
}
