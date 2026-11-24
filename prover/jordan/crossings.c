#include "prover/topology/internal.h"

Theorem topology_indexed_trace_definition(Symbol w,Symbol i) {
  Theorem edge=topology_opened(require_polygon_edge(topology_state),w,i),named=topology_opened(require_polygon_edge_trace(topology_state),w,i);
  Theorem raw=proof_congruence(require_axis_trace(topology_state),proof_diagonal_congruence(boolean.P0,edge),proof_diagonal_congruence(boolean.P1,edge));
  if(get_thm(named)->f!=get_thm(raw)->out)named=topology_chain(named,topology_chain(fol_equal(get_thm(named)->f,get_thm(raw)->f),proof_symm(raw)));
  return named;
}

/* Ray predicates and indexed crossing sets, before the separation argument. */
static Theorem ray_crossing_symmetric(void) {
  FolFold folds[12];topology_uniform_scopes(folds);
  Symbol cross=require_ray_crossing(topology_state),lt=require_real_less(topology_state),re=require_complex_real_part(topology_state),reverse=term(boolean.Pair,boolean.P1,boolean.P0),g=term(cross,X,Y),q=term(cross,reverse,Y);
  Theorem def=topology_opened(cross,X,Y),swapped=topology_opened(cross,reverse,Y),parts=logic_rewrite(logic_assume(g),def),same=logic_and_left(parts),rest=logic_and_right(parts);
  Theorem bound=logic_and_left(rest),transport=topology_guarded_argument(lt,same,unary(re,Y),true);
  bound=logic_eq_rewrite(topology_matched(bound,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem levels=logic_and_right(rest);ThmBody choices=topology_application(get_thm(levels)->y,boolean.Or);
  levels=logic_rewrite(levels,bool_or_commutative(choices.x,choices.y));
  Theorem forward=bool_implications_conjoin(logic_eq_symmetry(same),bool_implications_conjoin(bound,levels));
  forward=logic_rewrite_reverse(topology_matched(forward,get_thm(swapped)->f),swapped);
  Theorem backward=proof_instantiate(forward,reverse,Y);
  backward=logic_change_guard(backward,fol_equal(get_thm(backward)->x,q));backward=topology_matched(backward,g);
  Theorem result=eq_introduce(bool_implies_antisymm(forward,backward));topology_uniform_end(folds);return result;
}
static Theorem polygon_crossings_finite(void) {
  require_cardinal_theorem(topology_state,cardinal_challenge("natural-cardinality"));require_cardinal_theorem(topology_state,cardinal_challenge("finite-subset"));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-successor"));
  Symbol n=topology_walk_count(X),d=unary(require_natural_successor(topology_state),n),crossings=require_polygon_crossings(topology_state),finite=require_finite(topology_state),card=require_cardinality(topology_state),nat=require_natural(topology_state);
  Theorem nextNatural=topology_walk_natural_next(n);
  FolFold folds[3];fol_fold_begin(folds,finite);fol_fold_begin(folds+1,card);fol_fold_begin(folds+2,nat);
  Theorem fixed=topology_exact_truth(logic_close(topology_walk_fixed_natural(d,logic_from_truth(boolean.True,nextNatural))));
  Theorem size=topology_exact_truth(topology_cardinal_truth("natural-cardinality",d,d));
  size=topology_chain(proof_symm(proof_diagonal_congruence(card,fixed)),topology_chain(size,fixed));
  Theorem finiteD=topology_chain(nextNatural,proof_diagonal_congruence(nat,proof_symm(size)));finiteD=topology_chain(finiteD,proof_symm(topology_opened(finite,d,d)));
  Theorem def=topology_opened(crossings,X,Y);ThmBody select=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem inclusion=topology_chain(proof_equation(set_select_subset(select.x,select.y)),proof_congruence(sets.Subset,proof_symm(def),proof_refl(select.x)));
  Theorem law=topology_cardinal_truth("finite-subset",term(crossings,X,Y),d);ThmBody arrow=topology_application(get_thm(law)->f,boolean.Impl);
  Theorem result=logic_apply(logic_from_truth(boolean.True,law),topology_matched(bool_implications_conjoin(logic_from_truth(boolean.True,finiteD),logic_from_truth(boolean.True,inclusion)),arrow.x));
  result=logic_close(result);for(int i=2;i>=0;--i)fol_fold_end(folds+i);return result;
}
static Theorem polygon_parity_rounded(void) {
  require_cardinal_theorem(topology_state,cardinal_challenge("set-parity-rounded"));
  Symbol parity=require_polygon_parity(topology_state),crossings=term(require_polygon_crossings(topology_state),X,Y),setParity=require_set_parity(topology_state),value=unary(setParity,crossings),round=conditional.RoundBool;
  Theorem result=topology_cardinal_truth("set-parity-rounded",crossings,Y),back=proof_symm(topology_opened(parity,X,Y));
  result=topology_chain(result,fol_equal(get_thm(result)->f,eq_value(unary(round,value),value)));
  return topology_chain(result,proof_congruence(equality_axioms.Eq,proof_diagonal_congruence(round,back),back));
}

static Theorem polygon_edge_close(void) {
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11];topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol edge=require_polygon_edge(topology_state),apply=require_graph_apply(topology_state),last=unary(require_to_nat(topology_state),topology_walk_count(X)),first=term(apply,X,last),start=unary(require_walk_start(topology_state),X),following=term(apply,X,unary(require_natural_successor(topology_state),last));
  Theorem def=topology_opened(edge,X,last),endDef=topology_opened(require_walk_end(topology_state),X,X),end=topology_chain(endDef,fol_equal(get_thm(endDef)->f,first));
  Theorem choice=topology_chain(ite_rewrite(proof_equation_symm(eq_reflexive(last)),proof_refl(start),proof_refl(following)),ite_true(start,following));
  Theorem change=proof_congruence(boolean.Pair,proof_symm(end),choice);
  def=topology_chain(def,fol_equal(get_thm(def)->f,get_thm(change)->out));
  Theorem result=eq_introduce(topology_chain(def,change));topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}
static Theorem polygon_edge_step(void) {
  require_set_theory_theorem(topology_state,set_theory_challenge("membership-irreflexive"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11];topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol edge=require_polygon_edge(topology_state),apply=require_graph_apply(topology_state),last=unary(require_to_nat(topology_state),topology_walk_count(X)),first=term(apply,X,Y),start=unary(require_walk_start(topology_state),X),following=term(apply,X,unary(require_natural_successor(topology_state),Y)),g=set_in(Y,last),test=eq_value(Y,last),h=term(boolean.And,g,test);
  Theorem self=logic_eq_rewrite(logic_extract(h,g),topology_guarded_argument(sets.In,logic_and_right(logic_assume(h)),last,false));
  Theorem absent=logic_from_truth(h,topology_walk_set_truth("membership-irreflexive",last,last));
  Theorem different=topology_negate_after_contradiction(logic_contradiction(topology_matched(self,set_in(last,last)),absent,boolean.False));
  Theorem choice=bool_implication_transitive(different,topology_paste_selection(test,start,following,false));
  Theorem pair=topology_guarded_argument(boolean.Pair,choice,first,true);
  Theorem result=topology_equal_chain(topology_exact_under(g,topology_opened(edge,X,Y)),pair);
  topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}
static Theorem grid_polygon_indexed_edges(void) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-edge-step"));require_topology_theorem(topology_state,jordan_challenge("polygon-edge-close"));
  require_set_theory_theorem(topology_state,set_theory_challenge("successor-membership"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11],indexedFold;topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol indexed=require_polygon_edge(topology_state);fol_fold_begin(&indexedFold,indexed);
  Symbol polygon=require_grid_polygon(topology_state),edge=require_grid_edge(topology_state),edges=require_walk_edges(topology_state),n=topology_walk_count(X),normalized=unary(require_to_nat(topology_state),n),g=term(polygon,X,Y);
  Theorem parts=logic_rewrite(logic_assume(g),topology_opened(polygon,X,Y)),natural=topology_polygon_natural(logic_and_left(parts)),rest=logic_and_right(parts),oldEdges=logic_and_left(rest),closing=logic_and_left(logic_and_right(rest));
  Symbol edgeBody=term(edge,context.Bvar0,ctx_lift(Y));Theorem def=topology_opened(edges,X,edgeBody),oldAll=logic_rewrite(topology_matched(oldEdges,get_thm(def)->out),def);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("grid-polygon-indexed-edges")->recipe),all=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).y,k=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(all,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem member=logic_and_right(logic_assume(h));
  member=logic_eq_rewrite(topology_matched(member,set_in(k,unary(require_natural_successor(topology_state),n))),topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,logic_weaken(h,natural)),k,true));
  Theorem split=topology_exact_truth(topology_walk_set_truth("successor-membership",n,k));Theorem cases=logic_rewrite(topology_matched(member,get_thm(split)->out),split);
  Symbol ordinary=term(boolean.And,h,set_in(k,n)),last=term(boolean.And,h,eq_value(k,n));
  Theorem old=logic_and_right(logic_assume(ordinary)),fixed=topology_walk_fixed_natural(n,logic_weaken(ordinary,natural));
  Theorem index=logic_eq_rewrite(old,topology_guarded_argument(sets.In,logic_eq_symmetry(fixed),k,true));
  Theorem value=topology_implication("polygon-edge-step",X,k,topology_matched(index,set_in(k,normalized)));
  Theorem rule=fol_all_eliminate(logic_weaken(ordinary,oldAll),k),oldEdge=logic_apply(rule,topology_matched(old,topology_application(get_thm(rule)->y,boolean.Impl).x));
  ThmBody stepEquality=topology_application(get_thm(value)->y,equality_axioms.Eq);
  /* The stored statement may already preserve the named edge. Do not unfold
   * it merely to fold it back under the active indexed-edge boundary. */
  if(stepEquality.x!=term(indexed,X,k)) {
    Theorem indexedDef=topology_opened(indexed,X,k);
    indexedDef=topology_chain(indexedDef,fol_equal(get_thm(indexedDef)->f,stepEquality.x));
    value=topology_equal_chain(topology_exact_under(ordinary,indexedDef),value);
  }
  Theorem change=topology_guarded_argument(edge,logic_eq_symmetry(value),Y,false);
  Theorem first=logic_eq_rewrite(topology_matched(oldEdge,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem equal=topology_equal_chain(logic_and_right(logic_assume(last)),logic_eq_symmetry(topology_walk_fixed_natural(n,logic_weaken(last,natural))));
  value=topology_guarded_argument(indexed,equal,X,true);
  value=topology_equal_chain(value,logic_from_truth(last,topology_truth("polygon-edge-close",X,Y)));
  change=topology_guarded_argument(edge,logic_eq_symmetry(value),Y,false);
  Theorem second=logic_eq_rewrite(topology_matched(logic_weaken(last,closing),topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem result=fol_all_intro(all,logic_curry(logic_or_cases(cases,topology_matched(first,at.y),topology_matched(second,at.y))));
  fol_fold_end(&indexedFold);topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}

/* Moving the origin only changes its height and the strict horizontal test.
 * Keep this as an equation so cell-local rewrites need not unfold crossings. */
static Theorem ray_crossing_origin_invariant(void) {
  FolFold folds[12];topology_uniform_scopes(folds);
  Symbol cross=require_ray_crossing(topology_state),im=require_complex_imag_part(topology_state),le=require_real_le(topology_state),lt=require_real_less(topology_state),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("ray-crossing-origin-invariant")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem height=logic_and_left(logic_assume(g)),side=logic_and_right(logic_assume(g));
  Symbol ends[]={unary(im,boolean.P0),unary(im,boolean.P1)};Theorem spans[2];
  for(unsigned i=0;i<2;++i)spans[i]=logic_eq_congruence(boolean.And,topology_guarded_argument(le,height,ends[i],true),topology_guarded_argument(lt,height,ends[1-i],false));
  Theorem levels=logic_eq_congruence(boolean.Or,spans[0],spans[1]);
  Theorem left=topology_opened(cross,X,a),right=topology_opened(cross,X,b);Symbol vertical=topology_application(get_thm(left)->f,boolean.And).x;
  Theorem change=logic_eq_congruence(boolean.And,topology_exact_under(g,proof_refl(vertical)),logic_eq_congruence(boolean.And,side,levels));
  ThmBody changing=topology_application(get_thm(change)->y,equality_axioms.Eq);
  left=topology_chain(left,fol_equal(get_thm(left)->f,changing.x));right=topology_chain(right,fol_equal(get_thm(right)->f,changing.y));
  Theorem result=topology_equal_chain(topology_exact_under(g,left),topology_equal_chain(change,topology_exact_under(g,proof_symm(right))));
  topology_uniform_end(folds);return result;
}
static Theorem polygon_crossings_membership(void) {
  Symbol cross=require_ray_crossing(topology_state),indexed=require_polygon_edge(topology_state),crossings=require_polygon_crossings(topology_state),i=unary(boolean.P0,Y),point=unary(boolean.P1,Y);
  FolFold folds[12],named[2];topology_uniform_scopes(folds);fol_fold_begin(named,indexed);fol_fold_begin(named+1,cross);
  Theorem def=topology_opened(crossings,X,point);ThmBody select=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem result=topology_chain(proof_congruence(sets.In,proof_refl(i),def),set_select_membership(i,select.x,select.y));
  result=topology_chain(result,proof_congruence(boolean.And,proof_refl(set_in(i,select.x)),fol_evaluate(i,select.y)));
  result=eq_introduce(result);fol_fold_end(named+1);fol_fold_end(named);topology_uniform_end(folds);return result;
}

static Theorem ray_crossing_right_excluded(void) {
  FolFold folds[12];topology_uniform_scopes(folds);
  Symbol cross=require_ray_crossing(topology_state),re=require_complex_real_part(topology_state),lt=require_real_less(topology_state),le=require_real_le(topology_state),a=unary(re,boolean.P0),p=unary(re,Y),g=term(le,a,p),h=term(boolean.And,g,term(cross,X,Y));
  Theorem parts=logic_rewrite(logic_and_right(logic_assume(h)),topology_opened(cross,X,Y));
  Theorem strict=logic_and_left(logic_and_right(parts));
  Theorem denied=logic_rewrite(topology_matched(strict,term(lt,p,a)),topology_opened(lt,p,a));
  Theorem result=topology_negate_after_contradiction(logic_contradiction(logic_and_left(logic_assume(h)),denied,boolean.False));
  topology_uniform_end(folds);return result;
}
static Theorem ray_crossing_horizontal_excluded(void) {
  FolFold folds[12];topology_uniform_scopes(folds);
  Symbol cross=require_ray_crossing(topology_state),im=require_complex_imag_part(topology_state),lt=require_real_less(topology_state),le=require_real_le(topology_state),a=unary(im,boolean.P0),b=unary(im,boolean.P1),p=unary(im,Y),g=eq_value(a,b),h=term(boolean.And,g,term(cross,X,Y));
  Theorem parts=logic_rewrite(logic_and_right(logic_assume(h)),topology_opened(cross,X,Y)),cases=logic_and_right(logic_and_right(parts));
  ThmBody disjunction=topology_application(get_thm(cases)->y,boolean.Or);Symbol alternatives[]={disjunction.x,disjunction.y};Theorem contradictions[2];
  for(unsigned i=0;i<2;++i) {
    Symbol k=term(boolean.And,h,alternatives[i]);Theorem span=logic_and_right(logic_assume(k)),same=logic_extract(k,g);
    if(i)same=logic_eq_symmetry(same);
    Symbol from=i?b:a,to=i?a:b;
    Theorem lower=logic_eq_rewrite(topology_matched(logic_and_left(span),term(le,from,p)),topology_guarded_argument(le,same,p,false));
    Theorem upper=logic_rewrite(topology_matched(logic_and_right(span),term(lt,p,to)),topology_opened(lt,p,to));
    contradictions[i]=logic_contradiction(lower,upper,boolean.False);
  }
  Theorem result=topology_negate_after_contradiction(logic_or_cases(cases,contradictions[0],contradictions[1]));
  topology_uniform_end(folds);return result;
}

static Theorem ray_crossing_rightward(void) {
  require_real_theorem(topology_state,real_challenge("real-le-transitive"));
  FolFold folds[12];topology_uniform_scopes(folds);
  Symbol cross=require_ray_crossing(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),le=require_real_le(topology_state),lt=require_real_less(topology_state),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("ray-crossing-rightward")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x,h=term(boolean.And,g,term(cross,X,b));
  Theorem premises=logic_and_left(logic_assume(h)),height=logic_eq_symmetry(logic_and_left(premises)),order=logic_and_right(premises);
  Theorem right=topology_opened(cross,X,b),left=topology_opened(cross,X,a),parts=logic_rewrite(logic_and_right(logic_assume(h)),right),rest=logic_and_right(parts);
  Theorem bound=topology_weak_strict(unary(re,a),unary(re,b),unary(re,boolean.P0),order,logic_and_left(rest));
  Symbol ends[]={unary(im,boolean.P0),unary(im,boolean.P1)};Theorem spans[2];
  for(unsigned i=0;i<2;++i)spans[i]=logic_eq_congruence(boolean.And,topology_guarded_argument(le,height,ends[i],true),topology_guarded_argument(lt,height,ends[1-i],false));
  Theorem transport=logic_eq_congruence(boolean.Or,spans[0],spans[1]);
  Theorem levels=logic_eq_rewrite(topology_matched(logic_and_right(rest),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem result=bool_implications_conjoin(logic_and_left(parts),bool_implications_conjoin(bound,levels));
  result=logic_curry(logic_rewrite_reverse(topology_matched(result,get_thm(left)->f),left));
  topology_uniform_end(folds);return result;
}
static Theorem polygon_crossings_rightward(void) {
  require_topology_theorem(topology_state,jordan_challenge("ray-crossing-rightward"));require_topology_theorem(topology_state,jordan_challenge("polygon-crossings-membership"));
  FolFold folds[12],named[3];topology_uniform_scopes(folds);
  Symbol cross=require_ray_crossing(topology_state),indexed=require_polygon_edge(topology_state),crossings=require_polygon_crossings(topology_state),ops[]={cross,indexed,crossings};
  for(unsigned i=0;i<3;++i)fol_fold_begin(named+i,ops[i]);
  Symbol a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),left=term(crossings,X,a),right=term(crossings,X,b),challenge=definition_require(topology_state,&jordan_challenge("polygon-crossings-rightward")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x,k=set_subset_witness(right,left),h=term(boolean.And,g,set_in(k,right));
  Theorem memberRight=topology_exact_truth(topology_truth("polygon-crossings-membership",X,term(boolean.Pair,k,b))),memberLeft=topology_exact_truth(topology_truth("polygon-crossings-membership",X,term(boolean.Pair,k,a)));
  Theorem parts=logic_rewrite(topology_matched(logic_and_right(logic_assume(h)),get_thm(memberRight)->out),memberRight);
  Theorem law=topology_implication("ray-crossing-rightward",term(indexed,X,k),Y,logic_and_left(logic_assume(h)));
  Theorem ray=logic_apply(law,topology_matched(logic_and_right(parts),topology_application(get_thm(law)->y,boolean.Impl).x));
  Theorem result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(logic_and_left(parts),ray),get_thm(memberLeft)->f),memberLeft);
  result=set_subset_intro(right,left,logic_curry(topology_matched(result,set_in(k,left))));
  for(int i=2;i>=0;--i)fol_fold_end(named+i);
  topology_uniform_end(folds);return result;
}

/* No ordering premise on the origins is needed: an existing crossing supplies
 * the strict left bound, and failure at the second origin supplies the right. */
static Theorem ray_crossing_lost(void) {
  require_topology_theorem(topology_state,jordan_challenge("ray-crossing-right-excluded"));
  FolFold folds[12];topology_uniform_scopes(folds);
  Symbol cross=require_ray_crossing(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),le=require_real_le(topology_state),lt=require_real_less(topology_state),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),first=term(cross,X,a),second=term(cross,X,b),side=term(le,unary(re,boolean.P0),unary(re,b)),g=eq_value(unary(im,a),unary(im,b)),left=term(boolean.And,first,unary(boolean.Not,second)),right=term(boolean.And,first,side),h=term(boolean.And,g,left),k=term(boolean.And,h,unary(boolean.Not,side));
  Theorem parts=logic_rewrite(logic_extract(k,first),topology_opened(cross,X,a)),height=logic_extract(k,g);
  Symbol ends[]={unary(im,boolean.P0),unary(im,boolean.P1)};Theorem spans[2];
  for(unsigned i=0;i<2;++i)spans[i]=logic_eq_congruence(boolean.And,topology_guarded_argument(le,height,ends[i],true),topology_guarded_argument(lt,height,ends[1-i],false));
  Theorem transport=logic_eq_congruence(boolean.Or,spans[0],spans[1]);
  Theorem levels=logic_eq_rewrite(topology_matched(logic_and_right(logic_and_right(parts)),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem bound=logic_rewrite_reverse(logic_and_right(logic_assume(k)),topology_opened(lt,unary(re,b),unary(re,boolean.P0)));
  Theorem crossed=bool_implications_conjoin(logic_and_left(parts),bool_implications_conjoin(bound,levels));Theorem def=topology_opened(cross,X,b);
  crossed=logic_rewrite_reverse(topology_matched(crossed,get_thm(def)->f),def);
  Theorem sideProof=topology_negate_after_contradiction(logic_contradiction(crossed,logic_extract(k,unary(boolean.Not,second)),boolean.False));
  sideProof=logic_rewrite(sideProof,proof_equation_symm(proof_instantiate(boolean.involution,side,Y)));
  Theorem forward=logic_curry(bool_implications_conjoin(logic_extract(h,first),sideProof));
  Symbol back=term(boolean.And,g,right);
  Theorem absent=topology_implication("ray-crossing-right-excluded",X,b,logic_extract(back,side));
  Theorem backward=logic_curry(bool_implications_conjoin(logic_extract(back,first),topology_matched(absent,unary(boolean.Not,second))));
  Theorem result=logic_equivalence(forward,backward);topology_uniform_end(folds);return result;
}

static Theorem ray_crossing_trace(void) {
  require_topology_theorem(topology_state,jordan_challenge("vertical-segment-covers"));require_topology_theorem(topology_state,jordan_challenge("vertical-segment-reversal"));
  require_complex_theorem(topology_state,complex_challenge("cpx-imag-valid"));
  require_real_theorem(topology_state,real_challenge("real-le-linear"));
  FolFold folds[12],coordinates[8],axis[3],imageFold;topology_axis_scopes(folds,coordinates,axis);fol_fold_begin(&imageFold,require_curve_image(topology_state));
  Symbol cross=require_ray_crossing(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),a=boolean.P0,b=boolean.P1,x=unary(re,a),y=unary(im,Y),ends[]={unary(im,a),unary(im,b)},point=term(require_complex_pair(topology_state),x,y),g=term(cross,X,Y);
  Theorem parts=logic_rewrite(logic_assume(g),topology_opened(cross,X,Y)),same=logic_and_left(parts),cases=logic_and_right(logic_and_right(parts));
  same=topology_matched(same,eq_value(unary(re,a),unary(re,b)));
  Theorem selected=topology_axis_trace_selected(a,b,true,same);ThmBody alternatives=topology_application(get_thm(cases)->y,boolean.Or);Symbol spans[]={alternatives.x,alternatives.y};Theorem branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol h=term(boolean.And,g,spans[i]),low=ends[i],high=ends[1-i];Theorem bounds=logic_and_right(logic_assume(h));
    Theorem typed=logic_from_truth(h,complex_truth(topology_state,"cpx-imag-valid",Y,Y));
    Theorem intervalDef=topology_interval_member(y,low,high);
    Theorem within=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(typed,bool_implications_conjoin(logic_and_left(bounds),topology_strict_to_weak(y,high,logic_and_right(bounds)))),get_thm(intervalDef)->f),intervalDef);
    Theorem member=topology_implication("vertical-segment-covers",term(boolean.Pair,low,high),term(boolean.Pair,x,y),within);
    if(i) {
      Theorem reverse=logic_from_truth(h,topology_truth("vertical-segment-reversal",term(boolean.Pair,low,high),x));
      Theorem change=topology_guarded_argument(sets.In,reverse,point,true);
      member=logic_eq_rewrite(topology_matched(member,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
    }
    Theorem change=topology_guarded_argument(sets.In,logic_eq_symmetry(logic_weaken(h,selected)),point,true);
    branches[i]=logic_eq_rewrite(topology_matched(member,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  }
  Theorem result=logic_or_cases(cases,branches[0],branches[1]);
  fol_fold_end(&imageFold);topology_axis_end(folds,coordinates,axis);return result;
}

static Theorem ray_crossing_lost_intersection(void) {
  const char *deps[]={"ray-crossing-lost","ray-crossing-trace","horizontal-segment-covers"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_complex_theorem(topology_state,complex_challenge("cpx-real-valid"));
  require_real_theorem(topology_state,real_challenge("real-le-linear"));require_real_theorem(topology_state,real_challenge("real-le-transitive"));
  FolFold folds[12],coordinates[8],axis[3],imageFold;topology_axis_scopes(folds,coordinates,axis);fol_fold_begin(&imageFold,require_curve_image(topology_state));
  Symbol cross=require_ray_crossing(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),u=unary(re,a),v=unary(re,b),x=unary(re,boolean.P0),y=unary(im,a),point=term(require_complex_pair(topology_state),x,y),challenge=definition_require(topology_state,&jordan_challenge("ray-crossing-lost-intersection")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),same=logic_and_left(given),lost=logic_and_right(given),first=logic_and_left(lost);
  Theorem characterization=topology_implication("ray-crossing-lost",X,Y,same);
  Theorem facts=logic_eq_rewrite(topology_matched(lost,topology_application(get_thm(characterization)->y,equality_axioms.Eq).x),characterization),upper=logic_and_right(facts);
  Theorem parts=logic_rewrite(topology_matched(first,term(cross,X,a)),topology_opened(cross,X,a)),lower=logic_and_left(logic_and_right(parts));
  Symbol lt=require_real_less(topology_state),le=require_real_le(topology_state);lower=topology_matched(lower,term(lt,u,x));upper=topology_matched(upper,term(le,x,v));
  Theorem strict=topology_strict_weak(u,x,v,lower,upper),distinct=topology_strict_unequal(u,v,strict),selected=topology_axis_trace_selected(a,b,false,distinct);
  Theorem typed=logic_from_truth(g,complex_truth(topology_state,"cpx-real-valid",boolean.P0,boolean.P0));
  Theorem intervalDef=topology_interval_member(x,u,v),within=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(typed,bool_implications_conjoin(topology_strict_to_weak(u,x,lower),upper)),get_thm(intervalDef)->f),intervalDef);
  Theorem moving=topology_implication("horizontal-segment-covers",term(boolean.Pair,u,v),term(boolean.Pair,y,x),within);
  Theorem change=topology_guarded_argument(sets.In,logic_eq_symmetry(selected),point,true);
  moving=logic_eq_rewrite(topology_matched(moving,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem edge=topology_implication("ray-crossing-trace",X,a,first),result=bool_implications_conjoin(edge,moving);
  fol_fold_end(&imageFold);topology_axis_end(folds,coordinates,axis);return result;
}

/* One direction, reused with the origins reversed. */
static Theorem ray_crossing_preserved(Symbol e,Symbol a,Symbol b,Theorem same,Theorem disjoint) {
  Symbol cross=require_ray_crossing(topology_state),trace=require_axis_trace(topology_state),g=get_thm(same)->x,first=term(cross,e,a),second=term(cross,e,b),h=term(boolean.And,g,first),k=term(boolean.And,h,unary(boolean.Not,second));
  Theorem lost=bool_implications_conjoin(logic_extract(k,first),logic_and_right(logic_assume(k)));
  Theorem common=topology_implication("ray-crossing-lost-intersection",e,term(boolean.Pair,a,b),bool_implications_conjoin(logic_weaken(k,same),lost));
  Symbol edgeTrace=term(trace,unary(boolean.P0,e),unary(boolean.P1,e)),moveTrace=term(trace,a,b);
  Theorem onEdge=logic_and_left(common),onMove=logic_and_right(common);Symbol point=topology_application(get_thm(onEdge)->y,sets.In).x;
  Theorem excluded=set_disjoint_member(edgeTrace,moveTrace,point,topology_matched(logic_weaken(k,disjoint),set_disjoint(edgeTrace,moveTrace)),topology_matched(onEdge,set_in(point,edgeTrace)));
  Theorem result=topology_negate_after_contradiction(logic_contradiction(topology_matched(onMove,set_in(point,moveTrace)),excluded,boolean.False));
  result=logic_rewrite(result,proof_equation_symm(proof_instantiate(boolean.involution,second,Y)));
  return logic_curry(result);
}
static Theorem ray_crossing_disjoint_move(void) {
  require_topology_theorem(topology_state,jordan_challenge("ray-crossing-lost-intersection"));require_topology_theorem(topology_state,jordan_challenge("axis-trace-symmetric"));
  FolFold folds[12],coordinates[8],axis[3];topology_axis_scopes(folds,coordinates,axis);
  Symbol trace=require_axis_trace(topology_state),aligned=require_axis_aligned(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),challenge=definition_require(topology_state,&jordan_challenge("ray-crossing-disjoint-move")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem same=logic_and_left(logic_assume(g)),disjoint=logic_and_right(logic_assume(g));
  Theorem forward=ray_crossing_preserved(X,a,b,same,disjoint);
  Theorem alignDef=topology_opened(aligned,a,b),align=logic_rewrite_reverse(topology_matched(logic_or_intro(topology_matched(same,eq_value(unary(im,a),unary(im,b))),eq_value(unary(re,a),unary(re,b)),true),get_thm(alignDef)->f),alignDef);
  Theorem reversed=topology_implication("axis-trace-symmetric",a,b,align);
  Theorem transport=topology_guarded_argument(sets.Disjoint,reversed,term(trace,boolean.P0,boolean.P1),true);
  Theorem reverseDisjoint=logic_eq_rewrite(topology_matched(disjoint,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  Theorem backward=ray_crossing_preserved(X,b,a,logic_eq_symmetry(same),reverseDisjoint);
  Theorem result=logic_equivalence(forward,backward);topology_axis_end(folds,coordinates,axis);return result;
}

static Theorem polygon_edge_trace_contained(void) {
  const char *deps[]={"polygon-edge-step","polygon-edge-close","walk-edge-in-trace"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_set_theory_theorem(topology_state,set_theory_challenge("successor-membership"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11],indexFold;topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol indexed=require_polygon_edge(topology_state),trace=require_axis_trace(topology_state),polygon=require_polygon_trace(topology_state),n=unary(require_to_nat(topology_state),topology_walk_count(X)),next=unary(require_natural_successor(topology_state),topology_walk_count(X)),e=term(indexed,X,Y),edgeTrace=term(trace,unary(boolean.P0,e),unary(boolean.P1,e)),target=unary(polygon,X),g=set_in(Y,next),z=set_subset_witness(edgeTrace,target),h=term(boolean.And,g,set_in(z,edgeTrace));
  fol_fold_begin(&indexFold,indexed);
  Theorem nextDef=topology_opened(require_natural_successor(topology_state),topology_walk_count(X),topology_walk_count(X)),member=logic_rewrite(logic_extract(h,g),proof_congruence(sets.In,proof_refl(Y),nextDef));
  Theorem split=topology_exact_truth(topology_walk_set_truth("successor-membership",n,Y));
  Theorem cases=logic_rewrite(topology_matched(member,get_thm(split)->out),split);ThmBody choices=topology_application(get_thm(cases)->y,boolean.Or);Symbol alternatives[]={choices.x,choices.y};
  Theorem polyDef=topology_opened(polygon,X,X);ThmBody sum=topology_application(get_thm(polyDef)->f,sets.Union2);Theorem branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol local=term(boolean.And,h,alternatives[i]);Theorem value;
    if(!i)value=topology_implication("polygon-edge-step",X,Y,logic_and_right(logic_assume(local)));
    else {
      value=topology_guarded_argument(indexed,topology_matched(logic_and_right(logic_assume(local)),eq_value(Y,n)),X,true);
      value=topology_equal_chain(value,logic_from_truth(local,topology_truth("polygon-edge-close",X,Y)));
    }
    Theorem traceEq=fol_object_congruence(value,term(trace,unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)));
    Theorem change=topology_guarded_argument(sets.In,traceEq,z,true),onEdge=logic_eq_rewrite(topology_matched(logic_extract(local,set_in(z,edgeTrace)),topology_application(get_thm(change)->y,equality_axioms.Eq).x),change),part;
    if(!i) {
      Theorem included=topology_implication("walk-edge-in-trace",X,Y,logic_and_right(logic_assume(local)));ThmBody inclusion=topology_application(get_thm(included)->y,sets.Subset);
      part=topology_subset_member(z,inclusion.x,inclusion.y,included,topology_matched(onEdge,set_in(z,inclusion.x)));
    } else part=onEdge;
    part=topology_matched(part,set_in(z,i?sum.y:sum.x));
    Theorem united=logic_rewrite_reverse(logic_or_intro(part,set_in(z,i?sum.x:sum.y),i!=0),set_union2_membership(z,sum.x,sum.y));
    branches[i]=logic_rewrite_reverse(united,proof_congruence(sets.In,proof_refl(z),polyDef));
  }
  Theorem result=set_subset_intro(edgeTrace,target,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  fol_fold_end(&indexFold);topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}

static Theorem polygon_crossings_disjoint_move(void) {
  const char *deps[]={"polygon-edge-trace-contained","ray-crossing-disjoint-move","polygon-crossings-membership"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[12],coordinates[8],axis[3],named[3];topology_axis_scopes(folds,coordinates,axis);
  Symbol crossings=require_polygon_crossings(topology_state),indexed=require_polygon_edge(topology_state),polygon=require_polygon_trace(topology_state),trace=require_axis_trace(topology_state),ops[]={crossings,indexed,polygon};fol_prove_unary(polygon);
  for(unsigned i=0;i<3;++i)fol_fold_begin(named+i,ops[i]);
  Symbol a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),origins[]={a,b},setsAt[]={term(crossings,X,a),term(crossings,X,b)},boundary=unary(polygon,X),move=term(trace,a,b),challenge=definition_require(topology_state,&jordan_challenge("polygon-crossings-disjoint-move")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem same=logic_and_left(logic_assume(g)),disjoint=logic_rewrite(topology_matched(logic_and_right(logic_assume(g)),set_disjoint(boundary,move)),set_disjoint_symmetric(boundary,move)),subsets[2];
  for(unsigned i=0;i<2;++i) {
    Symbol z=set_subset_witness(setsAt[i],setsAt[1-i]),h=term(boolean.And,g,set_in(z,setsAt[i])),edge=term(indexed,X,z),edgeTrace=term(trace,unary(boolean.P0,edge),unary(boolean.P1,edge));
    Theorem source=topology_exact_truth(topology_truth("polygon-crossings-membership",X,term(boolean.Pair,z,origins[i]))),dest=topology_exact_truth(topology_truth("polygon-crossings-membership",X,term(boolean.Pair,z,origins[1-i])));
    Theorem parts=logic_rewrite(topology_matched(logic_and_right(logic_assume(h)),get_thm(source)->out),source),bound=logic_and_left(parts);
    Theorem included=topology_implication("polygon-edge-trace-contained",X,z,bound),law=set_disjoint_subset(move,boundary,edgeTrace);
    ThmBody inclusion=topology_application(get_thm(included)->y,sets.Subset);Theorem traceDef=proof_refl(edgeTrace);
    /* A loaded prerequisite can use a named cyclic trace, projected named
       endpoints, or expanded endpoints. Convert the representation explicitly;
       which definitions were loaded first must not change proof availability. */
    if(inclusion.x!=edgeTrace){
      if(inclusion.x==term(require_polygon_edge_trace(topology_state),X,z)){
        traceDef=topology_indexed_trace_definition(X,z);
        traceDef=proof_symm(topology_chain(traceDef,fol_equal(get_thm(traceDef)->f,edgeTrace)));
      }else{
        Theorem indexDef=topology_opened(indexed,X,z);
        traceDef=proof_congruence(trace,proof_diagonal_congruence(boolean.P0,indexDef),proof_diagonal_congruence(boolean.P1,indexDef));
        traceDef=topology_chain(traceDef,fol_equal(get_thm(traceDef)->f,inclusion.x));
      }
    }
    included=logic_rewrite(included,proof_congruence(sets.Subset,proof_symm(traceDef),fol_equal(inclusion.y,boundary)));
    Theorem apart=bool_implication_transitive(topology_matched(bool_implications_conjoin(logic_weaken(h,disjoint),included),get_thm(law)->x),law);
    apart=logic_rewrite(apart,set_disjoint_symmetric(move,edgeTrace));
    Theorem equal=topology_implication("ray-crossing-disjoint-move",edge,Y,bool_implications_conjoin(logic_weaken(h,same),apart));
    if(i)equal=logic_eq_symmetry(equal);
    Theorem ray=logic_eq_rewrite(topology_matched(logic_and_right(parts),topology_application(get_thm(equal)->y,equality_axioms.Eq).x),equal);
    Theorem member=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(bound,ray),get_thm(dest)->f),dest);
    subsets[i]=set_subset_intro(setsAt[i],setsAt[1-i],logic_curry(topology_matched(member,set_in(z,setsAt[1-i]))));
  }
  Theorem result=logic_rewrite(bool_implications_conjoin(subsets[0],subsets[1]),set_extensionality(setsAt[0],setsAt[1]));
  for(int i=2;i>=0;--i)fol_fold_end(named+i);
  topology_axis_end(folds,coordinates,axis);return result;
}
static Theorem polygon_parity_disjoint_move(void) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-crossings-disjoint-move"));
  Symbol parity=require_polygon_parity(topology_state),setParity=require_set_parity(topology_state),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y);
  Theorem law=topology_truth("polygon-crossings-disjoint-move",X,Y);ThmBody arrow=topology_application(get_thm(law)->f,boolean.Impl);
  Theorem equal=proof_as_application(law,boolean.Impl,arrow.x,arrow.y);
  FolFold named;fol_fold_begin(&named,setParity);
  Theorem result=fol_object_congruence(equal,unary(setParity,context.Bvar0));
  Theorem left=topology_opened(parity,X,a),right=topology_opened(parity,X,b);ThmBody sides=topology_application(get_thm(result)->y,equality_axioms.Eq);
  left=topology_chain(left,fol_equal(get_thm(left)->f,sides.x));right=topology_chain(right,fol_equal(get_thm(right)->f,sides.y));
  result=topology_equal_chain(topology_exact_under(arrow.x,left),topology_equal_chain(result,topology_exact_under(arrow.x,proof_symm(right))));
  fol_fold_end(&named);return result;
}

static Theorem polygon_crossings_single_loss(void) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-crossings-membership"));
  FolFold folds[12],named[3];topology_uniform_scopes(folds);
  Symbol crossings=require_polygon_crossings(topology_state),indexed=require_polygon_edge(topology_state),cross=require_ray_crossing(topology_state),ops[]={crossings,indexed,cross};
  for(unsigned i=0;i<3;++i)fol_fold_begin(named+i,ops[i]);
  Symbol w=boolean.P0,k=boolean.P1,a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),left=term(crossings,w,a),right=term(crossings,w,b),single=set_singleton(k),joined=set_union2(right,single),challenge=definition_require(topology_state,&jordan_challenge("polygon-crossings-single-loss")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),boundK=logic_and_left(given),rest=logic_and_right(given),firstK=logic_and_left(rest),all=logic_and_right(logic_and_right(rest)),subsets[2];
  Theorem atK=topology_exact_truth(topology_truth("polygon-crossings-membership",w,term(boolean.Pair,k,a)));
  Theorem memberK=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(boundK,firstK),get_thm(atK)->f),atK);
  for(unsigned direction=0;direction<2;++direction) {
    Symbol source=direction?joined:left,target=direction?left:joined,z=set_subset_witness(source,target),h=term(boolean.And,g,set_in(z,source)),same=eq_value(z,k),yes=term(boolean.And,h,same),no=term(boolean.And,h,unary(boolean.Not,same));
    Theorem cases=logic_from_truth(h,boolean_tautology(term(boolean.Or,same,unary(boolean.Not,same)),1,&same)),branches[2];
    if(!direction) {
      Theorem member=logic_rewrite_reverse(logic_and_right(logic_assume(yes)),set_singleton_membership(z,k));
      branches[0]=logic_rewrite_reverse(logic_or_intro(member,set_in(z,right),true),set_union2_membership(z,right,single));
    } else {
      Theorem change=topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(logic_assume(yes))),left,false);
      branches[0]=logic_eq_rewrite(topology_matched(logic_weaken(yes,memberK),topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
    }
    Theorem member=logic_extract(no,set_in(z,source));
    if(direction) {
      member=logic_rewrite(member,topology_chain(set_union2_membership(z,right,single),proof_congruence(boolean.Or,proof_refl(set_in(z,right)),set_singleton_membership(z,k))));
      Symbol atoms[]={set_in(z,right),same},premise=term(boolean.And,term(boolean.Or,atoms[0],same),unary(boolean.Not,same));
      Theorem rule=boolean_tautology(term(boolean.Impl,premise,atoms[0]),2,atoms);
      member=logic_apply(logic_from_truth(no,rule),topology_matched(bool_implications_conjoin(member,logic_and_right(logic_assume(no))),premise));
    }
    Theorem sourceDef=topology_exact_truth(topology_truth("polygon-crossings-membership",w,term(boolean.Pair,z,direction?b:a))),destDef=topology_exact_truth(topology_truth("polygon-crossings-membership",w,term(boolean.Pair,z,direction?a:b)));
    Theorem parts=logic_rewrite(topology_matched(member,get_thm(sourceDef)->out),sourceDef),bound=logic_and_left(parts),law=fol_all_eliminate(logic_weaken(no,all),z);
    law=logic_apply(law,topology_matched(bound,topology_application(get_thm(law)->y,boolean.Impl).x));
    law=logic_apply(law,topology_matched(logic_and_right(logic_assume(no)),topology_application(get_thm(law)->y,boolean.Impl).x));
    if(direction)law=logic_eq_symmetry(law);
    Theorem ray=logic_eq_rewrite(topology_matched(logic_and_right(parts),topology_application(get_thm(law)->y,equality_axioms.Eq).x),law);
    member=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(bound,ray),get_thm(destDef)->f),destDef);
    if(!direction)member=logic_rewrite_reverse(logic_or_intro(topology_matched(member,set_in(z,right)),set_in(z,single),false),set_union2_membership(z,right,single));
    branches[1]=topology_matched(member,set_in(z,target));
    subsets[direction]=set_subset_intro(source,target,logic_curry(logic_or_cases(cases,topology_matched(branches[0],set_in(z,target)),branches[1])));
  }
  Theorem result=logic_rewrite(bool_implications_conjoin(subsets[0],subsets[1]),set_extensionality(left,joined));
  for(int i=2;i>=0;--i)fol_fold_end(named+i);
  topology_uniform_end(folds);return result;
}

static Theorem polygon_parity_single_loss(void) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-crossings-single-loss"));require_topology_theorem(topology_state,jordan_challenge("polygon-crossings-finite"));
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-parity-insert"));
  Symbol w=boolean.P0,k=boolean.P1,a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),crossings=require_polygon_crossings(topology_state),parity=require_polygon_parity(topology_state),setParity=require_set_parity(topology_state),right=term(crossings,w,b);
  Theorem law=topology_truth("polygon-crossings-single-loss",X,Y);ThmBody arrow=topology_application(get_thm(law)->f,boolean.Impl);Symbol g=arrow.x,h=term(boolean.And,g,set_in(k,right));
  FolFold named;fol_fold_begin(&named,setParity);
  Theorem eq=proof_as_application(law,boolean.Impl,arrow.x,arrow.y),transport=fol_object_congruence(eq,unary(setParity,context.Bvar0));
  Theorem memberDef=topology_exact_truth(topology_truth("polygon-crossings-membership",w,term(boolean.Pair,k,b))),parts=logic_rewrite(topology_matched(logic_and_right(logic_assume(h)),get_thm(memberDef)->out),memberDef);
  Theorem notCross=logic_and_left(logic_and_right(logic_and_right(logic_assume(g))));
  Theorem absent=topology_negate_after_contradiction(logic_contradiction(logic_and_right(parts),topology_matched(logic_weaken(h,notCross),unary(boolean.Not,get_thm(logic_and_right(parts))->y)),boolean.False));
  Theorem finite=logic_from_truth(g,topology_truth("polygon-crossings-finite",w,b)),insert=topology_cardinal_truth("finite-parity-insert",right,k);ThmBody formula=topology_application(get_thm(insert)->f,boolean.Impl);
  Theorem toggled=logic_apply(logic_from_truth(g,insert),topology_matched(bool_implications_conjoin(finite,absent),formula.x));
  Theorem result=topology_equal_chain(transport,toggled);ThmBody sides=topology_application(get_thm(result)->y,equality_axioms.Eq);
  Theorem left=topology_opened(parity,w,a),rightDef=topology_opened(parity,w,b);
  left=topology_chain(left,fol_equal(get_thm(left)->f,sides.x));
  Theorem negRight=proof_diagonal_congruence(boolean.Not,rightDef);negRight=topology_chain(negRight,fol_equal(get_thm(negRight)->f,sides.y));
  result=topology_equal_chain(topology_exact_under(g,left),topology_equal_chain(result,topology_exact_under(g,proof_symm(negRight))));
  fol_fold_end(&named);return result;
}

static Theorem polygon_parity_isolated_crossing(void) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-parity-single-loss"));require_topology_theorem(topology_state,jordan_challenge("ray-crossing-disjoint-move"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11],named[6];topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol indexed=require_polygon_edge(topology_state),cross=require_ray_crossing(topology_state),parity=require_polygon_parity(topology_state),ops[]={indexed,cross,parity,sets.Disjoint,require_graph_apply(topology_state),require_polygon_edge_trace(topology_state)};
  for(unsigned i=0;i<6;++i)fol_fold_begin(named+i,ops[i]);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("polygon-parity-isolated-crossing")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),same=logic_and_left(given),rest=logic_and_right(given),bound=logic_and_left(rest),remaining=logic_and_right(rest),first=logic_and_left(remaining),tail=logic_and_right(remaining),absent=logic_and_left(tail),others=logic_and_right(tail);
  Theorem rule=topology_truth("polygon-parity-single-loss",X,Y);ThmBody arrow=topology_application(get_thm(rule)->f,boolean.Impl);
  ThmBody outer=topology_application(arrow.x,boolean.And),inner=topology_application(outer.y,boolean.And),last=topology_application(inner.y,boolean.And);Symbol all=last.y,z=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl),away=topology_application(at.y,boolean.Impl);Symbol h=term(boolean.And,g,at.x),local=term(boolean.And,h,away.x);
  Theorem atOther=fol_all_eliminate(logic_weaken(local,others),z);
  atOther=logic_apply(atOther,topology_matched(logic_extract(local,at.x),topology_application(get_thm(atOther)->y,boolean.Impl).x));
  atOther=logic_apply(atOther,topology_matched(logic_and_right(logic_assume(local)),topology_application(get_thm(atOther)->y,boolean.Impl).x));
  ThmBody disjoint=topology_application(get_thm(atOther)->y,sets.Disjoint);Theorem edgeDef=topology_opened(indexed,boolean.P0,z);
  Theorem traceDef=proof_congruence(require_axis_trace(topology_state),proof_diagonal_congruence(boolean.P0,edgeDef),proof_diagonal_congruence(boolean.P1,edgeDef));
  Theorem namedTrace=topology_opened(require_polygon_edge_trace(topology_state),boolean.P0,z);
  /* A registered indexed-edge constructor can leave these projections
     intact; otherwise specialization has already opened the edge pair. */
  if(get_thm(namedTrace)->f==get_thm(traceDef)->out)traceDef=proof_symm(namedTrace);
  else traceDef=topology_chain(traceDef,topology_chain(fol_equal(get_thm(traceDef)->f,get_thm(namedTrace)->f),proof_symm(namedTrace)));
  traceDef=topology_chain(traceDef,fol_equal(get_thm(traceDef)->f,disjoint.x));
  atOther=logic_rewrite(atOther,proof_congruence(sets.Disjoint,proof_symm(traceDef),proof_refl(disjoint.y)));
  Theorem equal=topology_implication("ray-crossing-disjoint-move",term(indexed,boolean.P0,z),Y,bool_implications_conjoin(logic_weaken(local,same),atOther));
  Theorem unchanged=fol_all_intro(all,logic_curry(logic_curry(topology_matched(equal,away.y))));
  Theorem assumptions=bool_implications_conjoin(bound,bool_implications_conjoin(first,bool_implications_conjoin(absent,unchanged)));
  Theorem result=logic_apply(logic_from_truth(g,rule),topology_matched(assumptions,arrow.x));
  for(int i=5;i>=0;--i)fol_fold_end(named+i);
  topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}

static Theorem vertical_ray_crossing_step(void) {
  require_topology_theorem(topology_state,jordan_challenge("ray-crossing-right-excluded"));
  require_complex_theorem(topology_state,complex_challenge("cpx-pair-real"));require_complex_theorem(topology_state,complex_challenge("cpx-pair-imag"));
  Symbol le=require_real_le(topology_state),lt=require_real_less(topology_state);
  real_comparison_inputs_normalized(topology_state,le,X,Y);real_comparison_inputs_normalized(topology_state,lt,X,Y);
  FolFold folds[12],coordinates[8];topology_coordinate_segment_scopes(folds,coordinates);
  Symbol pair=require_complex_pair(topology_state),cross=require_ray_crossing(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),l=unary(boolean.P0,boolean.P0),u=unary(boolean.P1,boolean.P0),c=boolean.P1,ab=unary(boolean.P0,Y),a=unary(boolean.P0,ab),b=unary(boolean.P1,ab),t=unary(boolean.P1,Y),p=term(pair,c,l),q=term(pair,c,u),left=term(pair,a,t),right=term(pair,b,t),edge=term(boolean.Pair,p,q),challenge=definition_require(topology_state,&jordan_challenge("vertical-ray-crossing-step")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),heights=logic_and_left(given),positions=logic_and_right(given);
  Theorem px=complex_equation(topology_state,"cpx-pair-real",c,l),qx=complex_equation(topology_state,"cpx-pair-real",c,u),py=complex_equation(topology_state,"cpx-pair-imag",c,l),qy=complex_equation(topology_state,"cpx-pair-imag",c,u),ax=complex_equation(topology_state,"cpx-pair-real",a,t),ay=complex_equation(topology_state,"cpx-pair-imag",a,t),bx=complex_equation(topology_state,"cpx-pair-real",b,t);
  Theorem same=topology_exact_under(g,topology_chain(px,proof_symm(qx)));
  Theorem lowerEq=topology_chain(proof_congruence(le,py,ay),real_comparison_inputs_normalized(topology_state,le,l,t)),upperEq=topology_chain(proof_congruence(lt,ay,qy),real_comparison_inputs_normalized(topology_state,lt,t,u)),sideEq=topology_chain(proof_congruence(lt,ax,px),real_comparison_inputs_normalized(topology_state,lt,a,c));
  Theorem lower=logic_rewrite_reverse(topology_matched(logic_and_left(heights),get_thm(lowerEq)->f),lowerEq),upper=logic_rewrite_reverse(topology_matched(logic_and_right(heights),get_thm(upperEq)->f),upperEq),side=logic_rewrite_reverse(topology_matched(logic_and_left(positions),get_thm(sideEq)->f),sideEq);
  Symbol descending=term(boolean.And,term(le,unary(im,q),unary(im,left)),term(lt,unary(im,left),unary(im,p)));
  Theorem levels=logic_or_intro(bool_implications_conjoin(lower,upper),descending,false),def=topology_opened(cross,edge,left);
  Theorem positive=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(same,bool_implications_conjoin(side,levels)),get_thm(def)->f),def);
  Theorem rightEq=topology_chain(proof_congruence(le,px,bx),real_comparison_inputs_normalized(topology_state,le,c,b)),past=logic_rewrite_reverse(topology_matched(logic_and_right(positions),get_thm(rightEq)->f),rightEq);
  Theorem negative=topology_implication("ray-crossing-right-excluded",edge,right,past),result=bool_implications_conjoin(positive,negative);
  (void)re;topology_coordinate_segment_end(folds,coordinates);return result;
}

static Theorem polygon_edge_first(void) {
  Symbol edge=require_polygon_edge(topology_state),apply=require_graph_apply(topology_state);
  Theorem def=topology_opened(edge,X,Y),first=proof_diagonal_congruence(boolean.P0,def);
  first=topology_chain(first,fol_equal(get_thm(first)->f,term(apply,X,Y)));
  return eq_introduce(first);
}
static Theorem polygon_edge_injective(void) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-edge-first"));require_topology_theorem(topology_state,jordan_challenge("vertex-simple-injective"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11],indexedFold;topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol edge=require_polygon_edge(topology_state),i=unary(boolean.P0,Y),j=unary(boolean.P1,Y),challenge=definition_require(topology_state,&jordan_challenge("polygon-edge-injective")->recipe);fol_fold_begin(&indexedFold,edge);
  ThmBody shape=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl),claim=topology_application(shape.y,boolean.Impl);Symbol g=shape.x,h=term(boolean.And,g,claim.x);
  Theorem equal=logic_and_right(logic_assume(h)),values=logic_eq_congruence(boolean.P0,equal,equal);
  Symbol apply=require_graph_apply(topology_state);Theorem first=proof_diagonal_congruence(boolean.P0,topology_opened(edge,X,i)),second=proof_diagonal_congruence(boolean.P0,topology_opened(edge,X,j));
  first=topology_chain(first,fol_equal(get_thm(first)->f,term(apply,X,i)));second=topology_chain(second,fol_equal(get_thm(second)->f,term(apply,X,j)));
  values=topology_equal_chain(topology_exact_under(h,proof_symm(first)),topology_equal_chain(values,topology_exact_under(h,second)));
  Theorem law=topology_implication("vertex-simple-injective",X,Y,logic_and_left(logic_assume(h)));
  Theorem result=logic_curry(logic_apply(law,topology_matched(values,topology_application(get_thm(law)->y,boolean.Impl).x)));
  fol_fold_end(&indexedFold);topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}

static Theorem simple_walk_no_reverse_edges(void) {
  require_topology_theorem(topology_state,jordan_challenge("vertex-simple-injective"));
  const char *deps[]={"nat-member","membership-asymmetric","successor-membership","ordinal-successor-comparison"};for(unsigned q=0;q<4;++q)require_set_theory_theorem(topology_state,set_theory_challenge(deps[q]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11];topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol n=topology_walk_count(X),i=unary(boolean.P0,Y),j=unary(boolean.P1,Y),next=require_natural_successor(topology_state),ni=unary(next,i),nj=unary(next,j),challenge=definition_require(topology_state,&jordan_challenge("simple-walk-no-reverse-edges")->recipe);ThmBody statement=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=statement.x,reversed=topology_application(statement.y,boolean.Not).x,h=term(boolean.And,g,reversed);
  Theorem given=logic_weaken(h,logic_assume(g)),simple=logic_and_left(given),bounds=logic_and_right(given),natural=topology_polygon_natural(simple),indices[]={logic_and_left(bounds),logic_and_right(bounds)},types[2],within[4];Symbol ids[]={i,j};
  for(unsigned q=0;q<2;++q) {
    indices[q]=topology_matched(indices[q],set_in(ids[q],n));
    types[q]=topology_walk_set_apply("nat-member",n,ids[q],bool_implications_conjoin(natural,indices[q]));
    within[2*q]=topology_walk_successor_member(n,ids[q],natural,logic_or_intro(indices[q],eq_value(ids[q],n),false));
    within[2*q+1]=topology_walk_next_member(n,ids[q],natural,indices[q]);
    for(unsigned r=0;r<2;++r)within[2*q+r]=logic_eq_rewrite(within[2*q+r],topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,natural),r?unary(next,ids[q]):ids[q],true));
  }
  Theorem values=logic_and_right(logic_assume(h)),laws[2];Symbol packs[]={term(boolean.Pair,i,nj),term(boolean.Pair,ni,j)};
  laws[0]=topology_implication("vertex-simple-injective",X,packs[0],bool_implications_conjoin(simple,bool_implications_conjoin(within[0],within[3])));
  laws[1]=topology_implication("vertex-simple-injective",X,packs[1],bool_implications_conjoin(simple,bool_implications_conjoin(within[1],within[2])));
  Theorem same[]={logic_apply(laws[0],topology_matched(logic_and_left(values),topology_application(get_thm(laws[0])->y,boolean.Impl).x)),logic_apply(laws[1],topology_matched(logic_and_right(values),topology_application(get_thm(laws[1])->y,boolean.Impl).x))};
  Theorem self[2];for(unsigned q=0;q<2;++q)self[q]=logic_eq_rewrite(topology_ordinal_self_successor_member(ids[q],h),topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(ids[q],types[q])),ids[q],true));
  Theorem ij=logic_eq_rewrite(self[0],topology_guarded_argument(sets.In,same[1],i,true)),ji=logic_eq_rewrite(self[1],topology_guarded_argument(sets.In,logic_eq_symmetry(same[0]),j,true));
  Theorem denied=logic_from_truth(h,topology_walk_set_truth("membership-asymmetric",i,j));
  Theorem result=topology_negate_after_contradiction(logic_contradiction(topology_matched(bool_implications_conjoin(ij,ji),term(boolean.And,set_in(i,j),set_in(j,i))),denied,boolean.False));
  topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}

/* Canonical endpoint pair for either branch of the cyclic index split. */
static Theorem cyclic_edge_pair(Symbol index,Theorem branch,bool last,Theorem natural) {
  Symbol g=get_thm(branch)->x,n=topology_walk_count(X),edge=require_polygon_edge(topology_state),apply=require_graph_apply(topology_state),normalized=unary(require_to_nat(topology_state),n);
  Theorem fixed=topology_walk_fixed_natural(n,natural);
  if(!last) {
    Theorem member=logic_eq_rewrite(topology_matched(branch,set_in(index,n)),topology_guarded_argument(sets.In,logic_eq_symmetry(fixed),index,true));
    Theorem result=topology_implication("polygon-edge-step",X,index,member),def=topology_opened(edge,X,index);ThmBody sides=topology_application(get_thm(result)->y,equality_axioms.Eq);
    /* A stored step theorem may already retain the named edge. Only bridge
       its unfolded form when that is actually the left endpoint. */
    if(sides.x==term(edge,X,index))return result;
    def=topology_chain(def,fol_equal(get_thm(def)->f,sides.x));return topology_equal_chain(topology_exact_under(g,def),result);
  }
  Theorem same=topology_equal_chain(topology_matched(branch,eq_value(index,n)),logic_eq_symmetry(fixed));
  Theorem result=topology_guarded_argument(edge,same,X,true);
  result=topology_equal_chain(result,logic_from_truth(g,topology_truth("polygon-edge-close",X,Y)));
  Theorem end=topology_polygon_last_value(natural),start=topology_opened(require_walk_start(topology_state),X,X);start=topology_chain(start,fol_equal(get_thm(start)->f,term(apply,X,boolean.False)));
  result=topology_equal_chain(result,logic_eq_congruence(boolean.Pair,end,topology_exact_under(g,start)));
  (void)normalized;return result;
}
static Theorem reverse_endpoint_transport(Theorem a,Theorem b) {
  Theorem a0=logic_eq_congruence(boolean.P0,a,a),a1=logic_eq_congruence(boolean.P1,a,a),b0=logic_eq_congruence(boolean.P0,b,b),b1=logic_eq_congruence(boolean.P1,b,b);
  return logic_eq_congruence(boolean.And,logic_eq_congruence(equality_axioms.Eq,a0,b1),logic_eq_congruence(equality_axioms.Eq,a1,b0));
}
static Theorem polygon_edge_unoriented_injective(void) {
  const char *deps[]={"vertex-simple-injective","simple-walk-no-reverse-edges","simple-walk-closing-distinct","polygon-edge-step","polygon-edge-close"};for(unsigned q=0;q<5;++q)require_topology_theorem(topology_state,jordan_challenge(deps[q]));
  require_set_theory_theorem(topology_state,set_theory_challenge("successor-membership"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11],named[2];topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol edge=require_polygon_edge(topology_state),sameOp=require_same_grid_edge(topology_state),i=unary(boolean.P0,Y),j=unary(boolean.P1,Y),n=topology_walk_count(X);fol_fold_begin(named,edge);fol_fold_begin(named+1,sameOp);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("polygon-edge-unoriented-injective")->recipe);ThmBody form=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl),arrow=topology_application(form.y,boolean.Impl);Symbol g=form.x,h=term(boolean.And,g,arrow.x),target=eq_value(i,j);
  Theorem given=logic_weaken(h,logic_assume(g)),simple=logic_and_left(given),rest=logic_and_right(given),one=logic_and_left(rest),bounds=logic_and_right(rest),natural=topology_polygon_natural(simple),cases=logic_rewrite(logic_and_right(logic_assume(h)),topology_opened(sameOp,term(edge,X,i),term(edge,X,j)));
  ThmBody alternatives=topology_application(get_thm(cases)->y,boolean.Or);Symbol direct=term(boolean.And,h,alternatives.x),reverse=term(boolean.And,h,alternatives.y);
  Theorem valueEq=logic_and_left(logic_and_right(logic_assume(direct))),first=proof_diagonal_congruence(boolean.P0,topology_opened(edge,X,i)),second=proof_diagonal_congruence(boolean.P0,topology_opened(edge,X,j));
  valueEq=topology_equal_chain(topology_exact_under(direct,proof_symm(first)),topology_equal_chain(valueEq,topology_exact_under(direct,second)));
  Theorem inject=topology_implication("vertex-simple-injective",X,Y,bool_implications_conjoin(logic_weaken(direct,simple),logic_weaken(direct,bounds)));
  Theorem forward=logic_apply(inject,topology_matched(valueEq,topology_application(get_thm(inject)->y,boolean.Impl).x));
  Theorem split[2];Symbol ids[]={i,j};for(unsigned q=0;q<2;++q) {
    Theorem member=logic_weaken(reverse,q?logic_and_right(bounds):logic_and_left(bounds)),law=topology_exact_truth(topology_walk_set_truth("successor-membership",n,ids[q]));split[q]=logic_rewrite(topology_matched(member,get_thm(law)->out),law);
  }
  ThmBody icases=topology_application(get_thm(split[0])->y,boolean.Or),jcases=topology_application(get_thm(split[1])->y,boolean.Or);Symbol options[2][2]={{icases.x,icases.y},{jcases.x,jcases.y}};Theorem outer[2];
  for(unsigned a=0;a<2;++a) {
    Symbol ig=term(boolean.And,reverse,options[0][a]);Theorem inner[2];
    for(unsigned b=0;b<2;++b) {
      Symbol local=term(boolean.And,ig,options[1][b]);Theorem ib=logic_extract(local,options[0][a]),jb=logic_and_right(logic_assume(local));
      if(a&&b) {inner[b]=topology_equal_chain(ib,logic_eq_symmetry(jb));continue;}
      Theorem pairs[2]={cyclic_edge_pair(i,ib,a,logic_weaken(local,natural)),cyclic_edge_pair(j,jb,b,logic_weaken(local,natural))};
      Theorem transport=reverse_endpoint_transport(pairs[0],pairs[1]),reversed=logic_eq_rewrite(topology_matched(logic_extract(local,alternatives.y),topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport),denied;
      if(!a&&!b)denied=topology_implication("simple-walk-no-reverse-edges",X,Y,bool_implications_conjoin(logic_weaken(local,simple),bool_implications_conjoin(ib,jb)));
      else {
        Symbol index=a?j:i;Theorem member=a?jb:ib;
        Theorem law=topology_implication("simple-walk-closing-distinct",X,index,bool_implications_conjoin(logic_weaken(local,simple),bool_implications_conjoin(logic_weaken(local,one),member)));denied=logic_and_right(law);
        if(a)reversed=bool_implications_conjoin(logic_eq_symmetry(logic_and_right(reversed)),logic_eq_symmetry(logic_and_left(reversed)));
      }
      inner[b]=logic_contradiction(topology_matched(reversed,topology_application(get_thm(denied)->y,boolean.Not).x),denied,target);
    }
    outer[a]=logic_or_cases(logic_weaken(ig,split[1]),inner[0],inner[1]);
  }
  Theorem backward=logic_or_cases(split[0],outer[0],outer[1]),result=logic_curry(logic_or_cases(cases,topology_matched(forward,target),topology_matched(backward,target)));
  fol_fold_end(named+1);fol_fold_end(named);topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}

/* Transfer geometric intersection control to the cyclic index interface. */
static Theorem polygon_indexed_intersection(void) {
  const char *deps[]={"polygon-edge-unoriented-injective","grid-polygon-indexed-edges","grid-edges-distinct-intersection"};for(unsigned k=0;k<3;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11],named[3];topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol indexed=require_polygon_edge(topology_state),trace=require_polygon_edge_trace(topology_state),same=require_same_grid_edge(topology_state),ops[]={indexed,trace,same};for(unsigned k=0;k<3;++k)fol_fold_begin(named+k,ops[k]);
  Symbol grid=unary(boolean.P0,Y),indices=unary(boolean.P1,Y),i=unary(boolean.P0,indices),j=unary(boolean.P1,indices),a=term(indexed,X,i),b=term(indexed,X,j),challenge=definition_require(topology_state,&jordan_challenge("polygon-indexed-intersection")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),polygon=logic_and_left(given),rest=logic_and_right(given),bounds=logic_and_left(rest),different=logic_and_right(rest),parts=logic_rewrite(polygon,topology_opened(require_grid_polygon(topology_state),X,grid)),simple=logic_and_left(parts),one=logic_and_right(logic_and_right(logic_and_right(parts))),natural=topology_polygon_natural(simple);
  Theorem original[]={logic_and_left(bounds),logic_and_right(bounds)},ordinal[2],edges[2];Symbol ids[]={i,j};
  Theorem all=topology_implication("grid-polygon-indexed-edges",X,grid,polygon);
  for(unsigned k=0;k<2;++k) {
    Theorem at=fol_all_eliminate(all,ids[k]);edges[k]=logic_apply(at,topology_matched(original[k],topology_application(get_thm(at)->y,boolean.Impl).x));
    ordinal[k]=logic_eq_rewrite(topology_matched(original[k],set_in(ids[k],unary(require_natural_successor(topology_state),topology_walk_count(X)))),topology_guarded_argument(sets.In,topology_walk_next_as_successor(topology_walk_count(X),natural),ids[k],true));
  }
  Theorem uniqueness=topology_implication("polygon-edge-unoriented-injective",X,indices,bool_implications_conjoin(simple,bool_implications_conjoin(one,bool_implications_conjoin(ordinal[0],ordinal[1]))));
  Theorem sameDef=topology_opened(same,a,b);ThmBody options=topology_application(get_thm(sameDef)->f,boolean.Or);Symbol alternatives[]={options.x,options.y};Theorem denied[2];
  for(unsigned k=0;k<2;++k) {
    Symbol h=term(boolean.And,g,alternatives[k]);Theorem choice=logic_or_intro(logic_and_right(logic_assume(h)),alternatives[1-k],k!=0);
    choice=logic_rewrite_reverse(topology_matched(choice,get_thm(sameDef)->f),sameDef);
    Theorem equal=logic_apply(logic_weaken(h,uniqueness),topology_matched(choice,topology_application(get_thm(uniqueness)->y,boolean.Impl).x));
    denied[k]=topology_negate_after_contradiction(logic_contradiction(topology_matched(equal,topology_application(get_thm(different)->y,boolean.Not).x),logic_weaken(h,different),boolean.False));
  }
  Theorem result=topology_implication("grid-edges-distinct-intersection",term(boolean.Pair,a,b),grid,bool_implications_conjoin(bool_implications_conjoin(edges[0],edges[1]),bool_implications_conjoin(denied[0],denied[1])));
  /* Named traces keep later quantified isolation predicates compact. */
  ThmBody inclusion=topology_application(get_thm(result)->y,sets.Subset);Theorem def[2];
  for(unsigned k=0;k<2;++k)def[k]=topology_indexed_trace_definition(X,ids[k]);
  Theorem intersection=proof_congruence(require_intersection(topology_state),def[0],def[1]);intersection=topology_chain(intersection,fol_equal(get_thm(intersection)->f,inclusion.x));
  result=logic_rewrite(result,proof_congruence(sets.Subset,proof_symm(intersection),proof_refl(inclusion.y)));
  for(int k=2;k>=0;--k)fol_fold_end(named+k);
  topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}

static Theorem polygon_indexed_interior_disjoint(void) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-indexed-intersection"));require_topology_theorem(topology_state,jordan_challenge("edge-interior-membership"));
  FolFold folds[12],coordinates[8],axis[3],walk[6],more[6],extra[11],named[3];topology_polygon_scopes(folds,coordinates,axis,walk,more,extra);
  Symbol indexed=require_polygon_edge(topology_state),trace=require_polygon_edge_trace(topology_state),interior=require_grid_edge_interior(topology_state),ops[]={indexed,trace,interior};
  fol_prove_unary(interior);proof_recipes_add_constructor(interior);
  for(unsigned k=0;k<3;++k)fol_fold_begin(named+k,ops[k]);
  Symbol indices=unary(boolean.P1,Y),i=unary(boolean.P0,indices),j=unary(boolean.P1,indices),edge=term(indexed,X,j),left=term(trace,X,i),right=unary(interior,edge),other=term(trace,X,j),ends=term(sets.Upair,unary(boolean.P0,edge),unary(boolean.P1,edge));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("polygon-indexed-interior-disjoint")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem intersection=topology_implication("polygon-indexed-intersection",X,Y,logic_assume(g)),def=set_disjoint_definition(left,right);Symbol all=get_thm(def)->f,p=fol_witness(all,false),h=term(boolean.And,g,set_in(p,left)),local=term(boolean.And,h,set_in(p,right));
  Theorem membership=topology_exact_truth(topology_truth("edge-interior-membership",edge,p));
  Theorem parts=logic_rewrite(topology_matched(logic_and_right(logic_assume(local)),get_thm(membership)->out),membership);
  Theorem traceDef=topology_indexed_trace_definition(X,j);
  Theorem member=logic_rewrite_reverse(topology_matched(logic_and_left(parts),set_in(p,get_thm(traceDef)->f)),proof_congruence(sets.In,proof_refl(p),traceDef));
  Theorem both=logic_rewrite_reverse(bool_implications_conjoin(logic_extract(local,set_in(p,left)),member),set_intersection_membership(p,left,other));
  Theorem endpoint=topology_subset_member(p,set_intersect2(left,other),ends,topology_matched(logic_weaken(local,intersection),set_subset(set_intersect2(left,other),ends)),both);
  Theorem absent=topology_negate_after_contradiction(logic_contradiction(endpoint,topology_matched(logic_and_right(parts),unary(boolean.Not,set_in(p,ends))),boolean.False));
  Theorem result=logic_rewrite_reverse(fol_all_intro(all,logic_curry(absent)),def);
  for(int k=2;k>=0;--k)fol_fold_end(named+k);
  topology_polygon_end_scopes(folds,coordinates,axis,walk,more,extra);return result;
}

TopologyDerivation topology_crossings_derivation(const char *name) {
  if(!strcmp(name,"ray-crossing-symmetric"))return ray_crossing_symmetric;
  if(!strcmp(name,"polygon-edge-close"))return polygon_edge_close;
  if(!strcmp(name,"polygon-edge-step"))return polygon_edge_step;
  if(!strcmp(name,"grid-polygon-indexed-edges"))return grid_polygon_indexed_edges;
  if(!strcmp(name,"polygon-crossings-finite"))return polygon_crossings_finite;
  if(!strcmp(name,"polygon-indexed-interior-disjoint"))return polygon_indexed_interior_disjoint;
  if(!strcmp(name,"polygon-indexed-intersection"))return polygon_indexed_intersection;
  if(!strcmp(name,"polygon-edge-unoriented-injective"))return polygon_edge_unoriented_injective;
  if(!strcmp(name,"simple-walk-no-reverse-edges"))return simple_walk_no_reverse_edges;
  if(!strcmp(name,"polygon-edge-first"))return polygon_edge_first;
  if(!strcmp(name,"polygon-edge-injective"))return polygon_edge_injective;
  if(!strcmp(name,"vertical-ray-crossing-step"))return vertical_ray_crossing_step;
  if(!strcmp(name,"polygon-parity-isolated-crossing"))return polygon_parity_isolated_crossing;
  if(!strcmp(name,"polygon-parity-single-loss"))return polygon_parity_single_loss;
  if(!strcmp(name,"polygon-crossings-single-loss"))return polygon_crossings_single_loss;
  if(!strcmp(name,"polygon-crossings-disjoint-move"))return polygon_crossings_disjoint_move;
  if(!strcmp(name,"polygon-parity-disjoint-move"))return polygon_parity_disjoint_move;
  if(!strcmp(name,"polygon-edge-trace-contained"))return polygon_edge_trace_contained;
  if(!strcmp(name,"ray-crossing-disjoint-move"))return ray_crossing_disjoint_move;
  if(!strcmp(name,"ray-crossing-lost-intersection"))return ray_crossing_lost_intersection;
  if(!strcmp(name,"ray-crossing-trace"))return ray_crossing_trace;
  if(!strcmp(name,"ray-crossing-lost"))return ray_crossing_lost;
  if(!strcmp(name,"ray-crossing-rightward"))return ray_crossing_rightward;
  if(!strcmp(name,"polygon-crossings-rightward"))return polygon_crossings_rightward;
  if(!strcmp(name,"ray-crossing-horizontal-excluded"))return ray_crossing_horizontal_excluded;
  if(!strcmp(name,"ray-crossing-right-excluded"))return ray_crossing_right_excluded;
  if(!strcmp(name,"ray-crossing-origin-invariant"))return ray_crossing_origin_invariant;
  if(!strcmp(name,"polygon-crossings-membership"))return polygon_crossings_membership;
  if(!strcmp(name,"polygon-parity-rounded"))return polygon_parity_rounded;
  return NULL;
}
