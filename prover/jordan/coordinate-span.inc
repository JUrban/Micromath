#include "definitions/jordan/complementary-arcs.h"
#include "definitions/jordan/subarcs.h"
/* A complementary pair of arcs cannot lie on a coordinate line. Only
 * connectedness, IVT, and their exact endpoint intersection enter this proof. */
static const char *nonflat_name(bool imaginary) {return imaginary?"arc-decomposition-not-horizontal":"arc-decomposition-not-vertical";}
static Theorem flat_coordinate(Symbol point,Symbol whole,Theorem member,Theorem flat) {
  (void)whole;return fol_apply_bounded(fol_all_eliminate(flat,point),member,NULL);
}
static Theorem flat_points_equal(bool fixedImaginary,Symbol a,Symbol b,Theorem am,Theorem bm,Theorem fixed,Theorem varying) {
  return topology_implication("complex-coordinate-equality",a,b,bool_implications_conjoin(bool_implications_conjoin(am,bm),fixedImaginary?bool_implications_conjoin(varying,fixed):bool_implications_conjoin(fixed,varying)));
}
static void nonflat_scopes(FolFold base[12],FolFold extra[14],FolFold named[7]) {
  intermediate_scopes(base,extra);
  FolOperator ops[]={{require_arc_decomposition(topology_state),0,2},{require_plane_arc(topology_state),0,1},{require_curve_image(topology_state),0,1},{require_simple_closed_curve(topology_state),0,1},{require_coordinate_extrema(topology_state),0,2},{require_real_mul(topology_state),0,2},{require_real_inv(topology_state),0,1}};
  fol_operators_begin(named,7,ops);
}
static void nonflat_end(FolFold base[12],FolFold extra[14],FolFold named[7]) {fol_operators_end(named,7);intermediate_end(base,extra);}
static Theorem arc_decomposition_nonflat(bool fixedImaginary) {
  const char *deps[]={"arc-endpoints-distinct","curve-endpoints","continuous-curve-image","complex-coordinate-equality","real-midpoint-bounds"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_topology_theorem(topology_state,jordan_challenge(coordinate_ivt_name(!fixedImaginary)));coordinate_order_prepare();
  FolFold base[12],extra[14],named[7];nonflat_scopes(base,extra,named);
  ThmBody law=intermediate_law(nonflat_name(fixedImaginary));Symbol g=law.x,record=unary(boolean.P0,Y),arcs[]={unary(boolean.P0,record),unary(boolean.P1,record)},apply=require_graph_apply(topology_state),image=require_curve_image(topology_state);
  Symbol traces[]={unary(image,arcs[0]),unary(image,arcs[1])},p=term(apply,arcs[0],boolean.False),q=term(apply,arcs[0],boolean.True),complexes=require_complex_set(topology_state);
  Theorem given=logic_assume(g),flat=logic_and_right(given),data=fol_rewrite(logic_and_left(given),topology_opened(require_arc_decomposition(topology_state),X,record));
  Theorem arcFacts=logic_and_left(data),tail=logic_and_right(data),ends=logic_and_left(tail),cover=logic_and_left(logic_and_right(tail)),contact=logic_and_right(logic_and_right(tail));
  Theorem arcsGiven[]={logic_and_left(arcFacts),logic_and_right(arcFacts)},connected[2],typed[2],inside[2],members[2][2];
  for(unsigned i=0;i<2;++i) {
    Theorem cont=logic_and_left(fol_rewrite(arcsGiven[i],topology_opened(require_plane_arc(topology_state),arcs[i],arcs[i])));
    connected[i]=topology_implication("continuous-curve-image",arcs[i],arcs[i],cont);
    typed[i]=logic_and_left(fol_rewrite(connected[i],topology_opened(require_plane_connected(topology_state),traces[i],traces[i])));
    Theorem sub=logic_from_truth(g,union_subset_side(traces[0],traces[1],i));
    inside[i]=fol_eq_rewrite_bounded(sub,topology_guarded_argument(sets.Subset,cover,traces[i],true),NULL);
    Theorem endFacts=logic_from_truth(g,topology_truth("curve-endpoints",arcs[i],arcs[i]));
    members[i][0]=logic_and_left(endFacts);members[i][1]=logic_and_right(endFacts);
    if(i) {
      Theorem first=fol_eq_rewrite_bounded(members[i][0],topology_guarded_argument(sets.In,logic_and_left(ends),traces[i],false),NULL);
      Theorem last=fol_eq_rewrite_bounded(members[i][1],topology_guarded_argument(sets.In,logic_and_right(ends),traces[i],false),NULL);
      members[i][0]=last;members[i][1]=first;
    }
  }
  Theorem pm=topology_subset_member(p,traces[0],X,inside[0],members[0][0]),qm=topology_subset_member(q,traces[0],X,inside[0],members[0][1]);
  Theorem fixed=topology_equal_chain(flat_coordinate(p,X,pm,flat),logic_eq_symmetry(flat_coordinate(q,X,qm,flat)));
  Theorem pc=topology_subset_member(p,traces[0],complexes,typed[0],members[0][0]),qc=topology_subset_member(q,traces[0],complexes,typed[0],members[0][1]);
  Theorem distinct=topology_implication("arc-endpoints-distinct",arcs[0],arcs[0],arcsGiven[0]);
  distinct=topology_matched(distinct,unary(boolean.Not,eq_value(p,q)));
  Symbol a=observed_coordinate(!fixedImaginary,p),b=observed_coordinate(!fixedImaginary,q),same=eq_value(a,b),bad=term(boolean.And,g,same);
  Theorem equal=flat_points_equal(fixedImaginary,p,q,logic_weaken(bad,pc),logic_weaken(bad,qc),logic_weaken(bad,fixed),logic_and_right(logic_assume(bad)));
  Theorem ne=topology_negate_after_contradiction(logic_contradiction(equal,logic_weaken(bad,distinct),boolean.False));
  Theorem order=intermediate_unequal_order(a,b,observed_real(!fixedImaginary,p,g),observed_real(!fixedImaginary,q,g),ne),cases[2];
  Symbol lt=require_real_less(topology_state),add=require_real_add(topology_state),mul=require_real_mul(topology_state),inv=require_real_inv(topology_state),values[]={a,b},points[]={p,q};
  for(unsigned orientation=0;orientation<2;++orientation) {
    Symbol lo=values[orientation],hi=values[1-orientation],h=term(boolean.And,g,term(lt,lo,hi));
    Theorem middle=topology_implication("real-midpoint-bounds",lo,hi,logic_and_right(logic_assume(h)));
    Symbol mean=term(mul,term(add,lo,hi),unary(inv,term(add,boolean.True,boolean.True))),env=term(boolean.Pair,mean,term(boolean.Pair,points[orientation],points[1-orientation])),witness[2];Theorem at[2],wc[2],sameFixed[2];
    for(unsigned i=0;i<2;++i) {
      Theorem premise=bool_implications_conjoin(logic_weaken(h,connected[i]),bool_implications_conjoin(logic_and_left(middle),bool_implications_conjoin(bool_implications_conjoin(logic_weaken(h,members[i][orientation]),logic_weaken(h,members[i][1-orientation])),logic_and_right(middle))));
      Theorem ex=topology_implication(coordinate_ivt_name(!fixedImaginary),traces[i],env,premise);
      witness[i]=fol_witness(get_thm(ex)->y,true);at[i]=fol_exists_eliminate(ex);
      wc[i]=topology_subset_member(witness[i],traces[i],complexes,logic_weaken(h,typed[i]),logic_and_left(at[i]));
      Theorem wm=topology_subset_member(witness[i],traces[i],X,logic_weaken(h,inside[i]),logic_and_left(at[i]));
      sameFixed[i]=flat_coordinate(witness[i],X,wm,logic_weaken(h,flat));
    }
    Theorem sameCoordinate=topology_equal_chain(logic_and_right(at[0]),logic_eq_symmetry(logic_and_right(at[1])));
    Theorem coincident=flat_points_equal(fixedImaginary,witness[0],witness[1],wc[0],wc[1],topology_equal_chain(sameFixed[0],logic_eq_symmetry(sameFixed[1])),sameCoordinate);
    Theorem second=fol_eq_rewrite_bounded(logic_and_left(at[1]),topology_guarded_argument(sets.In,logic_eq_symmetry(coincident),traces[1],false),NULL);
    Theorem both=fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(at[0]),second),set_intersection_membership(witness[0],traces[0],traces[1]));
    both=fol_eq_rewrite_bounded(both,topology_guarded_argument(sets.In,logic_weaken(h,contact),witness[0],true),NULL);
    Theorem endpoint=fol_rewrite(both,set_upair_membership(witness[0],p,q)),contradictions[2];
    for(unsigned i=0;i<2;++i) {
      Symbol k=term(boolean.And,h,eq_value(witness[0],points[i]));
      Theorem projected=fol_object_congruence(logic_and_right(logic_assume(k)),observed_coordinate(!fixedImaginary,context.Bvar0));
      Theorem equalMean=topology_equal_chain(logic_eq_symmetry(projected),logic_weaken(k,logic_and_right(at[0])));
      Theorem neq=topology_strict_unequal(i==orientation?lo:mean,i==orientation?mean:hi,logic_weaken(k,i==orientation?logic_and_left(logic_and_right(middle)):logic_and_right(logic_and_right(middle))));
      if(i!=orientation)equalMean=logic_eq_symmetry(equalMean);
      contradictions[i]=logic_contradiction(equalMean,neq,boolean.False);
    }
    cases[orientation]=logic_or_cases(endpoint,contradictions[0],contradictions[1]);
  }
  Theorem result=logic_or_cases(order,cases[0],cases[1]);nonflat_end(base,extra,named);return result;
}
static Theorem arc_decomposition_not_horizontal(void){return arc_decomposition_nonflat(true);}
static Theorem arc_decomposition_not_vertical(void){return arc_decomposition_nonflat(false);}
static Theorem closed_curve_positive_span(void) {
  const char *deps[]={"arc-decomposition-not-horizontal","arc-decomposition-not-vertical","closed-curve-two-arcs","unit-midpoint"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  coordinate_order_prepare();real_one_positive(topology_state);
  FolFold base[12],extra[14],named[7],subfold[2];nonflat_scopes(base,extra,named);
  FolOperator ops[]={{require_subarc(topology_state),0,2},{require_wrapped_subarc(topology_state),0,2}};fol_operators_begin(subfold,2,ops);
  ThmBody law=intermediate_law("closed-curve-positive-span");Symbol g=law.x,whole=unary(require_curve_image(topology_state),X),half=unary(require_real_inv(topology_state),term(require_real_add(topology_state),boolean.True,boolean.True)),z=boolean.False,lt=require_real_less(topology_state),le=require_real_le(topology_state);
  Theorem given=logic_assume(g),simple=topology_matched(logic_and_left(given),unary(require_simple_closed_curve(topology_state),X)),bounds=fol_rewrite(logic_and_right(given),topology_opened(require_coordinate_extrema(topology_state),whole,Y));
  Theorem middle=logic_from_truth(g,topology_truth("unit-midpoint",X,Y));
  Theorem hr=logic_and_left(middle),hp=logic_and_right(middle),hpos=logic_and_left(hp),hbelow=logic_and_left(logic_and_right(hp));
  /* Use one fixed decomposition; no extremum preimage selection is needed. */
  Theorem zeroHalf=subarc_half_intro(z,subarc_real_constant(z,g),logic_from_truth(g,le_reflexive(z)),logic_from_truth(g,real_one_positive(topology_state)));
  Theorem halfMember=subarc_half_intro(half,hr,topology_strict_to_weak(z,half,hpos),hbelow);
  Symbol env=term(boolean.Pair,z,half),arcs=term(boolean.Pair,term(require_subarc(topology_state),X,env),term(require_wrapped_subarc(topology_state),X,env));
  Theorem decomp=topology_implication("closed-curve-two-arcs",X,env,bool_implications_conjoin(simple,bool_implications_conjoin(bool_implications_conjoin(zeroHalf,halfMember),hpos)));
  Theorem allBounds=logic_and_right(logic_and_right(bounds)),answers[2];
  for(unsigned axis=0;axis<2;++axis) {
    Symbol pair=unary(axis?boolean.P1:boolean.P0,Y),loPoint=unary(boolean.P0,pair),hiPoint=unary(boolean.P1,pair),lo=observed_coordinate(axis,loPoint),hi=observed_coordinate(axis,hiPoint),target=term(lt,lo,hi),bad=term(boolean.And,g,unary(boolean.Not,target));
    Theorem reverse=fol_rewrite(logic_and_right(logic_assume(bad)),proof_diagonal_congruence(boolean.Not,topology_opened(lt,lo,hi)));
    Symbol rev=term(le,hi,lo);reverse=fol_rewrite(reverse,boolean_equation(unary(boolean.Not,unary(boolean.Not,rev)),rev,1,&rev));
    Symbol flat=quant_all_implies(set_in(context.Bvar0,ctx_lift(whole)),eq_value(observed_coordinate(axis,context.Bvar0),ctx_lift(lo))),w=fol_witness(flat,false),h=term(boolean.And,bad,set_in(w,whole)),c=observed_coordinate(axis,w);
    Theorem ranges=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,allBounds),w),logic_and_right(logic_assume(h)),NULL);ranges=axis?logic_and_right(ranges):logic_and_left(ranges);
    Theorem upper=topology_transitive(c,hi,lo,logic_and_right(ranges),logic_weaken(h,reverse));
    Theorem equal=subarc_antisymmetric(c,lo,observed_real(axis,w,h),observed_real(axis,loPoint,h),upper,logic_and_left(ranges));
    Theorem every=fol_all_intro(flat,logic_curry(equal));
    Theorem impossible=topology_implication(nonflat_name(axis),whole,term(boolean.Pair,arcs,lo),bool_implications_conjoin(logic_weaken(bad,decomp),every));
    Theorem notNot=topology_negate_after_contradiction(impossible);
    answers[axis]=fol_rewrite(notNot,boolean_equation(unary(boolean.Not,unary(boolean.Not,target)),target,1,&target));
  }
  Theorem result=bool_implications_conjoin(answers[0],answers[1]);fol_operators_end(subfold,2);nonflat_end(base,extra,named);return result;
}
