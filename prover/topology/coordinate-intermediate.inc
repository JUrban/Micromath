#include "prover/jordan/subarc-internal.h"
/* The half-plane proof already used by rectangle closedness is now a stored
 * interface: IVT applications do not rebuild its metric neighborhoods. */
static void coordinate_order_prepare(void) {
  const char *rd[]={"real-sub-valid","real-add-assoc","real-add-comm","real-add-inverse","real-add-zero","real-neg-add","real-neg-valid","real-le-transitive","real-le-linear","real-le-antisymmetric"};
  for(unsigned i=0;i<sizeof rd/sizeof *rd;++i)require_real_theorem(topology_state,real_challenge(rd[i]));
  (void)real_order_negated(topology_state,X,Y,logic_assume(term(require_real_le(topology_state),X,Y)));
}
static void intermediate_scopes(FolFold base[12],FolFold extra[14]) {
  topology_uniform_scopes(base);
  FolOperator ops[]={{require_complex_real_part(topology_state),0,1},{require_complex_imag_part(topology_state),0,1},{require_plane_connected(topology_state),0,1},{require_plane_open(topology_state),0,1},{require_plane_open_in(topology_state),0,2},{require_intersection(topology_state),0,2},{require_select(topology_state),2,2},{sets.Disjoint,0,2},{require_right_halfplane(topology_state),0,1},{require_left_halfplane(topology_state),0,1},{require_upper_halfplane(topology_state),0,1},{require_lower_halfplane(topology_state),0,1},{require_real_neg(topology_state),0,1},{require_real_add(topology_state),0,2}};
  fol_operators_begin(extra,14,ops);
}
static void intermediate_end(FolFold base[12],FolFold extra[14]) {fol_operators_end(extra,14);topology_uniform_end(base);}
static Theorem coordinate_halfplane_open(unsigned direction) {
  require_topology_theorem(topology_state,jordan_challenge("ball-point-coordinates"));coordinate_order_prepare();
  FolFold base[12],extra[14];intermediate_scopes(base,extra);
  Theorem result=halfplane_open(direction,X);intermediate_end(base,extra);return result;
}
static Theorem right_halfplane_open(void){return coordinate_halfplane_open(0);}
static Theorem left_halfplane_open(void){return coordinate_halfplane_open(1);}
static Theorem upper_halfplane_open(void){return coordinate_halfplane_open(2);}
static Theorem lower_halfplane_open(void){return coordinate_halfplane_open(3);}
static const char *coordinate_ivt_name(bool imaginary) {return imaginary?"connected-imag-intermediate":"connected-real-intermediate";}
static Symbol observed_coordinate(bool imaginary,Symbol p) {return unary(imaginary?require_complex_imag_part(topology_state):require_complex_real_part(topology_state),p);}
static Theorem observed_real(bool imaginary,Symbol p,Symbol guard) {return logic_from_truth(guard,complex_truth(topology_state,imaginary?"cpx-imag-valid":"cpx-real-valid",p,p));}
static ThmBody intermediate_law(const char *name) {
  Symbol c=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
}
/* Ordered-field trichotomy under actual realness, with no normalization aliases. */
static Theorem intermediate_unequal_order(Symbol a,Symbol b,Theorem ar,Theorem br,Theorem unequal) {
  Symbol g=get_thm(unequal)->x,le=require_real_le(topology_state),lt=require_real_less(topology_state);Theorem cases[2];
  for(unsigned i=0;i<2;++i) {
    Symbol lo=i?b:a,hi=i?a:b,h=term(boolean.And,g,term(le,lo,hi));Theorem ne=logic_weaken(h,unequal);
    if(i)ne=fol_rewrite(ne,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(a,b)));
    Theorem strict=subarc_strict_from_unequal(lo,hi,logic_weaken(h,i?br:ar),logic_weaken(h,i?ar:br),logic_and_right(logic_assume(h)),ne);
    cases[i]=logic_or_intro(strict,term(lt,hi,lo),i);
  }
  return logic_or_cases(logic_from_truth(g,real_truth(topology_state,"real-le-linear",a,b)),cases[0],cases[1]);
}
static Theorem connected_coordinate_intermediate_proof(bool imaginary) {
  const char *lower=imaginary?"lower-halfplane-open":"left-halfplane-open",*upper=imaginary?"upper-halfplane-open":"right-halfplane-open";
  require_topology_theorem(topology_state,jordan_challenge(lower));require_topology_theorem(topology_state,jordan_challenge(upper));coordinate_order_prepare();
  FolFold base[12],extra[14];intermediate_scopes(base,extra);
  ThmBody law=intermediate_law(coordinate_ivt_name(imaginary));Symbol g=law.x,bad=term(boolean.And,g,unary(boolean.Not,law.y)),level=unary(boolean.P0,Y),pair=unary(boolean.P1,Y),p=unary(boolean.P0,pair),q=unary(boolean.P1,pair);
  Symbol down=unary(halfplane_operation(imaginary?3:1),level),up=unary(halfplane_operation(imaginary?2:0),level),a=set_intersect2(down,X),b=set_intersect2(up,X),joined=set_union2(a,b);
  Theorem given=logic_assume(g),connected=logic_and_left(given),tail=logic_and_right(given),real=logic_and_left(tail);tail=logic_and_right(tail);Theorem points=logic_and_left(tail),orders=logic_and_right(tail);
  connected=topology_matched(connected,unary(require_plane_connected(topology_state),X));
  Theorem typed=logic_and_left(fol_rewrite(connected,topology_opened(require_plane_connected(topology_state),X,X)));
  /* If the level is absent, every point belongs to exactly one open side. */
  Symbol w=set_subset_witness(X,joined),h=term(boolean.And,bad,set_in(w,X)),c=observed_coordinate(imaginary,w),same=eq_value(c,level),k=term(boolean.And,h,same);
  Theorem exists=fol_exists_intro(law.y,w,bool_implications_conjoin(logic_extract(k,set_in(w,X)),logic_and_right(logic_assume(k))));
  Theorem ne=topology_negate_after_contradiction(logic_contradiction(exists,logic_extract(k,unary(boolean.Not,law.y)),boolean.False));
  Theorem alternatives=intermediate_unequal_order(c,level,observed_real(imaginary,w,h),logic_weaken(h,real),ne),branches[2];
  Symbol lt=require_real_less(topology_state),choices[]={term(lt,c,level),term(lt,level,c)};
  for(unsigned i=0;i<2;++i) {
    Symbol j=term(boolean.And,h,choices[i]),side=i?up:down;
    Theorem wm=logic_extract(j,set_in(w,X)),wc=topology_subset_member(w,X,require_complex_set(topology_state),logic_weaken(j,typed),wm);
    Theorem sm=fol_rewrite_reverse(bool_implications_conjoin(wc,logic_and_right(logic_assume(j))),halfplane_member(halfplane_operation(imaginary?(i?2:3):(i?0:1)),level,w));
    Theorem pm=fol_rewrite_reverse(bool_implications_conjoin(sm,wm),set_intersection_membership(w,side,X));
    branches[i]=fol_rewrite_reverse(logic_or_intro(pm,set_in(w,i?a:b),i),set_union2_membership(w,a,b));
  }
  Theorem cover=set_subset_intro(X,joined,logic_curry(logic_or_cases(alternatives,branches[0],branches[1])));
  Theorem reverse=bool_implication_transitive(bool_implications_conjoin(logic_from_truth(bad,intersection_right_subset(down,X)),logic_from_truth(bad,intersection_right_subset(up,X))),set_union_subset(a,b,X));
  Theorem equality=fol_rewrite(bool_implications_conjoin(reverse,cover),set_extensionality(joined,X));
  Theorem dd=set_disjoint_definition(a,b);Symbol all=get_thm(dd)->f;w=fol_witness(all,false);h=term(boolean.And,bad,set_in(w,a));k=term(boolean.And,h,set_in(w,b));
  Theorem am=logic_and_left(fol_rewrite(logic_extract(k,set_in(w,a)),set_intersection_membership(w,down,X))),bm=logic_and_left(fol_rewrite(logic_and_right(logic_assume(k)),set_intersection_membership(w,up,X)));
  Theorem below=logic_and_right(fol_rewrite(am,halfplane_member(halfplane_operation(imaginary?3:1),level,w))),above=logic_and_right(fol_rewrite(bm,halfplane_member(halfplane_operation(imaginary?2:0),level,w)));
  c=observed_coordinate(imaginary,w);Theorem noAbove=fol_rewrite(below,topology_opened(lt,c,level));
  Theorem absent=topology_negate_after_contradiction(logic_contradiction(topology_strict_to_weak(level,c,above),noAbove,boolean.False));
  Theorem disjoint=fol_rewrite_reverse(fol_all_intro(all,logic_curry(absent)),dd);
  Theorem opens[2];Symbol sides[]={down,up},parts[]={a,b};const char *names[]={lower,upper};
  for(unsigned i=0;i<2;++i)opens[i]=relative_intro(parts[i],X,sides[i],logic_from_truth(bad,intersection_right_subset(sides[i],X)),logic_from_truth(bad,topology_truth(names[i],level,level)),topology_exact_under(bad,proof_refl(parts[i])));
  Theorem sep=bool_implications_conjoin(bool_implications_conjoin(opens[0],opens[1]),bool_implications_conjoin(disjoint,equality));
  Theorem empty=connected_no_separation(X,a,b,logic_weaken(bad,connected),sep),impossible[2];Symbol endpoints[]={p,q};
  for(unsigned i=0;i<2;++i) {
    Symbol z=term(boolean.And,bad,eq_value(parts[i],boolean.False));Theorem member=logic_weaken(z,i?logic_and_right(points):logic_and_left(points));
    Theorem cp=topology_subset_member(endpoints[i],X,require_complex_set(topology_state),logic_weaken(z,typed),member);
    Theorem hp=fol_rewrite_reverse(bool_implications_conjoin(cp,logic_weaken(z,i?logic_and_right(orders):logic_and_left(orders))),halfplane_member(halfplane_operation(imaginary?(i?2:3):(i?0:1)),level,endpoints[i]));
    Theorem both=fol_rewrite_reverse(bool_implications_conjoin(hp,member),set_intersection_membership(endpoints[i],sides[i],X));
    Theorem inEmpty=fol_eq_rewrite_bounded(both,topology_guarded_argument(sets.In,logic_and_right(logic_assume(z)),endpoints[i],true),NULL);
    impossible[i]=fol_rewrite(inEmpty,set_empty(endpoints[i]));
  }
  Theorem notNot=topology_negate_after_contradiction(logic_or_cases(empty,impossible[0],impossible[1]));
  Theorem result=fol_rewrite(notNot,boolean_equation(unary(boolean.Not,unary(boolean.Not,law.y)),law.y,1,&law.y));
  intermediate_end(base,extra);return result;
}
static Theorem connected_real_intermediate(void){return connected_coordinate_intermediate_proof(false);}
static Theorem connected_imag_intermediate(void){return connected_coordinate_intermediate_proof(true);}
