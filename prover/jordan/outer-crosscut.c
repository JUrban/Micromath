#include "prover/topology/internal.h"
#include "definitions/jordan/outer-crosscut.h"
#include "definitions/jordan/first-contact.h"

static Symbol oc_pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol oc_image(Symbol f){return unary(require_curve_image(topology_state),f);}
static Symbol oc_value(Symbol f,Symbol t){return term(require_graph_apply(topology_state),f,t);}
static Symbol oc_coord(bool imaginary,Symbol p){return unary(imaginary?require_complex_imag_part(topology_state):require_complex_real_part(topology_state),p);}
static Theorem oc_both(Theorem a,Theorem b){return bool_implications_conjoin(a,b);}
static ThmBody oc_law(const char *name) {
  Symbol c=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
}
typedef struct {FolFold base[12],extra[15];} OuterScopes;
static void oc_begin(OuterScopes *s) {
  topology_uniform_scopes(s->base);
  FolOperator ops[]={{require_plane_arc(topology_state),0,1},{require_curve_image(topology_state),0,1},{require_plane_closed(topology_state),0,1},{require_plane_compact(topology_state),0,1},{require_coordinate_extrema(topology_state),0,2},{require_complex_real_part(topology_state),0,1},{require_complex_imag_part(topology_state),0,1},{require_complex_pair(topology_state),0,2},{require_horizontal_segment(topology_state),0,2},{require_vertical_segment(topology_state),0,2},{require_first_contact_arc(topology_state),0,2},{require_reversed_curve(topology_state),0,1},{require_intersection(topology_state),0,2},{require_outer_crosscut(topology_state),0,2},{require_simple_closed_curve(topology_state),0,1}};
  fol_operators_begin(s->extra,15,ops);
}
static void oc_end(OuterScopes *s){fol_operators_end(s->extra,15);topology_uniform_end(s->base);}
static Theorem oc_imaginary_equal(Theorem eq){return fol_object_congruence(eq,oc_coord(true,context.Bvar0));}
/* A point with strictly larger real coordinate than the global upper bound
 * is outside the set. The argument is shared by both incoming arm starts. */
static Theorem oc_outside(Symbol p,Symbol set,Symbol right,Theorem upperAll,Theorem greater) {
  Symbol g=get_thm(greater)->x,h=term(boolean.And,g,set_in(p,set));
  Theorem bounds=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,upperAll),p),logic_and_right(logic_assume(h)),NULL);
  Theorem upper=logic_and_right(logic_and_left(bounds));
  Theorem denied=fol_rewrite(logic_weaken(h,greater),topology_opened(require_real_less(topology_state),right,oc_coord(false,p)));
  return topology_negate_after_contradiction(logic_contradiction(upper,denied,boolean.False));
}
static Theorem oc_meeting(Symbol a,Symbol b,Symbol p,Theorem inA,Theorem inB) {
  Symbol g=get_thm(inA)->x,h=term(boolean.And,g,set_disjoint(a,b));
  Theorem absent=set_disjoint_member(a,b,p,logic_and_right(logic_assume(h)),logic_weaken(h,inA));
  return topology_negate_after_contradiction(logic_contradiction(logic_weaken(h,inB),absent,boolean.False));
}
static Theorem oc_end_member(Symbol f,bool last,Symbol g) {
  Theorem ends=logic_from_truth(g,topology_truth("curve-endpoints",f,f));
  return topology_matched(last?logic_and_right(ends):logic_and_left(ends),set_in(oc_value(f,last?boolean.True:boolean.False),oc_image(f)));
}
/* Equal imaginary coordinates would contradict the supplied strict height gap. */
static Theorem oc_distinct_heights(Symbol p,Symbol q,Theorem pheight,Theorem qheight,Theorem lowHigh) {
  Symbol g=get_thm(lowHigh)->x,h=term(boolean.And,g,eq_value(p,q));
  Theorem equal=topology_equal_chain(logic_eq_symmetry(logic_weaken(h,qheight)),topology_equal_chain(oc_imaginary_equal(logic_eq_symmetry(logic_and_right(logic_assume(h)))),logic_weaken(h,pheight)));
  ThmBody heights=topology_application(get_thm(lowHigh)->y,require_real_less(topology_state));
  Theorem unequal=topology_strict_unequal(heights.x,heights.y,logic_weaken(h,lowHigh));
  return topology_negate_after_contradiction(logic_contradiction(equal,unequal,boolean.False));
}
typedef struct {Symbol f;Theorem arc,start,end,subset;} JoinedArc;
static JoinedArc oc_join(Symbol a,Symbol b,Theorem arcA,Theorem arcB,Theorem join,Theorem different) {
  Symbol g=get_thm(arcA)->x,p=oc_value(b,boolean.False),ia=oc_image(a),ib=oc_image(b);
  Theorem inA=fol_eq_rewrite_bounded(oc_end_member(a,true,g),topology_guarded_argument(sets.In,join,ia,false),NULL);
  Theorem meet=oc_meeting(ia,ib,p,inA,oc_end_member(b,false,g));
  Theorem ex=topology_implication("two-arcs-join",a,b,oc_both(oc_both(arcA,arcB),oc_both(meet,different)));
  JoinedArc result={0};result.f=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex),tail=logic_and_right(parts),ends=logic_and_left(tail);
  result.arc=logic_and_left(parts);result.start=logic_and_left(ends);result.end=logic_and_right(ends);result.subset=logic_and_right(tail);return result;
}
typedef struct {Symbol f,full,span,height,corner,end;Theorem arc,start,endMember,subset,contact,endHeight;} HorizontalContact;
static Theorem oc_segment_coordinate(bool vertical,Symbol span,Symbol fixed,Symbol p,Theorem member,Theorem normalized) {
  Theorem coords=topology_implication(vertical?"vertical-segment-coordinates":"horizontal-segment-coordinates",span,oc_pair(fixed,p),member);
  return topology_equal_chain(logic_and_left(coords),topology_exact_under(get_thm(member)->x,normalized));
}
static HorizontalContact oc_horizontal_contact(Symbol point,Symbol set,Symbol radius,Theorem normalizedRadius,Theorem pointMember,Theorem pointComplex,Theorem closed,Theorem upperAll,Symbol right,Theorem beyond,Theorem pointBefore) {
  Symbol g=get_thm(pointMember)->x,x=oc_coord(false,point),height=oc_coord(true,point),span=oc_pair(radius,x),full=term(require_horizontal_segment(topology_state),span,height),corner=term(require_complex_pair(topology_state),radius,height),lt=require_real_less(topology_state);
  Theorem arc=topology_implication("horizontal-segment-arc-any-order",span,height,logic_or_intro(pointBefore,term(lt,radius,x),true));
  Theorem endpoints=logic_from_truth(g,topology_truth("horizontal-segment-endpoints",span,height));
  Theorem finish=topology_equal_chain(logic_and_right(endpoints),topology_exact_under(g,complex_equation(topology_state,"cpx-pair-roundtrip",point,point)));
  finish=topology_equal_chain(finish,complex_fixed(point,pointComplex));
  Theorem cornerReal=topology_chain(complex_equation(topology_state,"cpx-pair-real",radius,height),normalizedRadius);
  Theorem cornerBeyond=fol_rewrite(beyond,proof_congruence(lt,proof_refl(right),proof_symm(cornerReal)));
  HorizontalContact result={0};result.f=term(require_first_contact_arc(topology_state),full,set);result.full=full;result.span=span;result.height=height;result.corner=corner;result.end=oc_value(result.f,boolean.True);
  Theorem startOutside=fol_eq_rewrite_bounded(oc_outside(corner,set,right,upperAll,cornerBeyond),fol_predicate_congruence(logic_eq_symmetry(logic_and_left(endpoints)),unary(boolean.Not,set_in(context.Bvar0,ctx_lift(set)))),NULL);
  Theorem inFull=fol_eq_rewrite_bounded(oc_end_member(full,true,g),topology_guarded_argument(sets.In,finish,oc_image(full),false),NULL);
  Theorem meet=oc_meeting(oc_image(full),set,point,inFull,pointMember);
  Theorem restricted=topology_implication("first-contact-restriction",full,set,oc_both(arc,oc_both(closed,oc_both(startOutside,meet))));
  result.arc=logic_and_left(restricted);Theorem tail=logic_and_right(restricted);result.start=topology_equal_chain(logic_and_left(tail),logic_and_left(endpoints));tail=logic_and_right(tail);result.endMember=logic_and_left(tail);tail=logic_and_right(tail);result.subset=logic_and_left(tail);result.contact=logic_and_left(logic_and_right(tail));
  Theorem im=topology_subset_member(result.end,oc_image(result.f),oc_image(full),result.subset,oc_end_member(result.f,true,g));
  result.endHeight=oc_segment_coordinate(false,span,height,result.end,im,complex_coordinate_normalized(topology_state,true,point));
  return result;
}

typedef struct {
  Symbol set,record,right,radius,vertical,vspan,traces[3],joined,heights[2],final,start,end;
  HorizontalContact arms[2];
  Theorem radiusNorm,beyond,upperAll,heightsNorm[2],startEq,endEq;
} OuterGeometry;
static Theorem oc_trace_location(OuterGeometry *d,unsigned index,Symbol w,Theorem member) {
  Symbol g=get_thm(member)->x,hi=d->heights[0],lo=d->heights[1],sameTop=eq_value(oc_coord(true,w),hi),sameBottom=eq_value(oc_coord(true,w),lo),right=term(require_real_less(topology_state),d->right,oc_coord(false,w));
  Theorem result;
  if(index==1) {
    Theorem coord=oc_segment_coordinate(true,d->vspan,d->radius,w,member,d->radiusNorm);
    result=fol_eq_rewrite_bounded(logic_weaken(g,d->beyond),topology_guarded_argument(require_real_less(topology_state),logic_eq_symmetry(coord),d->right,true),NULL);
    return logic_or_intro(result,term(boolean.Or,sameTop,sameBottom),true);
  }
  unsigned arm=index==2;HorizontalContact *a=d->arms+arm;
  Theorem inFull=topology_subset_member(w,d->traces[index],oc_image(a->full),logic_weaken(g,a->subset),member);
  Theorem coord=oc_segment_coordinate(false,a->span,a->height,w,inFull,d->heightsNorm[arm]);
  result=logic_or_intro(coord,arm?sameTop:sameBottom,arm);
  return logic_or_intro(result,right,false);
}
static Theorem oc_trace_contact(OuterGeometry *d,unsigned index,Symbol w,Theorem member) {
  Symbol g=get_thm(member)->x,pair=set_upair(d->start,d->end),target=set_in(w,pair);
  Theorem inSet=logic_extract(g,set_in(w,d->set));
  if(index==1) {
    Theorem coord=oc_segment_coordinate(true,d->vspan,d->radius,w,member,d->radiusNorm);
    Theorem beyond=fol_eq_rewrite_bounded(logic_weaken(g,d->beyond),topology_guarded_argument(require_real_less(topology_state),logic_eq_symmetry(coord),d->right,true),NULL);
    return logic_contradiction(inSet,oc_outside(w,d->set,d->right,logic_weaken(g,d->upperAll),beyond),target);
  }
  unsigned arm=index==2;HorizontalContact *a=d->arms+arm;
  Theorem both=fol_rewrite_reverse(oc_both(member,inSet),set_intersection_membership(w,d->traces[index],d->set));
  both=fol_eq_rewrite_bounded(both,topology_guarded_argument(sets.In,logic_weaken(g,a->contact),w,true),NULL);
  Theorem same=fol_rewrite(both,set_singleton_membership(w,a->end));
  same=topology_equal_chain(same,logic_eq_symmetry(logic_weaken(g,arm?d->endEq:d->startEq)));
  return fol_rewrite_reverse(logic_or_intro(same,eq_value(w,arm?d->start:d->end),arm),set_upair_membership(w,d->start,d->end));
}
/* Keep the same three-way trace split for both coordinate containment and
 * endpoint contact; the first-contact theorems stay opaque in both uses. */
static Theorem oc_trace_cases(OuterGeometry *d,Symbol w,Theorem member,bool contact) {
  Symbol g=get_thm(member)->x,first=set_union2(d->traces[0],d->traces[1]);
  Theorem cases=fol_rewrite(member,set_union2_membership(w,first,d->traces[2]));
  Symbol h=term(boolean.And,g,set_in(w,first));Theorem inner=fol_rewrite(logic_and_right(logic_assume(h)),set_union2_membership(w,d->traces[0],d->traces[1])),answers[3];
  for(unsigned i=0;i<3;++i) {
    Symbol k=term(boolean.And,i==2?g:h,set_in(w,d->traces[i]));Theorem in=logic_and_right(logic_assume(k));
    answers[i]=contact?oc_trace_contact(d,i,w,in):oc_trace_location(d,i,w,in);
  }
  return logic_or_cases(cases,logic_or_cases(inner,answers[0],answers[1]),answers[2]);
}
static Theorem closed_set_outer_crosscut(void) {
  const char *deps[]={"horizontal-segment-arc-any-order","vertical-segment-arc-any-order","horizontal-segment-endpoints","vertical-segment-endpoints","horizontal-segment-coordinates","vertical-segment-coordinates","curve-endpoints","first-contact-restriction","arc-reversed","reversed-endpoints","reversed-image","two-arcs-join"};
  for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *cd[]={"cpx-pair-roundtrip","cpx-pair-real","cpx-pair-imag","cpx-real-valid","cpx-imag-valid"};
  for(unsigned i=0;i<sizeof cd/sizeof *cd;++i)require_complex_theorem(topology_state,complex_challenge(cd[i]));
  real_one_positive(topology_state);
  OuterScopes scopes;oc_begin(&scopes);ThmBody law=oc_law("closed-set-outer-crosscut");Symbol g=law.x;
  OuterGeometry d={0};d.set=X;d.record=Y;d.right=oc_coord(false,unary(boolean.P1,unary(boolean.P0,Y)));d.radius=term(require_real_add(topology_state),d.right,boolean.True);
  Theorem given=logic_assume(g),closed=topology_matched(logic_and_left(given),unary(require_plane_closed(topology_state),X)),tail=logic_and_right(given),extrema=logic_and_left(tail),positive=logic_and_right(tail);
  Theorem ext=fol_rewrite(extrema,topology_opened(require_coordinate_extrema(topology_state),X,Y)),typed=logic_and_left(ext),rest=logic_and_right(ext),members=logic_and_left(rest);d.upperAll=logic_and_right(rest);
  Symbol vp=unary(boolean.P1,Y),points[]={unary(boolean.P1,vp),unary(boolean.P0,vp)};
  d.beyond=topology_add_positive_above(d.right,boolean.True,logic_from_truth(g,real_one_positive(topology_state)));
  d.radiusNorm=real_operation_normalized(topology_state,require_real_add(topology_state),d.right,boolean.True);
  for(unsigned i=0;i<2;++i) {
    d.heights[i]=oc_coord(true,points[i]);d.heightsNorm[i]=complex_coordinate_normalized(topology_state,true,points[i]);
    Theorem pm=i?logic_and_left(logic_and_right(members)):logic_and_right(logic_and_right(members));
    Theorem pc=topology_subset_member(points[i],X,require_complex_set(topology_state),typed,pm);
    Theorem bounds=fol_apply_bounded(fol_all_eliminate(d.upperAll,points[i]),pm,NULL);
    Theorem before=topology_weak_strict(oc_coord(false,points[i]),d.right,d.radius,logic_and_right(logic_and_left(bounds)),d.beyond);
    d.arms[i]=oc_horizontal_contact(points[i],X,d.radius,d.radiusNorm,pm,pc,closed,d.upperAll,d.right,d.beyond,before);
  }
  /* Reverse the top incoming arm. The middle and bottom arms then follow. */
  Symbol reverse=unary(require_reversed_curve(topology_state),d.arms[0].f);
  Theorem reverseArc=topology_implication("arc-reversed",d.arms[0].f,d.arms[0].f,d.arms[0].arc);
  Theorem reverseEnds=logic_from_truth(g,topology_truth("reversed-endpoints",d.arms[0].f,d.arms[0].f)),reverseImage=logic_from_truth(g,topology_truth("reversed-image",d.arms[0].f,d.arms[0].f));
  d.vspan=oc_pair(d.heights[0],d.heights[1]);d.vertical=term(require_vertical_segment(topology_state),d.vspan,d.radius);
  Theorem varc=topology_implication("vertical-segment-arc-any-order",d.vspan,d.radius,logic_or_intro(positive,term(require_real_less(topology_state),d.heights[0],d.heights[1]),true));
  Theorem vends=logic_from_truth(g,topology_truth("vertical-segment-endpoints",d.vspan,d.radius));
  Theorem join1=topology_equal_chain(logic_and_right(reverseEnds),d.arms[0].start);join1=topology_equal_chain(join1,logic_eq_symmetry(logic_and_left(vends)));
  Theorem topHeight=topology_equal_chain(oc_imaginary_equal(logic_and_left(reverseEnds)),d.arms[0].endHeight);
  Theorem bottomCornerHeight=topology_equal_chain(oc_imaginary_equal(logic_and_right(vends)),topology_exact_under(g,topology_chain(complex_equation(topology_state,"cpx-pair-imag",d.radius,d.heights[1]),d.heightsNorm[1])));
  Theorem different=oc_distinct_heights(oc_value(reverse,boolean.False),oc_value(d.vertical,boolean.True),topHeight,bottomCornerHeight,positive);
  JoinedArc first=oc_join(reverse,d.vertical,reverseArc,varc,join1,different);
  Theorem join2=topology_equal_chain(first.end,logic_and_right(vends));join2=topology_equal_chain(join2,logic_eq_symmetry(d.arms[1].start));
  Theorem firstHeight=topology_equal_chain(oc_imaginary_equal(first.start),topHeight);
  different=oc_distinct_heights(oc_value(first.f,boolean.False),d.arms[1].end,firstHeight,d.arms[1].endHeight,positive);
  JoinedArc final=oc_join(first.f,d.arms[1].f,first.arc,d.arms[1].arc,join2,different);
  d.final=final.f;d.start=oc_value(final.f,boolean.False);d.end=oc_value(final.f,boolean.True);
  d.startEq=topology_equal_chain(final.start,first.start);d.startEq=topology_equal_chain(d.startEq,logic_and_left(reverseEnds));d.endEq=final.end;
  d.traces[0]=oc_image(d.arms[0].f);d.traces[1]=oc_image(d.vertical);d.traces[2]=oc_image(d.arms[1].f);d.joined=set_union2(set_union2(d.traces[0],d.traces[1]),d.traces[2]);
  Theorem replaceReverse=topology_guarded_argument(sets.Union2,reverseImage,d.traces[1],false);
  Theorem firstSubset=fol_eq_rewrite_bounded(first.subset,topology_guarded_argument(sets.Subset,replaceReverse,oc_image(first.f),true),NULL);
  Theorem outerSubset=bool_implication_transitive(firstSubset,set_union_monotone(oc_image(first.f),set_union2(d.traces[0],d.traces[1]),d.traces[2]));
  Theorem totalSubset=topology_subset_chain(oc_image(final.f),set_union2(oc_image(first.f),d.traces[2]),d.joined,final.subset,outerSubset);
  Theorem startMember=fol_eq_rewrite_bounded(d.arms[0].endMember,topology_guarded_argument(sets.In,logic_eq_symmetry(d.startEq),X,false),NULL),endMember=fol_eq_rewrite_bounded(d.arms[1].endMember,topology_guarded_argument(sets.In,logic_eq_symmetry(d.endEq),X,false),NULL);
  Theorem heights=oc_both(topology_equal_chain(oc_imaginary_equal(d.startEq),d.arms[0].endHeight),topology_equal_chain(oc_imaginary_equal(d.endEq),d.arms[1].endHeight));
  Symbol intersection=set_intersect2(oc_image(final.f),X),pair=set_upair(d.start,d.end),w=set_subset_witness(intersection,pair),h=term(boolean.And,g,set_in(w,intersection));
  Theorem both=fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(w,oc_image(final.f),X));
  Theorem joined=topology_subset_member(w,oc_image(final.f),d.joined,logic_weaken(h,totalSubset),logic_and_left(both));
  /* Expose the Q membership in the guard for each trace branch. */
  Symbol hh=term(boolean.And,h,set_in(w,X));
  Theorem toPair=oc_trace_cases(&d,w,logic_weaken(hh,joined),true);toPair=logic_apply(logic_curry(toPair),logic_and_right(both));
  Theorem bound=set_subset_intro(intersection,pair,logic_curry(toPair));
  w=set_subset_witness(pair,intersection);h=term(boolean.And,g,set_in(w,pair));Theorem choices=fol_rewrite(logic_and_right(logic_assume(h)),set_upair_membership(w,d.start,d.end)),cases[2];Symbol ends[]={d.start,d.end};
  for(unsigned i=0;i<2;++i) {
    Symbol k=term(boolean.And,h,eq_value(w,ends[i]));
    Theorem at=oc_both(oc_end_member(final.f,i,k),logic_weaken(k,i?endMember:startMember));at=fol_rewrite_reverse(at,set_intersection_membership(ends[i],oc_image(final.f),X));
    cases[i]=fol_eq_rewrite_bounded(at,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(logic_assume(k))),intersection,false),NULL);
  }
  Theorem contains=set_subset_intro(pair,intersection,logic_curry(logic_or_cases(choices,cases[0],cases[1])));
  Theorem contacts=fol_rewrite(oc_both(bound,contains),set_extensionality(intersection,pair));
  Theorem def=topology_opened(require_outer_crosscut(topology_state),oc_pair(X,Y),final.f);ThmBody contract=topology_application(get_thm(def)->f,boolean.And),details=topology_application(contract.y,boolean.And);
  Symbol all=topology_application(details.y,boolean.And).y;w=fol_witness(all,false);h=term(boolean.And,g,set_in(w,oc_image(final.f)));
  joined=topology_subset_member(w,oc_image(final.f),d.joined,logic_weaken(h,totalSubset),logic_and_right(logic_assume(h)));
  Theorem location=fol_all_intro(all,logic_curry(oc_trace_cases(&d,w,joined,false)));
  Theorem props=oc_both(final.arc,oc_both(oc_both(oc_both(startMember,endMember),heights),oc_both(contacts,location)));
  Theorem crosscut=fol_rewrite_reverse(topology_matched(props,get_thm(def)->f),def);
  Theorem result=fol_exists_intro(law.y,final.f,crosscut);oc_end(&scopes);return result;
}
static Theorem closed_curve_outer_crosscut(void) {
  const char *deps[]={"closed-set-outer-crosscut","closed-curve-coordinate-extrema","closed-curve-positive-span","continuous-curve-compact","compact-closed"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  OuterScopes scopes;oc_begin(&scopes);ThmBody law=oc_law("closed-curve-outer-crosscut");Symbol g=law.x,whole=oc_image(X);
  Theorem simple=topology_matched(logic_assume(g),unary(require_simple_closed_curve(topology_state),X));
  Theorem cont=logic_and_left(fol_rewrite(simple,topology_opened(require_simple_closed_curve(topology_state),X,X)));
  Theorem compact=topology_implication("continuous-curve-compact",X,X,cont),closed=topology_implication("compact-closed",whole,whole,compact);
  Theorem ex=topology_implication("closed-curve-coordinate-extrema",X,X,simple);Symbol record=fol_witness(get_thm(ex)->y,true);Theorem extrema=fol_exists_eliminate(ex);
  Theorem span=topology_implication("closed-curve-positive-span",X,record,oc_both(simple,extrema));
  ex=topology_implication("closed-set-outer-crosscut",whole,record,oc_both(closed,oc_both(extrema,logic_and_right(span))));
  Symbol curve=fol_witness(get_thm(ex)->y,true);Theorem crosscut=fol_exists_eliminate(ex);
  Theorem result=fol_exists_intro(law.y,oc_pair(record,curve),oc_both(extrema,crosscut));oc_end(&scopes);return result;
}
TopologyDerivation topology_outer_crosscut_derivation(const char *name) {
  if(!strcmp(name,"closed-set-outer-crosscut"))return closed_set_outer_crosscut;
  if(!strcmp(name,"closed-curve-outer-crosscut"))return closed_curve_outer_crosscut;
  return NULL;
}
