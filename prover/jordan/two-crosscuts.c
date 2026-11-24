#include "prover/topology/internal.h"
#include "definitions/jordan/two-crosscuts.h"
#include "definitions/jordan/outer-crosscut.h"
#include "definitions/jordan/complementary-arcs.h"
#include "definitions/jordan/arc-surgery.h"
#include "definitions/jordan/subarcs.h"

static Symbol mc_pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol mc_image(Symbol f){return unary(require_curve_image(topology_state),f);}
static Symbol mc_value(Symbol f,bool last){return term(require_graph_apply(topology_state),f,last?boolean.True:boolean.False);}
static Symbol mc_coord(bool im,Symbol p){return unary(im?require_complex_imag_part(topology_state):require_complex_real_part(topology_state),p);}
static Theorem mc_both(Theorem a,Theorem b){return bool_implications_conjoin(a,b);}
static Theorem mc_rewrite(Theorem t,Theorem eq){return fol_eq_rewrite_bounded(t,eq,NULL);}
static Theorem mc_imag_eq(Theorem t){return fol_object_congruence(t,mc_coord(true,context.Bvar0));}
static Theorem mc_end_member(Symbol f,bool last,Symbol g) {
  Theorem ends=logic_from_truth(g,topology_truth("curve-endpoints",f,f));
  return topology_matched(last?logic_and_right(ends):logic_and_left(ends),set_in(mc_value(f,last),mc_image(f)));
}
static Theorem mc_meeting(Symbol a,Symbol b,Symbol p,Theorem inA,Theorem inB) {
  Symbol g=get_thm(inA)->x,h=term(boolean.And,g,set_disjoint(a,b));
  Theorem absent=set_disjoint_member(a,b,p,logic_and_right(logic_assume(h)),logic_weaken(h,inA));
  return topology_negate_after_contradiction(logic_contradiction(logic_weaken(h,inB),absent,boolean.False));
}

typedef struct {
  Symbol q,e,j,arcs[2],images[2],ends[2],heights[2],left,right,level,span,h;
  Theorem extrema,outer,outerLocation,endpointHeights[2],decomposition,orientation,
          arc[2],cover,overlap,typed,bounds,middle,levelNorm,hArc,positiveSpan;
} MiddleGeometry;

/* A horizontal middle point cannot be either extreme-height endpoint. */
static Theorem mc_off_ends(MiddleGeometry *d,Symbol p,Theorem height) {
  Symbol g=get_thm(height)->x,pair=set_upair(d->ends[0],d->ends[1]),
         h=term(boolean.And,g,set_in(p,pair));
  Theorem alternatives=fol_rewrite(logic_and_right(logic_assume(h)),set_upair_membership(p,d->ends[0],d->ends[1])),cases[2];
  for(unsigned i=0;i<2;++i) {
    Symbol k=term(boolean.And,h,eq_value(p,d->ends[i]));
    Theorem same=topology_equal_chain(logic_eq_symmetry(logic_weaken(k,height)),mc_imag_eq(logic_and_right(logic_assume(k))));
    same=topology_equal_chain(same,logic_weaken(k,d->endpointHeights[i]));
    Theorem gap=i?logic_and_left(logic_and_right(d->middle)):logic_and_right(logic_and_right(d->middle));
    Theorem different=topology_strict_unequal(i?d->heights[1]:d->level,i?d->level:d->heights[0],logic_weaken(k,gap));
    cases[i]=logic_contradiction(i?logic_eq_symmetry(same):same,different,boolean.False);
  }
  return topology_negate_after_contradiction(logic_or_cases(alternatives,cases[0],cases[1]));
}
static Theorem mc_horizontal_height(MiddleGeometry *d,Symbol p,Theorem member) {
  Theorem coord=topology_implication("horizontal-segment-coordinates",d->span,mc_pair(d->level,p),member);
  return topology_equal_chain(logic_and_left(coord),topology_exact_under(get_thm(member)->x,d->levelNorm));
}
/* Union membership is enough here; no separate inclusion proof per arc. */
static Theorem mc_in_curve(MiddleGeometry *d,unsigned i,Symbol p,Theorem member) {
  Symbol other=d->images[1-i];
  Theorem joined=fol_rewrite_reverse(logic_or_intro(member,set_in(p,other),i),set_union2_membership(p,d->images[0],d->images[1]));
  return mc_rewrite(joined,topology_guarded_argument(sets.In,logic_weaken(get_thm(member)->x,d->cover),p,true));
}
static Theorem mc_arc_meets_horizontal(MiddleGeometry *d,unsigned i,Theorem endpointOrder) {
  Symbol f=d->arcs[i],image=d->images[i],g=get_thm(d->arc[i])->x;
  Theorem cont=logic_and_left(fol_rewrite(d->arc[i],topology_opened(require_plane_arc(topology_state),f,f)));
  Theorem connected=topology_implication("continuous-curve-image",f,f,cont);
  /* endpointOrder gives the arc's two endpoints as J's top and bottom. */
  Theorem top=mc_rewrite(mc_end_member(f,i,g),topology_guarded_argument(sets.In,logic_and_left(endpointOrder),image,false));
  Theorem bottom=mc_rewrite(mc_end_member(f,!i,g),topology_guarded_argument(sets.In,logic_and_right(endpointOrder),image,false));
  Theorem below=logic_and_left(logic_and_right(d->middle)),above=logic_and_right(logic_and_right(d->middle));
  Symbol lt=require_real_less(topology_state);
  below=mc_rewrite(below,topology_guarded_argument(lt,logic_eq_symmetry(d->endpointHeights[1]),d->level,false));
  above=mc_rewrite(above,topology_guarded_argument(lt,logic_eq_symmetry(d->endpointHeights[0]),d->level,true));
  Theorem ex=topology_implication("connected-imag-intermediate",image,mc_pair(d->level,mc_pair(d->ends[1],d->ends[0])),
    mc_both(connected,mc_both(logic_and_left(d->middle),mc_both(mc_both(bottom,top),mc_both(below,above)))));
  Symbol p=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex),inArc=logic_and_left(at),height=logic_and_right(at);
  Theorem inQ=mc_in_curve(d,i,p,inArc),pc=topology_subset_member(p,d->q,require_complex_set(topology_state),d->typed,inQ);
  Theorem bounds=fol_apply_bounded(fol_all_eliminate(d->bounds,p),inQ,NULL);
  Theorem real=logic_from_truth(g,complex_truth(topology_state,"cpx-real-valid",p,p));
  Theorem range=fol_rewrite_reverse(mc_both(real,logic_and_left(bounds)),topology_interval_member(mc_coord(false,p),d->left,d->right));
  height=topology_equal_chain(height,logic_eq_symmetry(topology_exact_under(g,d->levelNorm)));
  Theorem on=topology_implication("horizontal-segment-contains",d->span,mc_pair(d->level,p),mc_both(pc,mc_both(height,range)));
  return mc_meeting(mc_image(d->h),image,p,on,inArc);
}
static Theorem mc_disjoint_targets(MiddleGeometry *d,Symbol g) {
  Symbol hi=mc_image(d->h),first=set_intersect2(hi,d->images[0]);
  Theorem def=set_disjoint_definition(first,d->images[1]);Symbol all=get_thm(def)->f,w=fol_witness(all,false),h=term(boolean.And,g,set_in(w,first)),k=term(boolean.And,h,set_in(w,d->images[1]));
  Theorem parts=fol_rewrite(logic_extract(k,set_in(w,first)),set_intersection_membership(w,hi,d->images[0]));
  Theorem on=logic_and_left(parts),overlap=fol_rewrite_reverse(mc_both(logic_and_right(parts),logic_and_right(logic_assume(k))),set_intersection_membership(w,d->images[0],d->images[1]));
  overlap=mc_rewrite(overlap,topology_guarded_argument(sets.In,logic_weaken(k,d->overlap),w,true));
  Theorem absent=mc_off_ends(d,w,mc_horizontal_height(d,w,on));
  Theorem denied=topology_negate_after_contradiction(logic_contradiction(overlap,absent,boolean.False));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(denied)),def);
}
/* The horizontal segment and the outer arc are disjoint already, before
 * restricting the horizontal segment. This keeps surgery out of the geometry. */
static Theorem mc_disjoint_outer(MiddleGeometry *d,Symbol g) {
  Symbol hi=mc_image(d->h),ji=mc_image(d->j);
  Theorem def=set_disjoint_definition(hi,ji);Symbol all=get_thm(def)->f,w=fol_witness(all,false),h=term(boolean.And,g,set_in(w,hi)),k=term(boolean.And,h,set_in(w,ji));
  Theorem coords=topology_implication("horizontal-segment-coordinates",d->span,mc_pair(d->level,w),logic_extract(k,set_in(w,hi)));
  Theorem height=topology_equal_chain(logic_and_left(coords),topology_exact_under(k,d->levelNorm));
  Symbol min=term(require_real_min(topology_state),d->left,d->right),max=term(require_real_max(topology_state),d->left,d->right);
  Theorem range=fol_rewrite(logic_and_right(coords),topology_interval_member(mc_coord(false,w),min,max));
  Theorem le=topology_strict_to_weak(d->left,d->right,logic_weaken(k,logic_and_left(d->positiveSpan)));
  Theorem maxUpper=topology_maximum_upper(d->left,d->right,d->right,le,logic_from_truth(k,le_reflexive(d->right)));
  Theorem upper=topology_transitive(mc_coord(false,w),max,d->right,logic_and_right(logic_and_right(range)),maxUpper);
  Theorem locations=fol_apply_bounded(fol_all_eliminate(logic_weaken(k,d->outerLocation),w),logic_and_right(logic_assume(k)),NULL);
  ThmBody alternatives=topology_application(get_thm(locations)->y,boolean.Or),heights=topology_application(alternatives.x,boolean.Or);
  Symbol kh=term(boolean.And,k,alternatives.x);Theorem hc=logic_and_right(logic_assume(kh)),cases[2];Symbol heightClaims[]={heights.x,heights.y};
  for(unsigned i=0;i<2;++i) {
    Symbol branch=term(boolean.And,kh,heightClaims[i]);
    Theorem same=topology_equal_chain(logic_eq_symmetry(logic_weaken(branch,height)),logic_and_right(logic_assume(branch)));
    Theorem gap=i?logic_and_left(logic_and_right(d->middle)):logic_and_right(logic_and_right(d->middle));
    Theorem ne=topology_strict_unequal(i?d->heights[1]:d->level,i?d->level:d->heights[0],logic_weaken(branch,gap));
    cases[i]=logic_contradiction(i?logic_eq_symmetry(same):same,ne,boolean.False);
  }
  Theorem atHeight=logic_or_cases(hc,cases[0],cases[1]);
  Symbol kr=term(boolean.And,k,alternatives.y);
  Theorem exceeds=fol_rewrite(logic_and_right(logic_assume(kr)),topology_opened(require_real_less(topology_state),d->right,mc_coord(false,w)));
  Theorem atRight=logic_contradiction(logic_weaken(kr,upper),exceeds,boolean.False);
  Theorem denied=topology_negate_after_contradiction(logic_or_cases(locations,atHeight,atRight));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(denied)),def);
}
/* The two singleton contacts combine into the exact contact with Q by set
 * distributivity. There is no second pointwise intersection proof. */
static Theorem mc_total_contact(MiddleGeometry *d,Symbol curve,Theorem contacts) {
  Symbol g=get_thm(contacts)->x,im=mc_image(curve),a=d->images[0],b=d->images[1],
         s0=set_singleton(mc_value(curve,false));
  Symbol inter=require_intersection(topology_state);
  Theorem result=topology_exact_under(g,set_lattice_commutative(false,im,d->q));
  result=topology_equal_chain(result,topology_guarded_argument(inter,logic_eq_symmetry(d->cover),im,false));
  result=topology_equal_chain(result,topology_exact_under(g,set_lattice_distributive(false,a,b,im)));
  Theorem exchange=proof_congruence(sets.Union2,set_lattice_commutative(false,a,im),set_lattice_commutative(false,b,im));
  result=topology_equal_chain(result,topology_exact_under(g,exchange));
  Theorem replaced=topology_guarded_argument(sets.Union2,logic_and_left(contacts),set_intersect2(im,b),false);
  replaced=topology_equal_chain(replaced,topology_guarded_argument(sets.Union2,logic_and_right(contacts),s0,true));
  result=topology_equal_chain(result,replaced);
  return topology_equal_chain(result,topology_exact_under(g,set_union_singletons(mc_value(curve,false),mc_value(curve,true))));
}

static Theorem closed_curve_two_crosscuts(void) {
  const char *deps[]={"closed-curve-outer-crosscut","closed-curve-positive-span","closed-curve-cut-points","arc-endpoints-distinct","curve-endpoints","continuous-curve-image","arc-compact","compact-closed","real-midpoint-bounds","connected-imag-intermediate","horizontal-segment-arc","horizontal-segment-contains","horizontal-segment-coordinates","arc-between-closed-targets"};
  for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_complex_theorem(topology_state,complex_challenge("cpx-real-valid"));
  FolFold base[12],folds[22];topology_uniform_scopes(base);
  FolOperator ops[]={
    {require_plane_arc(topology_state),0,1},{require_curve_image(topology_state),0,1},
    {require_simple_closed_curve(topology_state),0,1},{require_coordinate_extrema(topology_state),0,2},
    {require_outer_crosscut(topology_state),0,2},{require_two_crosscuts(topology_state),0,2},
    {require_arc_decomposition(topology_state),0,2},{require_arc_target_contacts(topology_state),0,2},
    {require_arc_between_targets(topology_state),0,2},{require_subarc(topology_state),0,2},
    {require_plane_closed(topology_state),0,1},{require_plane_connected(topology_state),0,1},
    {require_plane_compact(topology_state),0,1},{require_intersection(topology_state),0,2},
    {sets.Disjoint,0,2},{sets.Union2,0,2},
    {require_complex_real_part(topology_state),0,1},{require_complex_imag_part(topology_state),0,1},
    {require_horizontal_segment(topology_state),0,2},{require_real_interval(topology_state),0,2},
    {require_real_unit_interval(topology_state),0,0},{require_real_complex_continuous(topology_state),0,1}};
  fol_operators_begin(folds,22,ops);
  Symbol challenge=definition_require(topology_state,&jordan_challenge("closed-curve-two-crosscuts")->recipe);
  ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=law.x;
  Theorem simple=topology_matched(logic_assume(g),unary(require_simple_closed_curve(topology_state),X));
  Theorem ex=topology_implication("closed-curve-outer-crosscut",X,X,simple);
  Symbol witness=fol_witness(get_thm(ex)->y,true);Theorem available=fol_exists_eliminate(ex);
  MiddleGeometry d={0};d.q=mc_image(X);d.e=unary(boolean.P0,witness);d.j=unary(boolean.P1,witness);d.extrema=logic_and_left(available);d.outer=logic_and_right(available);
  Theorem od=fol_rewrite(d.outer,topology_opened(require_outer_crosscut(topology_state),mc_pair(d.q,d.e),d.j));
  Theorem outerArc=logic_and_left(od),ot=logic_and_right(od),ends=logic_and_left(ot),endpointMembers=logic_and_left(ends),endpointHeights=logic_and_right(ends);d.outerLocation=logic_and_right(logic_and_right(ot));
  d.endpointHeights[0]=logic_and_left(endpointHeights);d.endpointHeights[1]=logic_and_right(endpointHeights);
  d.ends[0]=mc_value(d.j,false);d.ends[1]=mc_value(d.j,true);
  d.heights[0]=mc_coord(true,unary(boolean.P1,unary(boolean.P1,d.e)));d.heights[1]=mc_coord(true,unary(boolean.P0,unary(boolean.P1,d.e)));
  d.left=mc_coord(false,unary(boolean.P0,unary(boolean.P0,d.e)));d.right=mc_coord(false,unary(boolean.P1,unary(boolean.P0,d.e)));
  d.positiveSpan=topology_implication("closed-curve-positive-span",X,d.e,mc_both(simple,d.extrema));
  Theorem different=topology_implication("arc-endpoints-distinct",d.j,d.j,outerArc);
  ex=topology_implication("closed-curve-cut-points",X,mc_pair(d.ends[0],d.ends[1]),mc_both(simple,mc_both(endpointMembers,different)));
  Symbol ab=fol_witness(get_thm(ex)->y,true);Theorem split=fol_exists_eliminate(ex);d.decomposition=logic_and_left(split);d.orientation=logic_and_right(split);
  d.arcs[0]=unary(boolean.P0,ab);d.arcs[1]=unary(boolean.P1,ab);d.images[0]=mc_image(d.arcs[0]);d.images[1]=mc_image(d.arcs[1]);
  Theorem decomp=fol_rewrite(d.decomposition,topology_opened(require_arc_decomposition(topology_state),d.q,ab));
  Theorem arcs=logic_and_left(decomp),tail=logic_and_right(decomp),opposite=logic_and_left(tail),setsData=logic_and_right(tail);
  d.arc[0]=logic_and_left(arcs);d.arc[1]=logic_and_right(arcs);d.cover=logic_and_left(setsData);d.overlap=logic_and_right(setsData);
  Theorem endPair=fol_object_congruence(logic_and_left(d.orientation),set_upair(context.Bvar0,ctx_lift(mc_value(d.arcs[0],true))));
  endPair=topology_equal_chain(endPair,fol_object_congruence(logic_and_right(d.orientation),set_upair(ctx_lift(d.ends[0]),context.Bvar0)));
  d.overlap=topology_equal_chain(d.overlap,endPair);
  Theorem ext=fol_rewrite(d.extrema,topology_opened(require_coordinate_extrema(topology_state),d.q,d.e));d.typed=logic_and_left(ext);d.bounds=logic_and_right(logic_and_right(ext));
  Symbol add=require_real_add(topology_state),mul=require_real_mul(topology_state),inv=require_real_inv(topology_state),sum=term(add,d.heights[1],d.heights[0]),half=unary(inv,term(add,boolean.True,boolean.True));
  d.level=term(mul,sum,half);d.levelNorm=real_operation_normalized(topology_state,mul,sum,half);d.span=mc_pair(d.left,d.right);d.h=term(require_horizontal_segment(topology_state),d.span,d.level);
  d.middle=topology_implication("real-midpoint-bounds",d.heights[1],d.heights[0],logic_and_right(d.positiveSpan));
  d.hArc=topology_implication("horizontal-segment-arc",d.span,d.level,logic_and_left(d.positiveSpan));
  Theorem ordering[2]={d.orientation,mc_both(topology_equal_chain(logic_and_right(opposite),logic_and_left(d.orientation)),topology_equal_chain(logic_and_left(opposite),logic_and_right(d.orientation)))};
  Theorem meets[2],closed[2];
  for(unsigned i=0;i<2;++i) {
    meets[i]=mc_arc_meets_horizontal(&d,i,ordering[i]);
    Theorem compact=topology_implication("arc-compact",d.arcs[i],d.arcs[i],d.arc[i]);
    closed[i]=topology_implication("compact-closed",d.images[i],d.images[i],compact);
  }
  Theorem disjoint=mc_disjoint_targets(&d,g);
  ex=topology_implication("arc-between-closed-targets",d.h,mc_pair(d.images[0],d.images[1]),mc_both(d.hArc,mc_both(mc_both(closed[0],closed[1]),mc_both(mc_both(meets[0],meets[1]),disjoint))));
  Symbol params=fol_witness(get_thm(ex)->y,true),seed=term(require_subarc(topology_state),d.h,params),curve=term(require_arc_between_targets(topology_state),seed,mc_pair(d.images[0],d.images[1]));
  Theorem trimmed=logic_and_right(logic_and_right(logic_and_right(fol_exists_eliminate(ex))));
  Theorem contact=topology_matched(logic_and_left(trimmed),term(require_arc_target_contacts(topology_state),curve,mc_pair(d.images[0],d.images[1]))),subset=logic_and_right(trimmed);
  Theorem cd=fol_rewrite(contact,topology_opened(require_arc_target_contacts(topology_state),curve,mc_pair(d.images[0],d.images[1])));
  Theorem totalContact=mc_total_contact(&d,curve,logic_and_right(logic_and_right(cd))),away[2];
  for(unsigned i=0;i<2;++i) {
    Symbol p=mc_value(curve,i);Theorem on=topology_subset_member(p,mc_image(curve),mc_image(d.h),subset,mc_end_member(curve,i,g));
    away[i]=mc_off_ends(&d,p,mc_horizontal_height(&d,p,on));
  }
  Theorem outerDisjoint=mc_disjoint_outer(&d,g);
  outerDisjoint=fol_rewrite(outerDisjoint,set_disjoint_symmetric(mc_image(d.h),mc_image(d.j)));
  outerDisjoint=logic_apply(logic_from_truth(g,proof_equation(set_disjoint_subset(mc_image(d.j),mc_image(d.h),mc_image(curve)))),mc_both(outerDisjoint,subset));
  outerDisjoint=fol_rewrite(outerDisjoint,set_disjoint_symmetric(mc_image(d.j),mc_image(curve)));
  Symbol data=mc_pair(ab,mc_pair(d.j,curve));
  Theorem props=mc_both(d.outer,mc_both(d.decomposition,mc_both(d.orientation,mc_both(contact,mc_both(totalContact,mc_both(mc_both(away[0],away[1]),mc_both(subset,outerDisjoint)))))));
  Theorem def=topology_opened(require_two_crosscuts(topology_state),mc_pair(d.q,d.e),data);
  Theorem result=fol_rewrite_reverse(topology_matched(props,get_thm(def)->f),def);
  result=fol_exists_intro(law.y,mc_pair(d.e,data),mc_both(d.extrema,result));
  fol_operators_end(folds,22);topology_uniform_end(base);return result;
}
TopologyDerivation topology_two_crosscuts_derivation(const char *name) {
  if(!strcmp(name,"closed-curve-two-crosscuts"))return closed_curve_two_crosscuts;
  return NULL;
}
