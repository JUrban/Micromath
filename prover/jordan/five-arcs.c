#include "prover/topology/internal.h"
#include "definitions/jordan/five-arcs.h"
#include "definitions/jordan/two-crosscuts.h"
#include "definitions/jordan/outer-crosscut.h"
#include "definitions/jordan/arc-surgery.h"

static Symbol fa_pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol fa_image(Symbol f){return unary(require_curve_image(topology_state),f);}
static Symbol fa_end(Symbol f,bool last){return term(require_graph_apply(topology_state),f,last?boolean.True:boolean.False);}
static Symbol fa_ends(Symbol f){return set_upair(fa_end(f,false),fa_end(f,true));}
static Theorem fa_both(Theorem a,Theorem b){return bool_implications_conjoin(a,b);}
static Theorem fa_rewrite(Theorem t,Theorem eq){return fol_eq_rewrite_bounded(t,eq,NULL);}
static ThmBody fa_law(const char *name) {
  Symbol c=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
}
static void fa_prepare(const char **names,size_t n) {
  for(size_t i=0;i<n;++i)require_topology_theorem(topology_state,jordan_challenge(names[i]));
}
typedef struct {FolFold base[12],named[19];} FiveScopes;
static void fa_begin(FiveScopes *s) {
  topology_uniform_scopes(s->base);
  FolOperator ops[]={
    {require_plane_arc(topology_state),0,1},{require_curve_image(topology_state),0,1},
    {require_plane_open(topology_state),0,1},{require_plane_connected(topology_state),0,1},
    {require_plane_closed(topology_state),0,1},{require_plane_compact(topology_state),0,1},
    {require_plane_complement(topology_state),0,1},{require_intersection(topology_state),0,2},
    {sets.Disjoint,0,2},{require_path_in(topology_state),0,2},
    {require_arc_joined(topology_state),0,2},{require_arc_between_targets(topology_state),0,2},
    {require_arc_target_contacts(topology_state),0,2},{require_crosscut_join(topology_state),0,2},
    {require_five_arcs(topology_state),0,2},{require_two_crosscuts(topology_state),0,2},
    {require_outer_crosscut(topology_state),0,2},{require_simple_closed_curve(topology_state),0,1},
    {require_coordinate_extrema(topology_state),0,2}};
  fol_operators_begin(s->named,19,ops);
}
static void fa_end_scopes(FiveScopes *s){fol_operators_end(s->named,19);topology_uniform_end(s->base);}
static Theorem fa_endpoint_member(Symbol f,bool last,Symbol g) {
  Theorem ends=logic_from_truth(g,topology_truth("curve-endpoints",f,f));
  return topology_matched(last?logic_and_right(ends):logic_and_left(ends),set_in(fa_end(f,last),fa_image(f)));
}

/* A crosscut's nonempty endpoint-deleted trace supplies a complement point.
 * The trace/contact theorem is used as a set equality, without unfolding the
 * original construction of this arc. */
typedef struct {Symbol point;Theorem on,outside;} InteriorPoint;
static InteriorPoint fa_interior_point(Symbol q,Symbol f,Theorem arc,Theorem contact) {
  Symbol g=get_thm(arc)->x,image=fa_image(f),ends=fa_ends(f),interior=set_difference(image,ends);
  Theorem ne=topology_implication("arc-interior-nonempty",f,f,arc);
  ne=topology_matched(ne,unary(boolean.Not,eq_value(interior,boolean.False)));
  InteriorPoint result={.point=set_nonempty_witness(interior)};Symbol p=result.point;
  Theorem at=bool_implication_transitive(ne,set_nonempty_member(interior));
  Theorem parts=fol_rewrite(at,set_difference_membership(p,image,ends));
  result.on=logic_and_left(parts);Theorem off=logic_and_right(parts);
  Symbol h=term(boolean.And,g,set_in(p,q));
  Theorem both=fol_rewrite_reverse(fa_both(logic_weaken(h,result.on),logic_and_right(logic_assume(h))),set_intersection_membership(p,image,q));
  both=fa_rewrite(both,topology_guarded_argument(sets.In,logic_weaken(h,contact),p,true));
  Theorem absent=topology_negate_after_contradiction(logic_contradiction(both,logic_weaken(h,off),boolean.False));
  Theorem cont=logic_and_left(fol_rewrite(arc,topology_opened(require_plane_arc(topology_state),f,f)));
  Theorem connected=topology_implication("continuous-curve-image",f,f,cont);
  connected=topology_matched(connected,unary(require_plane_connected(topology_state),image));
  Theorem typed=logic_and_left(fol_rewrite(connected,topology_opened(require_plane_connected(topology_state),image,image)));
  Theorem pc=topology_subset_member(p,image,require_complex_set(topology_state),typed,result.on);
  result.outside=fol_rewrite_reverse(fa_both(pc,absent),topology_complement_member(p,q));
  return result;
}
/* Disjointness remains true when the first target is restricted to the
 * incoming arc. This is the exact premise of endpoint-target surgery. */
static Theorem fa_restricted_disjoint(Symbol image,Symbol a,Symbol b,Theorem disjoint) {
  Symbol g=get_thm(disjoint)->x,first=set_intersect2(image,a);
  Theorem def=set_disjoint_definition(first,b);Symbol all=get_thm(def)->f,w=fol_witness(all,false),h=term(boolean.And,g,set_in(w,first));
  Theorem parts=fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(w,image,a));
  Theorem absent=set_disjoint_member(a,b,w,logic_weaken(h,disjoint),logic_and_right(parts));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(absent)),def);
}
/* The final joining arc stays outside Q, while both endpoints of each original
 * crosscut lie in Q by its exact contact equation. Hence its new contact is
 * an interior point of that crosscut. */
static Theorem fa_contact_interior(Symbol q,Symbol f,Symbol p,Theorem outside,Theorem contact) {
  Symbol g=get_thm(outside)->x,ends=fa_ends(f),h=term(boolean.And,g,set_in(p,ends));
  Theorem both=fa_rewrite(logic_and_right(logic_assume(h)),topology_guarded_argument(sets.In,logic_eq_symmetry(logic_weaken(h,contact)),p,true));
  Theorem inQ=logic_and_right(fol_rewrite(both,set_intersection_membership(p,fa_image(f),q)));
  Theorem offQ=logic_and_right(fol_rewrite(logic_weaken(h,outside),topology_complement_member(p,q)));
  return topology_negate_after_contradiction(logic_contradiction(inQ,offQ,boolean.False));
}
static Theorem disjoint_crosscuts_join(void) {
  const char *deps[]={"arc-interior-nonempty","continuous-curve-image","arc-compact","compact-closed","open-connected-arc-joined","arc-trim-closed-targets","curve-endpoints"};
  fa_prepare(deps,sizeof deps/sizeof *deps);
  FiveScopes scopes;fa_begin(&scopes);ThmBody law=fa_law("disjoint-crosscuts-join");Symbol g=law.x;
  Symbol curves[]={unary(boolean.P0,Y),unary(boolean.P1,Y)},images[]={fa_image(curves[0]),fa_image(curves[1])},out=unary(require_plane_complement(topology_state),X);
  Theorem given=logic_assume(g),ambient=logic_and_left(given),tail=logic_and_right(given),arcs=logic_and_left(tail),rest=logic_and_right(tail),contacts=logic_and_left(rest),disjoint=logic_and_right(rest);
  Theorem arc[]={logic_and_left(arcs),logic_and_right(arcs)},contact[]={logic_and_left(contacts),logic_and_right(contacts)},closed[2];InteriorPoint points[2];
  proof_profile_enter("crosscut joining: interior witnesses");
  for(unsigned i=0;i<2;++i) {
    points[i]=fa_interior_point(X,curves[i],arc[i],contact[i]);
    Theorem compact=topology_implication("arc-compact",curves[i],curves[i],arc[i]);
    closed[i]=topology_implication("compact-closed",images[i],images[i],compact);
  }
  proof_profile_leave();
  proof_profile_enter("crosscut joining: complement arc");
  Symbol p=points[0].point,q=points[1].point,h=term(boolean.And,g,eq_value(p,q));
  Theorem inFirst=fa_rewrite(logic_weaken(h,points[0].on),topology_guarded_argument(sets.In,logic_and_right(logic_assume(h)),images[0],false));
  Theorem absent=set_disjoint_member(images[0],images[1],q,logic_weaken(h,disjoint),inFirst);
  Theorem different=topology_negate_after_contradiction(logic_contradiction(logic_weaken(h,points[1].on),absent,boolean.False));
  Theorem joined=topology_implication("open-connected-arc-joined",fa_pair(p,q),out,
    fa_both(fa_both(logic_and_left(ambient),fa_both(logic_and_right(ambient),fa_both(points[0].outside,points[1].outside))),different));
  Theorem ex=fol_rewrite(joined,topology_opened(require_arc_joined(topology_state),fa_pair(p,q),out));
  Symbol curve=fol_witness(get_thm(ex)->y,true);Theorem data=fol_exists_eliminate(ex),path=logic_and_left(data),arcData=logic_and_right(data),curveArc=logic_and_left(arcData),ends=logic_and_right(arcData);
  Theorem subset=logic_and_right(fol_rewrite(path,topology_opened(require_path_in(topology_state),curve,out)));
  proof_profile_leave();
  proof_profile_enter("crosscut joining: endpoint surgery");
  Theorem start=fa_rewrite(points[0].on,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_left(ends)),images[0],false));
  Theorem finish=fa_rewrite(points[1].on,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_right(ends)),images[1],false));
  Theorem restricted=fa_restricted_disjoint(fa_image(curve),images[0],images[1],disjoint);
  Symbol targets=fa_pair(images[0],images[1]),trim=term(require_arc_between_targets(topology_state),curve,targets);
  Theorem surgery=topology_implication("arc-trim-closed-targets",curve,targets,
      fa_both(curveArc,fa_both(fa_both(closed[0],closed[1]),fa_both(fa_both(start,finish),restricted))));
  Theorem exactContacts=logic_and_left(surgery),trimSubset=logic_and_right(surgery);
  Theorem inComplement=topology_subset_chain(fa_image(trim),fa_image(curve),out,trimSubset,subset);
  proof_profile_leave();
  proof_profile_enter("crosscut joining: interior contacts and packaging");
  Theorem interior[2];
  for(unsigned i=0;i<2;++i) {
    Symbol endpoint=fa_end(trim,i);
    Theorem outside=topology_subset_member(endpoint,fa_image(trim),out,inComplement,fa_endpoint_member(trim,i,g));
    interior[i]=fa_contact_interior(X,curves[i],endpoint,outside,contact[i]);
  }
  Theorem def=topology_opened(require_crosscut_join(topology_state),fa_pair(X,Y),trim);
  Theorem contract=fa_both(exactContacts,fa_both(inComplement,fa_both(interior[0],interior[1])));
  contract=fol_rewrite_reverse(topology_matched(contract,get_thm(def)->f),def);
  Theorem result=fol_exists_intro(law.y,trim,contract);
  proof_profile_leave();fa_end_scopes(&scopes);return result;
}
static Theorem connected_complement_five_arcs(void) {
  const char *deps[]={"closed-curve-two-crosscuts","continuous-curve-complement-open","disjoint-crosscuts-join"};
  fa_prepare(deps,3);FiveScopes scopes;fa_begin(&scopes);
  ThmBody law=fa_law("connected-complement-five-arcs");Symbol g=law.x,whole=fa_image(X);
  Theorem given=logic_assume(g),simple=logic_and_left(given),connected=logic_and_right(given);
  simple=topology_matched(simple,unary(require_simple_closed_curve(topology_state),X));
  Theorem cont=logic_and_left(fol_rewrite(simple,topology_opened(require_simple_closed_curve(topology_state),X,X)));
  Theorem open=topology_implication("continuous-curve-complement-open",X,X,cont);
  Theorem ex=topology_implication("closed-curve-two-crosscuts",X,X,simple);
  Symbol witness=fol_witness(get_thm(ex)->y,true),record=unary(boolean.P0,witness),data=unary(boolean.P1,witness),jd=unary(boolean.P1,data),outer=unary(boolean.P0,jd),middle=unary(boolean.P1,jd);
  Theorem available=fol_exists_eliminate(ex),extrema=logic_and_left(available),two=logic_and_right(available);
  Theorem parts=fol_rewrite(two,topology_opened(require_two_crosscuts(topology_state),fa_pair(whole,record),data));
  Theorem outerData=fol_rewrite(logic_and_left(parts),topology_opened(require_outer_crosscut(topology_state),fa_pair(whole,record),outer));
  Theorem outerArc=logic_and_left(outerData),outerContact=logic_and_left(logic_and_right(logic_and_right(outerData)));
  Theorem tail=logic_and_right(logic_and_right(logic_and_right(parts))),middleContactData=logic_and_left(tail);tail=logic_and_right(tail);
  Theorem middleContact=logic_and_left(tail);tail=logic_and_right(tail);
  Theorem disjoint=logic_and_right(logic_and_right(tail));
  ThmBody targets=topology_application(get_thm(middleContactData)->y,require_arc_target_contacts(topology_state));
  Theorem middleArc=logic_and_left(fol_rewrite(middleContactData,topology_opened(require_arc_target_contacts(topology_state),targets.x,targets.y)));
  Symbol crosscuts=fa_pair(middle,outer);
  Theorem premise=fa_both(fa_both(open,connected),fa_both(fa_both(middleArc,outerArc),fa_both(fa_both(middleContact,outerContact),disjoint)));
  ex=topology_implication("disjoint-crosscuts-join",whole,crosscuts,premise);
  Symbol join=fol_witness(get_thm(ex)->y,true);Theorem joinContract=fol_exists_eliminate(ex);
  Symbol five=fa_pair(data,join);Theorem def=topology_opened(require_five_arcs(topology_state),fa_pair(whole,record),five);
  Theorem result=fol_rewrite_reverse(topology_matched(fa_both(two,joinContract),get_thm(def)->f),def);
  result=fol_exists_intro(law.y,fa_pair(record,five),fa_both(extrema,result));
  fa_end_scopes(&scopes);return result;
}
TopologyDerivation topology_five_arcs_derivation(const char *name) {
  if(!strcmp(name,"disjoint-crosscuts-join"))return disjoint_crosscuts_join;
  if(!strcmp(name,"connected-complement-five-arcs"))return connected_complement_five_arcs;
  return NULL;
}
