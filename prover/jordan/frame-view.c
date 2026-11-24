#include "frame-view.h"

void topology_polygon_frame_prepare(void) {
  const char *deps[]={"grid-polygon-compact","compact-bounded","bounded-nested-squares","grid-polygon-frame","rectangle-open-in-closed"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_real_theorem(topology_state,real_challenge("real-neg-valid"));
  require_real_theorem(topology_state,real_challenge("real-set-membership"));
}
PolygonFrameView topology_polygon_frame_view(Symbol w,Symbol oldGrid,Theorem polygon) {
  PolygonFrameView v={0};v.walk=w;
  Symbol neg=require_real_neg(topology_state),closed=require_closed_rectangle(topology_state),open=require_open_rectangle(topology_state),poly=require_grid_polygon(topology_state);
  Symbol ops[]={neg,closed,open,poly,require_polygon_trace(topology_state),require_coordinate_grid(topology_state),require_finite(topology_state),require_plane_bounded(topology_state),require_plane_compact(topology_state)};
  FolFold folds[9];for(unsigned j=0;j<9;++j)fol_fold_begin(folds+j,ops[j]);
  v.trace=unary(require_polygon_trace(topology_state),w);Symbol g=get_thm(polygon)->x;
  Theorem compact=topology_implication("grid-polygon-compact",w,oldGrid,polygon);
  Theorem bounded=topology_implication("compact-bounded",v.trace,oldGrid,compact);
  Theorem nested=topology_implication("bounded-nested-squares",v.trace,oldGrid,bounded);
  Symbol radii=fol_witness(get_thm(nested)->y,true),r=unary(boolean.P0,radii),R=unary(boolean.P1,radii);
  Symbol a=term(boolean.Pair,unary(neg,r),r),b=term(boolean.Pair,unary(neg,R),R);
  v.inner=term(boolean.Pair,a,a);v.outer=term(boolean.Pair,b,b);v.inside=term(closed,a,a);v.outside=term(open,b,b);
  Theorem chosen=fol_exists_eliminate(nested),radius=logic_and_right(logic_and_left(chosen)),inclusions=logic_and_right(chosen);
  v.enclosed=fol_align_conclusion(logic_and_left(inclusions),set_subset(v.trace,v.inside));
  v.nested=fol_align_conclusion(logic_and_right(inclusions),set_subset(v.inside,v.outside));
  v.strictly_enclosed=topology_subset_chain(v.trace,v.inside,v.outside,v.enclosed,v.nested);
  Theorem boundary=topology_rectangle_open_closed_inclusion(b,b,g);
  Theorem inClosed=topology_subset_chain(v.trace,v.outside,term(closed,b,b),v.strictly_enclosed,boundary);
  Theorem positive=fol_rewrite_reverse(logic_and_left(radius),real_equation(topology_state,"real-set-membership",R,R));
  Theorem negative=fol_rewrite_reverse(logic_from_truth(g,real_truth(topology_state,"real-neg-valid",R,R)),real_equation(topology_state,"real-set-membership",unary(neg,R),unary(neg,R)));
  Theorem endpoints=bool_implications_conjoin(negative,positive);
  Theorem frame=topology_implication("grid-polygon-frame",w,term(boolean.Pair,oldGrid,v.outer),bool_implications_conjoin(polygon,bool_implications_conjoin(inClosed,bool_implications_conjoin(endpoints,endpoints))));
  Symbol own=unary(require_coordinate_grid(topology_state),unary(require_function_image(topology_state),w));
  Theorem pad=topology_opened(require_padded_grid(topology_state),own,v.outer);v.grid=get_thm(pad)->f;
  v.frame=logic_and_left(frame);
  v.polygon=fol_rewrite(fol_align_conclusion(logic_and_right(frame),term(poly,w,get_thm(pad)->out)),proof_congruence(poly,proof_refl(w),pad));
  for(int j=8;j>=0;--j)fol_fold_end(folds+j);
  return v;
}
Theorem topology_polygon_frame_pair_premise(const PolygonFrameView *v) {
  return bool_implications_conjoin(v->polygon,bool_implications_conjoin(v->frame,v->strictly_enclosed));
}
Theorem topology_polygon_frame_reachability_premise(const PolygonFrameView *v) {
  return bool_implications_conjoin(bool_implications_conjoin(v->frame,v->polygon),bool_implications_conjoin(v->enclosed,v->nested));
}
