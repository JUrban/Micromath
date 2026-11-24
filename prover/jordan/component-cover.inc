#include "prover/jordan/frame-view.h"
/* Assemble finite interior cell coverage with one exterior component. */
static Theorem framed_grid_exterior_component_cover(void) {
  const char *deps[]={"finite-grid-set-component-cover","grid-polygon-complement-open","rectangle-exterior-component","component-enclosure-cover"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  fol_prove_unary(require_grid_cells(topology_state));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[7],additional[5];
  cell_scopes(folds,coordinates,axis,grid,extra);cell_coverage_scopes(named);
  Symbol ops[]={require_finite(topology_state),require_grid_cells(topology_state),require_rectangle_exterior(topology_state),require_plane_open(topology_state),require_closed_rectangle(topology_state)};
  for(unsigned i=0;i<5;++i)fol_fold_begin(additional+i,ops[i]);
  Symbol rectangle=boolean.P0,walk=boolean.P1,mesh=unary(boolean.P0,Y),inner=unary(boolean.P1,Y),closed=require_closed_rectangle(topology_state),open=require_open_rectangle(topology_state),component=require_path_component(topology_state),comp=require_plane_complement(topology_state),curve=unary(require_polygon_trace(topology_state),walk),outside=unary(comp,curve);
  Symbol ih=unary(boolean.P0,inner),iv=unary(boolean.P1,inner),innerSet=term(closed,ih,iv),outerSet=term(open,unary(boolean.P0,rectangle),unary(boolean.P1,rectangle));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("framed-grid-exterior-component-cover")->recipe);ThmBody goal=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=goal.x;
  Theorem given=logic_assume(g),first=logic_and_left(given),second=logic_and_right(given),frame=logic_and_left(first),polygon=logic_and_right(first);
  Theorem openedComplement=topology_implication("grid-polygon-complement-open",walk,mesh,polygon);
  Theorem exterior=topology_implication("rectangle-exterior-component",inner,curve,bool_implications_conjoin(openedComplement,logic_and_left(second)));
  Symbol p=fol_witness(get_thm(exterior)->y,true);Theorem chosen=fol_exists_eliminate(exterior),point=logic_and_left(chosen),included=logic_and_right(chosen);
  Theorem exteriorIncluded=included;
  Symbol fixed=term(component,p,outside);Theorem exteriorDef=topology_opened(require_rectangle_exterior(topology_state),ih,iv);
  included=topology_matched(included,set_subset(get_thm(exteriorDef)->out,fixed));
  included=logic_rewrite(included,proof_congruence(sets.Subset,exteriorDef,proof_refl(fixed)));
  Theorem openDef=topology_opened(require_plane_open(topology_state),outside,outside);
  Theorem typed=logic_and_left(logic_rewrite(topology_matched(openedComplement,get_thm(openDef)->out),openDef));
  Theorem cover=topology_implication("component-enclosure-cover",term(boolean.Pair,innerSet,outerSet),term(boolean.Pair,outside,p),bool_implications_conjoin(typed,bool_implications_conjoin(logic_and_right(second),included)));
  ThmBody body=topology_application(get_thm(fol_evaluate(p,fol_body(goal.y,true)))->f,boolean.And);Symbol all=body.y,q=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(q,fol_body(all,false)))->f,boolean.Impl),alternatives=topology_application(at.y,boolean.Or);Symbol h=term(boolean.And,g,at.x);
  Theorem member=logic_and_right(logic_assume(h)),rule=fol_all_eliminate(logic_weaken(h,cover),q);
  Theorem cases=logic_apply(rule,topology_matched(member,topology_application(get_thm(rule)->y,boolean.Impl).x));ThmBody options=topology_application(get_thm(cases)->y,boolean.Or);
  Symbol local=term(boolean.And,h,options.x),remote=term(boolean.And,h,options.y);
  Theorem premise=bool_implications_conjoin(bool_implications_conjoin(logic_weaken(local,frame),logic_and_right(logic_assume(local))),bool_implications_conjoin(logic_weaken(local,polygon),logic_weaken(local,member)));
  Theorem cells=topology_implication("finite-grid-set-component-cover",X,term(boolean.Pair,mesh,q),premise);
  Theorem left=logic_or_intro(topology_matched(cells,alternatives.y),alternatives.x,true),right=logic_or_intro(topology_matched(logic_and_right(logic_assume(remote)),alternatives.x),alternatives.y,false);
  Theorem every=fol_all_intro(all,logic_curry(logic_or_cases(cases,left,right)));
  Theorem result=fol_exists_intro(goal.y,p,bool_implications_conjoin(topology_matched(bool_implications_conjoin(point,exteriorIncluded),body.x),every));
  for(int i=4;i>=0;--i)fol_fold_end(additional+i);
  cell_coverage_end(named);cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}

/* Compatibility projection; the stronger theorem owns the geometric proof. */
static Theorem framed_grid_component_cover(void) {
  require_topology_theorem(topology_state,jordan_challenge("framed-grid-exterior-component-cover"));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("framed-grid-component-cover")->recipe);
  ThmBody goal=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Theorem strong=topology_implication("framed-grid-exterior-component-cover",X,Y,logic_assume(goal.x));
  Symbol p=fol_witness(get_thm(strong)->y,true);
  Theorem chosen=fol_exists_eliminate(strong);
  Theorem weak=bool_implications_conjoin(logic_and_left(logic_and_left(chosen)),logic_and_right(chosen));
  return fol_exists_intro(goal.y,p,topology_matched(weak,get_thm(fol_evaluate(p,fol_body(goal.y,true)))->f));
}

static Theorem grid_polygon_component_cover(void) {
  topology_polygon_frame_prepare();
  require_topology_theorem(topology_state,jordan_challenge("framed-grid-component-cover"));
  require_topology_theorem(topology_state,jordan_challenge("grid-cells-finite"));
  fol_prove_unary(require_grid_cells(topology_state));
  FolFold folds[12],coordinates[8],axis[3],grid[5],extra[5],named[7];
  cell_scopes(folds,coordinates,axis,grid,extra);cell_coverage_scopes(named);
  FolFold additional[2];fol_fold_begin(additional,require_finite(topology_state));fol_fold_begin(additional+1,require_grid_cells(topology_state));
  Symbol polygon=require_grid_polygon(topology_state),g=term(polygon,X,Y);
  PolygonFrameView view=topology_polygon_frame_view(X,Y,logic_assume(g));
  Symbol mesh=view.grid,outer=view.outer,inner=view.inner;
  Theorem box=view.frame;
  Theorem cover=topology_implication("framed-grid-component-cover",term(boolean.Pair,outer,X),term(boolean.Pair,mesh,inner),topology_polygon_frame_reachability_premise(&view));
  Symbol p=fol_witness(get_thm(cover)->y,true);Theorem selected=fol_exists_eliminate(cover);
  Theorem finite=topology_implication("grid-cells-finite",mesh,Y,bool_implications_conjoin(logic_and_left(logic_and_left(box)),logic_and_left(logic_and_right(box))));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("grid-polygon-component-cover")->recipe),goal=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).y,witness=term(boolean.Pair,mesh,p);
  Theorem result=fol_exists_intro(goal,witness,topology_matched(bool_implications_conjoin(finite,selected),get_thm(fol_evaluate(witness,fol_body(goal,true)))->f));
  fol_fold_end(additional+1);fol_fold_end(additional);
  cell_coverage_end(named);cell_end_scopes(folds,coordinates,axis,grid,extra);return result;
}
