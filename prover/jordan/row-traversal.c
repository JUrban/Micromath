#include "prover/topology/internal.h"
#include "prover/topology/coordinate-view.h"

/* The stopping interface is independent of grid geometry. Membership minimum
 * chooses the first event; the terminal index is always an admissible witness. */
typedef struct { FolFold plain[6],minimum; } StopScopes;
static void stop_scopes(StopScopes *s) {
  Symbol ops[]={require_natural(topology_state),require_successor(topology_state),require_natural_successor(topology_state),require_graph_apply(topology_state),require_ordinal(topology_state),sets.IsTransitiveSet};
  for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(s->plain+i,ops[i]);}
  fol_fold_binder_begin(&s->minimum,require_membership_minimum(topology_state),1);
}
static void stop_end(StopScopes *s) {
  fol_fold_end(&s->minimum);for(int i=5;i>=0;--i)fol_fold_end(s->plain+i);
}
static ThmBody row_statement(const char *name) {
  Symbol c=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
}
static Theorem row_apply(Theorem law,Theorem premise) {
  return fol_apply_bounded(law,premise,NULL);
}
static Theorem row_rewrite(Theorem fact,Theorem eq) {
  return fol_eq_rewrite_bounded(fact,eq,NULL);
}
static Theorem stop_natural_successor(Symbol n,Theorem natural) {
  Symbol g=get_thm(natural)->x,nat=require_natural(topology_state);
  natural=fol_align_conclusion(natural,unary(nat,n));
  Theorem law=logic_from_truth(g,topology_walk_natural_next(n));
  return row_rewrite(law,fol_predicate_congruence(topology_walk_next_as_successor(n,natural),unary(nat,context.Bvar0)));
}
static Theorem stop_ordinal(Symbol n,Theorem natural) {
  natural=fol_align_conclusion(natural,unary(require_natural(topology_state),n));
  return logic_and_left(fol_rewrite(natural,topology_opened(require_natural(topology_state),n,n)));
}
static Theorem stop_transitive(Symbol n,Theorem natural) {
  Theorem ordinal=stop_ordinal(n,natural);
  Theorem transitive=logic_and_left(fol_rewrite(ordinal,topology_opened(require_ordinal(topology_state),n,n)));
  return fol_rewrite(transitive,set_definition(sets.IsTransitiveSet,n,n));
}
static Theorem finite_first_event(void) {
  const char *deps[]={"membership-minimum","successor-membership"};
  for(unsigned i=0;i<2;++i)require_set_theory_theorem(topology_state,set_theory_challenge(deps[i]));
  StopScopes scopes;stop_scopes(&scopes);
  ThmBody statement=row_statement("finite-first-event");Symbol g=statement.x,n=boolean.P0,domain=unary(require_successor(topology_state),n),apply=require_graph_apply(topology_state);
  Symbol event=ite_round(term(apply,ctx_lift(Y),context.Bvar0));
  Symbol body=term(boolean.And,set_in(context.Bvar0,ctx_lift(domain)),term(boolean.Or,eq_value(context.Bvar0,ctx_lift(n)),event));
  Symbol exists=quant_exists(body),minimum=unary(require_membership_minimum(topology_state),body);
  Theorem natural=logic_assume(g),self=topology_exact_under(g,proof_refl(n));
  Theorem terminal=fol_rewrite_reverse(logic_or_intro(self,set_in(n,n),true),topology_exact_truth(topology_walk_set_truth("successor-membership",n,n)));
  Theorem qualifies=bool_implications_conjoin(terminal,logic_or_intro(self,ite_round(term(apply,Y,n)),false));
  Theorem nonempty=fol_exists_intro(exists,n,qualifies);
  Theorem chosen=topology_walk_set_apply("membership-minimum",body,body,nonempty);
  Theorem selected=logic_and_left(chosen);
  selected=fol_rewrite(selected,topology_chain(ite_round_definition(ctx_let(minimum,body)),fol_evaluate(minimum,body)));
  Theorem bound=logic_and_left(selected),stop=logic_and_right(selected),earlier=logic_and_right(chosen);
  Symbol evaluated=get_thm(fol_evaluate(minimum,fol_body(statement.y,true)))->f;
  ThmBody at=topology_application(evaluated,boolean.And),rest=topology_application(at.y,boolean.And);Symbol all=rest.x,j=fol_witness(all,false);
  ThmBody test=topology_application(get_thm(fol_evaluate(j,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,test.x),eventJ=ite_round(term(apply,Y,j)),q=term(boolean.And,h,eventJ);
  Theorem inside=fol_align_conclusion(logic_extract(q,test.x),set_in(j,minimum));
  Theorem transitive=stop_transitive(domain,stop_natural_successor(n,natural));
  Theorem inDomain=set_theory_transitive_member(domain,minimum,j,logic_weaken(q,transitive),logic_weaken(q,bound),inside);
  Theorem candidate=bool_implications_conjoin(inDomain,logic_or_intro(logic_and_right(logic_assume(q)),eq_value(j,n),true));
  Theorem denied=row_apply(fol_all_eliminate(logic_weaken(q,earlier),j),inside);
  Symbol predicateValue=get_thm(fol_evaluate(j,body))->f;
  candidate=fol_align_conclusion(candidate,predicateValue);
  denied=fol_align_conclusion(denied,unary(boolean.Not,predicateValue));
  Theorem absent=topology_negate_after_contradiction(logic_contradiction(candidate,denied,boolean.False));
  Theorem prefix=fol_all_intro(all,logic_curry(fol_align_conclusion(absent,test.y)));
  Theorem result=fol_exists_intro(statement.y,minimum,bool_implications_conjoin(bound,bool_implications_conjoin(prefix,stop)));
  stop_end(&scopes);return result;
}
static Theorem finite_stopped_sequence(void) {
  require_topology_theorem(topology_state,jordan_challenge("finite-first-event"));
  require_topology_theorem(topology_state,jordan_challenge("finite-sequence-constant"));
  const char *deps[]={"nat-member","ordinal-subset-order","successor-membership"};
  for(unsigned j=0;j<3;++j)require_set_theory_theorem(topology_state,set_theory_challenge(deps[j]));
  StopScopes scopes;stop_scopes(&scopes);
  ThmBody statement=row_statement("finite-stopped-sequence");Symbol g=statement.x,n=boolean.P0,f=boolean.P1,domain=unary(require_successor(topology_state),n);
  Theorem given=logic_assume(g),natural=logic_and_left(given),steps=logic_and_right(given);
  Theorem existence=topology_implication("finite-first-event",X,Y,natural);Symbol k=fol_witness(get_thm(existence)->y,true);
  Theorem chosen=fol_exists_eliminate(existence),bound=logic_and_left(chosen),rest=logic_and_right(chosen),prefix=logic_and_left(rest),stop=logic_and_right(rest);
  Theorem successorNatural=stop_natural_successor(n,natural);
  Theorem nk=topology_walk_set_apply("nat-member",domain,k,bool_implications_conjoin(successorNatural,bound));
  Theorem comparison=topology_walk_set_apply("ordinal-subset-order",k,n,bool_implications_conjoin(stop_ordinal(k,nk),stop_ordinal(n,natural)));
  Theorem order=fol_rewrite(bound,topology_exact_truth(topology_walk_set_truth("successor-membership",n,k)));
  Theorem subset=row_rewrite(order,logic_eq_symmetry(comparison));
  Theorem schema=topology_truth("finite-sequence-constant",k,f);ThmBody rule=topology_application(get_thm(schema)->f,boolean.Impl),premise=topology_application(rule.x,boolean.And);
  Symbol all=premise.y,j=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(j,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x);Theorem member=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(j,k));
  Theorem originalIndex=topology_subset_member(j,k,n,logic_weaken(h,subset),member);
  Theorem absent=row_apply(fol_all_eliminate(logic_weaken(h,prefix),j),member);
  Theorem step=row_apply(fol_all_eliminate(logic_weaken(h,steps),j),originalIndex);
  step=row_apply(step,absent);
  Theorem every=fol_all_intro(all,logic_curry(fol_align_conclusion(step,at.y)));
  Theorem same=topology_implication("finite-sequence-constant",k,f,bool_implications_conjoin(nk,every));
  Theorem result=fol_exists_intro(statement.y,k,bool_implications_conjoin(bound,bool_implications_conjoin(same,bool_implications_conjoin(prefix,stop))));
  stop_end(&scopes);return result;
}
typedef struct {FolFold uniform[12],local[12];} RowScopes;
static void row_scopes(RowScopes *s) {
  topology_uniform_scopes(s->uniform);
  Symbol ops[]={require_grid_cell(topology_state),require_grid_cells(topology_state),require_grid_cell_record(topology_state),require_grid_cell_point(topology_state),require_path_component(topology_state),require_closed_rectangle(topology_state),require_edge_midpoint(topology_state),require_grid_edge_components(topology_state),require_grid_point_components(topology_state),require_complex_pair(topology_state),require_next_coordinate(topology_state),require_real(topology_state)};
  for(unsigned j=0;j<12;++j){proof_recipes_add_constructor(ops[j]);fol_fold_begin(s->local+j,ops[j]);}
}
static void row_end(RowScopes *s) {
  for(int j=11;j>=0;--j)fol_fold_end(s->local+j);
  topology_uniform_end(s->uniform);
}
static Theorem grid_cell_edge_label(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-cell-record-member"));
  require_topology_theorem(topology_state,jordan_challenge("grid-cell-record-geometry"));
  RowScopes scopes;row_scopes(&scopes);
  ThmBody statement=row_statement("grid-cell-edge-label");Symbol g=statement.x,e=boolean.P0,c=boolean.P1,grid=unary(boolean.P0,Y),ambient=unary(boolean.P1,Y);
  Symbol record=require_grid_cell_record(topology_state),point=require_grid_cell_point(topology_state),component=require_path_component(topology_state),closed=require_closed_rectangle(topology_state);
  Symbol canonical=unary(record,c),midpoint=unary(require_edge_midpoint(topology_state),e),cells=unary(require_grid_cells(topology_state),grid),value=term(component,unary(point,c),ambient);
  Symbol predicate=set_in(ctx_lift(midpoint),term(closed,unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0))),selected=set_select(cells,predicate),body=term(component,unary(point,context.Bvar0),ctx_lift(ambient));
  Theorem given=logic_assume(g),catalog=topology_implication("grid-cell-record-member",c,grid,logic_and_left(given));
  Theorem geometry=logic_from_truth(g,topology_truth("grid-cell-record-geometry",c,c));
  Theorem contains=row_rewrite(logic_and_right(given),topology_guarded_argument(sets.In,logic_eq_symmetry(logic_and_left(geometry)),midpoint,true));
  Theorem selectMembership=topology_chain(set_select_membership(canonical,cells,predicate),proof_congruence(boolean.And,proof_refl(set_in(canonical,cells)),fol_evaluate(canonical,predicate)));
  Theorem selection=fol_rewrite_reverse(bool_implications_conjoin(catalog,contains),selectMembership);
  Theorem equal=fol_object_congruence(logic_eq_symmetry(logic_and_right(geometry)),term(component,context.Bvar0,ctx_lift(ambient)));
  Theorem image=set_image_membership(value,selected,body),exists=fol_exists_intro(get_thm(image)->f,canonical,bool_implications_conjoin(selection,equal));
  Theorem member=fol_rewrite_reverse(exists,image);
  Theorem label=topology_opened(require_grid_edge_components(topology_state),e,Y);
  label=topology_chain(label,topology_opened(require_grid_point_components(topology_state),midpoint,Y));
  label=topology_chain(label,fol_equal(get_thm(label)->f,set_image(selected,body)));
  Theorem result=fol_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(value),label));
  row_end(&scopes);return result;
}
static Theorem grid_cell_vertical_side_midpoints(void) {
  const char *deps[]={"grid-cell-edge-label","axis-edge-midpoint","real-midpoint-bounds","closed-rectangle-coordinates"};
  for(unsigned j=0;j<4;++j)require_topology_theorem(topology_state,jordan_challenge(deps[j]));
  require_real_theorem(topology_state,real_challenge("real-le-linear"));
  RowScopes scopes;row_scopes(&scopes);
  Symbol g=row_statement("grid-cell-vertical-side-midpoints").x,grid=unary(boolean.P0,Y),next=require_next_coordinate(topology_state);
  Symbol a=unary(boolean.P0,boolean.P0),b=unary(boolean.P1,boolean.P0),d=unary(boolean.P0,boolean.P1),e=unary(boolean.P1,boolean.P1);
  Symbol pair=require_complex_pair(topology_state),midpoint=require_edge_midpoint(topology_state),closed=require_closed_rectangle(topology_state),add=require_real_add(topology_state),mul=require_real_mul(topology_state),inv=require_real_inv(topology_state);
  Symbol mean=term(mul,term(add,d,e),unary(inv,term(add,boolean.True,boolean.True)));
  Theorem given=logic_assume(g),axes=fol_rewrite(given,topology_opened(require_grid_cell(topology_state),X,grid));
  Theorem hparts=fol_rewrite(logic_and_left(axes),topology_opened(next,boolean.P0,unary(boolean.P0,grid)));
  Theorem vparts=fol_rewrite(logic_and_right(axes),topology_opened(next,boolean.P1,unary(boolean.P1,grid)));
  Theorem hstrict=logic_and_left(logic_and_right(logic_and_right(hparts))),vstrict=logic_and_left(logic_and_right(logic_and_right(vparts)));
  Theorem bounds=topology_implication("real-midpoint-bounds",d,e,vstrict);
  Theorem vertical=bool_implications_conjoin(topology_strict_to_weak(d,mean,logic_and_left(logic_and_right(bounds))),topology_strict_to_weak(mean,e,logic_and_right(logic_and_right(bounds))));
  Theorem weak=topology_strict_to_weak(a,b,hstrict),sides[2];Symbol normals[]={a,b};
  for(unsigned side=0;side<2;++side){
    Symbol u=normals[side],edge=term(boolean.Pair,term(pair,u,d),term(pair,u,e));
    Theorem refl=fol_rewrite(logic_from_truth(g,real_truth(topology_state,"real-le-linear",u,u)),bool_or_idempotent(term(require_real_le(topology_state),u,u)));
    Theorem horizontal=side?bool_implications_conjoin(weak,refl):bool_implications_conjoin(refl,weak);
    Theorem coordinates=topology_truth("closed-rectangle-coordinates",term(boolean.Pair,u,mean),X);
    Theorem inside=row_rewrite(bool_implications_conjoin(horizontal,vertical),logic_eq_symmetry(logic_from_truth(g,coordinates)));
    Theorem mid=logic_and_left(logic_from_truth(g,topology_truth("axis-edge-midpoint",term(boolean.Pair,u,boolean.P1),Y)));
    mid=fol_align_conclusion(mid,eq_value(unary(midpoint,edge),term(pair,u,mean)));
    inside=row_rewrite(inside,topology_guarded_argument(sets.In,logic_eq_symmetry(mid),term(closed,boolean.P0,boolean.P1),false));
    sides[side]=inside;
  }
  Theorem result=bool_implications_conjoin(sides[0],sides[1]);row_end(&scopes);return result;
}
static Theorem grid_cell_vertical_side_labels(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-cell-vertical-side-midpoints"));
  require_topology_theorem(topology_state,jordan_challenge("grid-cell-edge-label"));
  RowScopes scopes;row_scopes(&scopes);Symbol g=row_statement("grid-cell-vertical-side-labels").x;
  Theorem given=logic_assume(g),midpoints=topology_implication("grid-cell-vertical-side-midpoints",X,Y,given),parts[]={logic_and_left(midpoints),logic_and_right(midpoints)},sides[2];
  for(unsigned side=0;side<2;++side){
    Symbol point=topology_application(get_thm(parts[side])->y,sets.In).x;
    Symbol edge=topology_application(point,require_edge_midpoint(topology_state)).x;
    sides[side]=topology_implication("grid-cell-edge-label",term(boolean.Pair,edge,X),Y,bool_implications_conjoin(given,parts[side]));
  }
  Theorem result=bool_implications_conjoin(sides[0],sides[1]);row_end(&scopes);return result;
}
static Theorem polygon_occupied_edge_index(void) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-omit-from-indices"));
  Symbol omit=require_polygon_omits_edge(topology_state),same=require_same_grid_edge(topology_state),edge=require_polygon_edge(topology_state);
  FolFold folds[3];Symbol ops[]={omit,same,edge};for(unsigned j=0;j<3;++j){proof_recipes_add_constructor(ops[j]);fol_fold_begin(folds+j,ops[j]);}
  ThmBody statement=row_statement("polygon-occupied-edge-index");Symbol outer=statement.x,exists=statement.y,g=term(boolean.And,outer,unary(boolean.Not,exists));
  Theorem given=logic_and_left(logic_assume(g));
  Theorem schema=topology_truth("polygon-omit-from-indices",X,Y);ThmBody rule=topology_application(get_thm(schema)->f,boolean.Impl),premise=topology_application(rule.x,boolean.And);
  Symbol all=premise.y,i=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x),equal=term(same,term(edge,X,i),Y),q=term(boolean.And,h,equal);
  Theorem witness=fol_exists_intro(exists,i,bool_implications_conjoin(logic_extract(q,at.x),logic_and_right(logic_assume(q))));
  Theorem denied=topology_negate_after_contradiction(logic_contradiction(witness,logic_extract(q,unary(boolean.Not,exists)),boolean.False));
  Theorem every=fol_all_intro(all,logic_curry(fol_align_conclusion(denied,at.y)));
  Theorem omitted=topology_implication("polygon-omit-from-indices",X,Y,bool_implications_conjoin(logic_and_left(given),every));
  Theorem contradiction=logic_contradiction(omitted,fol_align_conclusion(logic_and_right(given),unary(boolean.Not,get_thm(omitted)->y)),boolean.False);
  Theorem twice=topology_negate_after_contradiction(contradiction);
  Theorem result=fol_rewrite(twice,boolean_equation(get_thm(twice)->y,exists,1,&exists));
  for(int j=2;j>=0;--j)fol_fold_end(folds+j);
  return result;
}
static Theorem polygon_occupied_label(void) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-occupied-edge-index"));
  require_topology_theorem(topology_state,jordan_challenge("grid-edge-components-same"));
  RowScopes scopes;row_scopes(&scopes);FolFold folds[5];
  Symbol trace=require_polygon_trace(topology_state),comp=require_plane_complement(topology_state),omit=require_polygon_omits_edge(topology_state),ops[]={trace,comp,omit,require_polygon_edge(topology_state),require_same_grid_edge(topology_state)};
  for(unsigned j=0;j<5;++j){proof_recipes_add_constructor(ops[j]);fol_fold_begin(folds+j,ops[j]);}
  ThmBody statement=row_statement("polygon-occupied-label");Symbol g=statement.x,w=boolean.P0,e=boolean.P1,grid=unary(boolean.P0,Y),c=unary(boolean.P1,Y);
  Symbol data=term(boolean.Pair,grid,unary(comp,unary(trace,w))),edge=require_polygon_edge(topology_state);
  Theorem given=logic_assume(g),rest=logic_and_right(given),existence=topology_implication("polygon-occupied-edge-index",w,e,bool_implications_conjoin(logic_and_left(given),logic_and_left(rest)));
  Symbol i=fol_witness(get_thm(existence)->y,true);Theorem chosen=fol_exists_eliminate(existence),bound=logic_and_left(chosen),same=logic_and_right(chosen);
  Theorem equal=topology_implication("grid-edge-components-same",term(boolean.Pair,term(edge,w,i),e),data,same);
  Theorem member=row_rewrite(logic_and_right(rest),topology_guarded_argument(sets.In,logic_eq_symmetry(equal),c,true));
  Theorem result=fol_exists_intro(statement.y,i,bool_implications_conjoin(bound,member));
  for(int j=4;j>=0;--j)fol_fold_end(folds+j);
  row_end(&scopes);return result;
}
typedef struct {FolFold cell,side;} RowShapes;
static void row_shapes(RowShapes *s) {
  fol_unfold_begin(&s->cell,require_grid_row_cell(topology_state));
  fol_unfold_begin(&s->side,require_grid_row_side(topology_state));
}
static void row_shapes_end(RowShapes *s) {fol_fold_end(&s->side);fol_fold_end(&s->cell);}
typedef struct {
  Symbol guard,w,grid,span,q,p,n,domain,row,outside,exterior,data;
  Symbol labelBody,eventBody,labelGraph,eventGraph;
  Theorem polygon,coordinate,vertical,nonzero,terminal,natural;
  CoordinateWalkView coordinateView;
  bool occupied;
} RowScan;
static Symbol row_scan_cell(RowScan *r,Symbol i) {return term(require_grid_row_cell(topology_state),r->row,i);}
static Symbol row_scan_side(RowScan *r,Symbol i) {return term(require_grid_row_side(topology_state),r->row,i);}
static Symbol row_scan_component(RowScan *r,Symbol i) {
  return term(require_path_component(topology_state),unary(require_grid_cell_point(topology_state),row_scan_cell(r,i)),r->outside);
}
static Symbol row_scan_event(RowScan *r,Symbol i) {
  Symbol side=row_scan_side(r,unary(require_natural_successor(topology_state),i));
  return term(boolean.And,set_in(i,r->n),unary(boolean.Not,term(require_polygon_omits_edge(topology_state),r->w,side)));
}
static Theorem row_scan_adjacent(RowScan *r,Symbol i,Theorem member) {
  return topology_coordinate_walk_adjacent(&r->coordinateView,i,member);
}
static Theorem row_scan_valid(RowScan *r,Symbol i,Theorem member) {
  Symbol g=get_thm(member)->x,op=require_grid_cell(topology_state);
  Theorem shape=topology_opened(require_grid_row_cell(topology_state),r->row,i);
  Theorem both=bool_implications_conjoin(row_scan_adjacent(r,i,member),logic_weaken(g,r->vertical));
  Theorem opened=topology_opened(op,get_thm(shape)->f,r->grid);
  Theorem result=fol_rewrite_reverse(fol_align_conclusion(both,get_thm(opened)->f),opened);
  return fol_rewrite_reverse(result,proof_congruence(op,shape,proof_refl(r->grid)));
}
static Theorem row_scan_different(Symbol i,Symbol n,Theorem member) {
  Symbol g=get_thm(member)->x,h=term(boolean.And,g,eq_value(i,n));
  Theorem same=topology_guarded_argument(sets.In,logic_and_right(logic_assume(h)),n,false);
  Theorem self=row_rewrite(logic_weaken(h,member),same);
  Theorem absent=logic_from_truth(h,topology_walk_set_truth("membership-irreflexive",n,n));
  return topology_negate_after_contradiction(logic_contradiction(fol_align_conclusion(self,set_in(n,n)),absent,boolean.False));
}
static Theorem row_scan_value(RowScan *r,Symbol i,Theorem bound,Theorem selection,bool terminal) {
  Symbol cell=row_scan_component(r,i),test=eq_value(i,r->n);
  Theorem value=topology_finite_label_value(r->domain,r->labelBody,i,bound);
  Theorem chosen=bool_implication_transitive(fol_align_conclusion(selection,terminal?test:unary(boolean.Not,test)),topology_paste_selection(test,r->exterior,cell,terminal));
  return topology_equal_chain(value,chosen);
}
static Theorem row_scan_event_value(RowScan *r,Symbol i,Theorem bound) {
  Theorem value=topology_finite_label_value(r->domain,r->eventBody,i,bound);
  Theorem rounded=fol_object_congruence(value,ite_round(context.Bvar0));
  Symbol target=topology_application(get_thm(value)->y,equality_axioms.Eq).y;
  rounded=topology_equal_chain(rounded,topology_exact_under(get_thm(bound)->x,proof_symm(logic_proposition(target))));
  return fol_align_conclusion(rounded,eq_value(ite_round(term(require_graph_apply(topology_state),r->eventGraph,i)),row_scan_event(r,i)));
}
static Theorem row_scan_cross(RowScan *r,Symbol i,Theorem member,Theorem nextMember,Theorem omitted) {
  RowShapes shapes;row_shapes(&shapes);
  Symbol next=require_natural_successor(topology_state),apply=require_graph_apply(topology_state),f=r->q,k=unary(next,i),g=get_thm(member)->x;
  Symbol a=term(apply,f,i),b=term(apply,f,k),c=term(apply,f,unary(next,k));
  Symbol descriptor=term(boolean.Pair,term(boolean.Pair,a,term(boolean.Pair,b,c)),r->span);
  Theorem condition=bool_implications_conjoin(bool_implications_conjoin(bool_implications_conjoin(row_scan_adjacent(r,i,member),row_scan_adjacent(r,k,nextMember)),logic_weaken(g,r->vertical)),bool_implications_conjoin(logic_weaken(g,r->polygon),omitted));
  Theorem joined=topology_implication("vertical-cell-points-joined",descriptor,term(boolean.Pair,r->grid,r->w),condition);
  Symbol point=require_grid_cell_point(topology_state),left=unary(point,row_scan_cell(r,i)),right=unary(point,row_scan_cell(r,k));
  Theorem result=topology_implication("path-component-equal",term(boolean.Pair,left,right),r->outside,joined);
  result=fol_align_conclusion(result,eq_value(row_scan_component(r,i),row_scan_component(r,k)));
  row_shapes_end(&shapes);return result;
}
static Theorem row_scan_terminal(RowScan *r,Symbol i,Theorem member,Theorem nextIsEnd) {
  RowShapes shapes;row_shapes(&shapes);
  Symbol g=get_thm(member)->x,next=unary(require_natural_successor(topology_state),i),side=row_scan_side(r,next),midpoint=require_edge_midpoint(topology_state),point=unary(midpoint,side),cell=row_scan_cell(r,i);
  Theorem endpoint=topology_guarded_argument(require_grid_row_side(topology_state),nextIsEnd,r->row,true);
  Theorem mid=fol_object_congruence(endpoint,unary(midpoint,context.Bvar0));
  Theorem inExterior=row_rewrite(logic_weaken(g,r->terminal),topology_guarded_argument(sets.In,logic_eq_symmetry(mid),r->exterior,false));
  Theorem component=fol_rewrite(inExterior,topology_component_member(point,r->p,r->outside));
  Theorem cellShape=topology_opened(require_grid_row_cell(topology_state),r->row,i);
  cell=get_thm(cellShape)->f;
  Theorem valid=fol_rewrite(row_scan_valid(r,i,member),proof_congruence(require_grid_cell(topology_state),cellShape,proof_refl(r->grid)));
  Theorem inside=logic_and_right(topology_implication("grid-cell-vertical-side-midpoints",cell,r->data,valid));
  Symbol closed=term(require_closed_rectangle(topology_state),unary(boolean.P0,cell),unary(boolean.P1,cell));
  inside=fol_align_conclusion(inside,set_in(point,closed));
  Theorem joined=topology_implication("grid-cell-boundary-joined",term(boolean.Pair,cell,r->w),term(boolean.Pair,r->grid,point),
    bool_implications_conjoin(bool_implications_conjoin(valid,logic_weaken(g,r->polygon)),bool_implications_conjoin(inside,logic_and_left(component))));
  Theorem from=topology_implication("path-component-equal",term(boolean.Pair,r->p,point),r->outside,logic_and_right(component));
  Theorem to=topology_implication("path-component-equal",term(boolean.Pair,point,unary(require_grid_cell_point(topology_state),cell)),r->outside,joined);
  Theorem result=logic_eq_symmetry(topology_equal_chain(from,to));
  result=fol_align_conclusion(result,eq_value(row_scan_component(r,i),r->exterior));
  row_shapes_end(&shapes);return result;
}
static Theorem row_scan_step(RowScan *r,Symbol i,Theorem member,Theorem noEvent) {
  Symbol g=get_thm(member)->x,k=unary(require_natural_successor(topology_state),i);Theorem oldBound,nextBound;
  topology_finite_index_bounds(r->n,i,logic_weaken(g,r->natural),member,&oldBound,&nextBound);
  oldBound=fol_align_conclusion(oldBound,set_in(i,r->domain));nextBound=fol_align_conclusion(nextBound,set_in(k,r->domain));
  Theorem event=row_scan_event_value(r,i,oldBound);
  noEvent=row_rewrite(noEvent,fol_predicate_congruence(event,unary(boolean.Not,context.Bvar0)));
  Symbol omit=term(require_polygon_omits_edge(topology_state),r->w,row_scan_side(r,k)),atoms[]={set_in(i,r->n),omit};
  Theorem implication=fol_rewrite(noEvent,boolean_equation(get_thm(noEvent)->y,term(boolean.Impl,atoms[0],omit),2,atoms));
  Theorem omitted=row_apply(implication,member);
  Theorem left=row_scan_value(r,i,oldBound,row_scan_different(i,r->n,member),false);
  Theorem alternatives=fol_rewrite(nextBound,topology_exact_truth(topology_walk_set_truth("successor-membership",r->n,k)));
  ThmBody options=topology_application(get_thm(alternatives)->y,boolean.Or);Symbol cases[]={options.x,options.y};Theorem branches[2];
  for(unsigned last=0;last<2;++last){
    Symbol h=term(boolean.And,g,cases[last]);Theorem choice=logic_and_right(logic_assume(h)),from=logic_weaken(h,left);
    Theorem crossing;
    if(last && r->occupied){
      Theorem side=topology_guarded_argument(require_grid_row_side(topology_state),choice,r->row,true);
      Theorem move=topology_guarded_argument(require_polygon_omits_edge(topology_state),side,r->w,true);
      Theorem omitsEnd=row_rewrite(logic_weaken(h,omitted),move);
      Theorem denied=logic_weaken(h,r->terminal);
      omitsEnd=fol_align_conclusion_bounded(omitsEnd,topology_application(get_thm(denied)->y,boolean.Not).x,NULL);
      crossing=logic_contradiction(omitsEnd,denied,eq_value(row_scan_component(r,i),r->exterior));
    }else crossing=last?row_scan_terminal(r,i,logic_weaken(h,member),choice):row_scan_cross(r,i,logic_weaken(h,member),choice,logic_weaken(h,omitted));
    Theorem selected=last?choice:row_scan_different(k,r->n,choice);
    Theorem to=row_scan_value(r,k,logic_weaken(h,nextBound),selected,last);
    branches[last]=topology_equal_chain(from,topology_equal_chain(crossing,logic_eq_symmetry(to)));
  }
  return logic_or_cases(alternatives,branches[0],branches[1]);
}
static Theorem grid_row_route(bool occupied) {
  if(occupied)require_set_theory_theorem(topology_state,set_theory_challenge("nat-predecessor"));
  const char *deps[]={"finite-stopped-sequence","polygon-occupied-label","grid-cell-vertical-side-labels","grid-cell-vertical-side-midpoints","vertical-cell-points-joined","grid-cell-boundary-joined","path-component-equal"};
  for(unsigned j=0;j<sizeof(deps)/sizeof(*deps);++j)require_topology_theorem(topology_state,jordan_challenge(deps[j]));
  const char *setsDeps[]={"membership-irreflexive","successor-membership","ordinal-zero-order"};for(unsigned j=0;j<3;++j)require_set_theory_theorem(topology_state,set_theory_challenge(setsDeps[j]));
  (void)fun_graph_value(topology_state,X,Y,X);
  RowScopes scopes;row_scopes(&scopes);StopScopes stopScopes;stop_scopes(&stopScopes);FolFold folds[11],graphFold;
  Symbol polygon=require_grid_polygon(topology_state),coordinate=require_coordinate_walk(topology_state),omit=require_polygon_omits_edge(topology_state),trace=require_polygon_trace(topology_state),complement=require_plane_complement(topology_state),valid=require_rectilinear_walk(topology_state),component=require_path_component(topology_state),apply=require_graph_apply(topology_state);
  Symbol ops[]={polygon,coordinate,omit,trace,complement,valid,require_polygon_edge(topology_state),require_vertex_simple_walk(topology_state),require_grid_row_cell(topology_state),require_grid_row_side(topology_state),require_path_joined(topology_state)};
  for(unsigned j=0;j<11;++j){proof_recipes_add_constructor(ops[j]);fol_fold_begin(folds+j,ops[j]);}
  proof_recipes_add_constructor(require_grid_row_cell(topology_state));proof_recipes_add_constructor(require_grid_row_side(topology_state));
  fol_fold_binder_begin(&graphFold,require_function_graph(topology_state),2);
  ThmBody statement=row_statement(occupied?"grid-row-boundary-label":"grid-row-boundary-or-exterior");RowScan r={.occupied=occupied};r.guard=statement.x;r.w=boolean.P0;r.grid=unary(boolean.P0,boolean.P1);r.span=unary(boolean.P1,boolean.P1);r.q=unary(boolean.P0,Y);r.p=unary(boolean.P1,Y);r.n=topology_walk_count(r.q);r.domain=unary(require_successor(topology_state),r.n);r.row=term(boolean.Pair,r.q,r.span);
  r.outside=unary(complement,unary(trace,r.w));r.exterior=term(component,r.p,r.outside);r.data=term(boolean.Pair,r.grid,r.outside);
  Theorem given=logic_assume(r.guard),rest=logic_and_right(given),types=logic_and_left(rest),tail=logic_and_right(rest);r.polygon=logic_and_left(given);r.coordinate=logic_and_left(types);r.vertical=logic_and_right(types);r.nonzero=logic_and_left(tail);r.terminal=logic_and_right(tail);
  r.coordinateView=topology_coordinate_walk_view(r.q,unary(boolean.P0,r.grid),r.coordinate);
  r.natural=topology_coordinate_walk_natural(&r.coordinateView);
  Symbol i=context.Bvar0,liftedRow=ctx_lift(r.row),cell=term(require_grid_row_cell(topology_state),liftedRow,i);
  Symbol componentBody=term(component,unary(require_grid_cell_point(topology_state),cell),ctx_lift(r.outside));
  r.labelBody=ite(eq_value(i,ctx_lift(r.n)),ctx_lift(r.exterior),componentBody);
  Symbol side=term(require_grid_row_side(topology_state),liftedRow,unary(require_natural_successor(topology_state),i));
  r.eventBody=term(boolean.And,set_in(i,ctx_lift(r.n)),unary(boolean.Not,term(omit,ctx_lift(r.w),side)));
  Symbol graph=require_function_graph(topology_state);r.labelGraph=term(graph,r.domain,r.labelBody);r.eventGraph=term(graph,r.domain,r.eventBody);
  Theorem schema=topology_truth("finite-stopped-sequence",term(boolean.Pair,r.n,r.labelGraph),r.eventGraph);ThmBody rule=topology_application(get_thm(schema)->f,boolean.Impl),premise=topology_application(rule.x,boolean.And);
  Symbol all=premise.y,k=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(all,false)))->f,boolean.Impl),step=topology_application(at.y,boolean.Impl);
  Symbol h=term(boolean.And,r.guard,at.x),q=term(boolean.And,h,step.x);
  proof_profile_enter("row traversal: adjacent component transport");
  Theorem adjacent=row_scan_step(&r,k,fol_align_conclusion(logic_extract(q,at.x),set_in(k,r.n)),logic_and_right(logic_assume(q)));
  Theorem every=fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(adjacent,step.y))));
  Theorem stopped=topology_implication("finite-stopped-sequence",term(boolean.Pair,r.n,r.labelGraph),r.eventGraph,bool_implications_conjoin(r.natural,every));
  proof_profile_leave();proof_profile_enter("row traversal: resolve first stop");
  Symbol stop=fol_witness(get_thm(stopped)->y,true);Theorem chosen=fol_exists_eliminate(stopped),bound=logic_and_left(chosen),more=logic_and_right(chosen),same=logic_and_left(more),cases=logic_and_right(logic_and_right(more));
  Theorem zeroOrder=topology_walk_set_apply("ordinal-zero-order",r.n,r.n,stop_ordinal(r.n,r.natural));
  Theorem zeroMember=row_rewrite(r.nonzero,logic_eq_symmetry(zeroOrder));
  Theorem zeroBound=topology_natural_zero_successor(r.n,r.natural),initial=row_scan_value(&r,boolean.False,zeroBound,row_scan_different(boolean.False,r.n,zeroMember),false);
  ThmBody alternatives=topology_application(get_thm(cases)->y,boolean.Or),target=occupied?(ThmBody){.y=statement.y}:topology_application(statement.y,boolean.Or);Symbol choices[]={alternatives.x,alternatives.y};Theorem branches[2];
  for(unsigned last=0;last<2;++last){
    Symbol g=term(boolean.And,r.guard,choices[last]);Theorem choice=logic_and_right(logic_assume(g)),value;
    if(!last && occupied){
      Theorem pred=topology_walk_set_apply("nat-predecessor",r.n,r.n,bool_implications_conjoin(r.natural,r.nonzero));
      Symbol j=unary(sets.Bigunion,r.n);
      Theorem pn=logic_and_left(pred),succ=logic_and_right(pred);
      Theorem self=topology_exact_under(r.guard,proof_refl(j));
      Theorem jm=fol_rewrite_reverse(logic_or_intro(self,set_in(j,j),true),topology_exact_truth(topology_walk_set_truth("successor-membership",j,j)));
      jm=row_rewrite(jm,topology_guarded_argument(sets.In,succ,j,true));
      Theorem js=row_rewrite(logic_weaken(g,jm),topology_guarded_argument(sets.In,logic_eq_symmetry(choice),j,true));
      Theorem earlier=logic_and_left(logic_and_right(more));
      Theorem absent=row_apply(fol_all_eliminate(logic_weaken(g,earlier),j),js);
      Theorem jb,unused;topology_finite_index_bounds(r.n,j,logic_weaken(g,r.natural),logic_weaken(g,jm),&jb,&unused);
      absent=row_rewrite(absent,fol_predicate_congruence(row_scan_event_value(&r,j,jb),unary(boolean.Not,context.Bvar0)));
      Theorem next=topology_equal_chain(topology_walk_next_as_successor(j,pn),succ);
      Theorem side=topology_guarded_argument(require_grid_row_side(topology_state),next,r.row,true);
      Theorem omits=topology_guarded_argument(omit,side,r.w,true);
      Theorem at=fol_predicate_congruence(omits,unary(boolean.Not,context.Bvar0));
      Theorem hit=row_rewrite(logic_weaken(g,r.terminal),logic_eq_symmetry(logic_weaken(g,at)));
      Theorem present=bool_implications_conjoin(logic_weaken(g,jm),hit);
      present=fol_align_conclusion_bounded(present,topology_application(get_thm(absent)->y,boolean.Not).x,NULL);
      branches[last]=logic_contradiction(present,absent,statement.y);
    }else if(!last){
      value=row_scan_value(&r,stop,logic_weaken(g,bound),choice,true);
      Theorem equal=topology_equal_chain(logic_eq_symmetry(logic_weaken(g,initial)),topology_equal_chain(logic_weaken(g,same),value));
      branches[last]=logic_or_intro(fol_align_conclusion(equal,target.x),target.y,false);
    }else{
      Theorem event=row_rewrite(choice,row_scan_event_value(&r,stop,logic_weaken(g,bound))),index=logic_and_left(event),sideOccupied=logic_and_right(event);
      value=row_scan_value(&r,stop,logic_weaken(g,bound),row_scan_different(stop,r.n,index),false);
      Theorem equal=topology_equal_chain(logic_eq_symmetry(logic_weaken(g,initial)),topology_equal_chain(logic_weaken(g,same),value));
      Symbol sideAt=row_scan_side(&r,unary(require_natural_successor(topology_state),stop)),atCell=row_scan_cell(&r,stop),first=row_scan_component(&r,boolean.False);
      Theorem cellShape=topology_opened(require_grid_row_cell(topology_state),r.row,stop);
      atCell=get_thm(cellShape)->f;
      Theorem cellValid=fol_rewrite(row_scan_valid(&r,stop,index),proof_congruence(require_grid_cell(topology_state),cellShape,proof_refl(r.grid)));
      Theorem member=logic_and_right(topology_implication("grid-cell-vertical-side-labels",atCell,r.data,cellValid));
      RowShapes shapes;row_shapes(&shapes);
      member=fol_align_conclusion(member,set_in(row_scan_component(&r,stop),term(require_grid_edge_components(topology_state),sideAt,r.data)));
      row_shapes_end(&shapes);
      member=row_rewrite(member,topology_guarded_argument(sets.In,logic_eq_symmetry(equal),term(require_grid_edge_components(topology_state),sideAt,r.data),false));
      Theorem simple=logic_and_left(fol_rewrite(logic_weaken(g,r.polygon),topology_opened(polygon,r.w,r.grid)));
      Theorem vw=logic_and_left(fol_rewrite(simple,topology_opened(require_vertex_simple_walk(topology_state),r.w,r.w))),natural=logic_and_left(fol_rewrite(vw,topology_walk_structure(r.w)));
      Theorem hit=topology_implication("polygon-occupied-label",term(boolean.Pair,r.w,sideAt),term(boolean.Pair,r.grid,first),bool_implications_conjoin(natural,bool_implications_conjoin(sideOccupied,member)));
      branches[last]=occupied?fol_align_conclusion(hit,statement.y):logic_or_intro(fol_align_conclusion(hit,target.y),target.x,true);
    }
  }
  Theorem result=logic_or_cases(cases,branches[0],branches[1]);
  (void)apply;proof_profile_leave();fol_fold_end(&graphFold);for(int j=10;j>=0;--j)fol_fold_end(folds+j);
  stop_end(&stopScopes);row_end(&scopes);return result;
}
static Theorem grid_row_boundary_or_exterior(void){return grid_row_route(false);}
static Theorem grid_row_boundary_label(void){return grid_row_route(true);}
typedef struct {
  Symbol guard,outer,w,grid,inner,trace,outside,inside,openOuter,p,exterior;
  Theorem frame,polygon,enclosed,nested,point,exteriorIncluded;
} FramedRoute;
static Symbol framed_label_formula(FramedRoute *r,Symbol value) {
  Symbol edge=require_polygon_edge(topology_state),label=require_grid_edge_components(topology_state),data=term(boolean.Pair,r->grid,r->outside),domain=unary(require_successor(topology_state),topology_walk_count(r->w));
  Symbol hit=quant_exists_and(set_in(context.Bvar0,ctx_lift(domain)),set_in(ctx_lift(value),term(label,term(edge,ctx_lift(r->w),context.Bvar0),ctx_lift(data))));
  return hit;
}
static Symbol framed_route_formula(FramedRoute *r,Symbol value) {
  return term(boolean.Or,eq_value(value,r->exterior),framed_label_formula(r,value));
}
/* A point on the right outer frame cannot be in its open rectangle; nested
 * enclosure places it in the SAME supplied exterior component. */
static Theorem framed_side_point(FramedRoute *r,Symbol height,Symbol guard,bool upper) {
  Symbol horizontal=unary(boolean.P0,r->outer),right=unary(upper?boolean.P1:boolean.P0,horizontal),pair=require_complex_pair(topology_state),p=term(pair,right,height);
  Symbol member=set_in(p,r->openOuter),h=term(boolean.And,guard,member);
  Theorem coordinates=logic_from_truth(h,topology_truth("rectangle-coordinates",term(boolean.Pair,right,height),r->outer));
  Theorem bounds=row_rewrite(logic_and_right(logic_assume(h)),coordinates);
  Theorem axis=logic_and_left(bounds);
  Theorem strict=upper?logic_and_right(axis):logic_and_left(axis);
  Theorem impossible=logic_contradiction(topology_exact_under(h,proof_refl(right)),topology_strict_unequal(right,right,strict),boolean.False);
  Theorem absentOuter=topology_negate_after_contradiction(impossible);
  Symbol k=term(boolean.And,guard,set_in(p,r->inside));
  Theorem inOuter=topology_subset_member(p,r->inside,r->openOuter,logic_weaken(k,r->nested),logic_and_right(logic_assume(k)));
  Theorem absentInner=topology_negate_after_contradiction(logic_contradiction(inOuter,logic_weaken(k,absentOuter),boolean.False));
  Theorem typed=logic_from_truth(guard,complex_truth(topology_state,"cpx-pair-valid",right,height));
  typed=fol_rewrite_reverse(typed,complex_equation(topology_state,"cpx-set-membership",p,p));
  Theorem outside=fol_rewrite_reverse(bool_implications_conjoin(typed,absentInner),topology_complement_member(p,r->inside));
  Symbol region=term(require_rectangle_exterior(topology_state),unary(boolean.P0,r->inner),unary(boolean.P1,r->inner));
  outside=fol_rewrite_reverse(outside,proof_congruence(sets.In,proof_refl(p),topology_opened(require_rectangle_exterior(topology_state),unary(boolean.P0,r->inner),unary(boolean.P1,r->inner))));
  return topology_subset_member(p,region,r->exterior,logic_weaken(guard,r->exteriorIncluded),outside);
}
/* Work with a single catalogue cell. In the non-exterior case its own
 * representative lies in the inner enclosure, hence in the open outer frame. */
static Theorem framed_cell_route(FramedRoute *r,Symbol c,Theorem catalog) {
  Symbol g=get_thm(catalog)->x,cell=require_grid_cell(topology_state),point=require_grid_cell_point(topology_state),component=require_path_component(topology_state),zc=unary(point,c),kc=term(component,zc,r->outside),route=framed_route_formula(r,kc);
  Symbol equal=eq_value(kc,r->exterior),conditions[]={equal,unary(boolean.Not,equal)};
  Theorem alternatives=logic_from_truth(g,boolean_tautology(term(boolean.Or,conditions[0],conditions[1]),1,&equal)),branches[2];
  ThmBody target=topology_application(route,boolean.Or);Symbol h=term(boolean.And,g,conditions[1]);
  branches[0]=logic_or_intro(logic_and_right(logic_assume(term(boolean.And,g,conditions[0]))),target.y,false);
  Theorem valid=topology_implication("grid-cells-valid",r->grid,c,logic_weaken(h,catalog));
  Theorem interior=topology_implication("grid-cell-point-member",c,r->grid,valid);
  Symbol cellOpen=term(require_open_rectangle(topology_state),unary(boolean.P0,c),unary(boolean.P1,c));
  Theorem parts=row_rewrite(interior,logic_from_truth(h,topology_truth("open-rectangle-membership",c,zc)));
  Theorem cellInside=topology_implication("grid-cell-polygon-complement",term(boolean.Pair,c,r->w),r->grid,bool_implications_conjoin(valid,logic_weaken(h,r->polygon)));
  Theorem inComplement=topology_subset_member(zc,cellOpen,r->outside,cellInside,interior);
  Theorem self=topology_implication("path-component-self",zc,r->outside,bool_implications_conjoin(logic_and_left(parts),inComplement));
  Theorem different=fol_rewrite(logic_and_right(logic_assume(h)),proof_diagonal_congruence(boolean.Not,eq_symmetric_values(kc,r->exterior)));
  Theorem enclosed=topology_implication("rectangle-other-components-inside",r->inner,term(boolean.Pair,r->trace,term(boolean.Pair,r->p,zc)),bool_implications_conjoin(logic_weaken(h,r->exteriorIncluded),different));
  Theorem inInner=topology_subset_member(zc,kc,r->inside,enclosed,self),inOuter=topology_subset_member(zc,r->inside,r->openOuter,logic_weaken(h,r->nested),inInner);
  Theorem outerCoords=row_rewrite(inOuter,logic_from_truth(h,topology_truth("open-rectangle-membership",r->outer,zc)));
  Symbol horizontal=unary(boolean.P0,c),span=unary(boolean.P1,c),a=unary(boolean.P0,horizontal),b=unary(boolean.P1,horizontal),right=unary(boolean.P1,unary(boolean.P0,r->outer)),x=unary(require_complex_real_part(topology_state),zc),H=unary(boolean.P0,r->grid);
  Theorem lower=logic_and_left(logic_and_left(logic_and_right(parts))),upper=logic_and_right(logic_and_left(logic_and_right(outerCoords)));
  Theorem before=topology_strict_weak(a,x,right,lower,topology_strict_to_weak(x,right,upper));
  Theorem axes=fol_rewrite(valid,topology_opened(cell,c,r->grid)),adjacent=logic_and_left(axes),vertical=logic_and_right(axes);
  NextCoordinateView interval=topology_next_coordinate_view(horizontal,H,adjacent);
  Theorem aMember=topology_next_member(&interval,COORDINATE_LOWER);
  Theorem frameH=logic_and_left(logic_weaken(h,r->frame)),frameRest=logic_and_right(frameH),finite=logic_and_left(frameH),realSet=logic_and_left(frameRest),rightMember=logic_and_right(logic_and_right(frameRest));
  Theorem walkExists=topology_implication("finite-coordinate-walk",term(boolean.Pair,a,right),H,
    bool_implications_conjoin(finite,bool_implications_conjoin(realSet,bool_implications_conjoin(bool_implications_conjoin(aMember,rightMember),topology_strict_to_weak(a,right,before)))));
  Symbol q=fol_witness(get_thm(walkExists)->y,true),n=topology_walk_count(q),graph=q,apply=require_graph_apply(topology_state);
  Theorem walkParts=fol_exists_eliminate(walkExists),cw=logic_and_left(walkParts),ends=logic_and_right(walkParts);
  CoordinateWalkView coordinateView=topology_coordinate_walk_view(q,H,cw);
  Theorem natural=topology_coordinate_walk_natural(&coordinateView);
  Theorem first=topology_equal_chain(topology_coordinate_walk_start_value(&coordinateView),logic_and_left(ends));
  Theorem last=topology_equal_chain(topology_coordinate_walk_end_value(&coordinateView),logic_and_right(ends));
  Symbol z=term(boolean.And,h,eq_value(n,boolean.False));
  Theorem collapse=topology_guarded_argument(apply,logic_and_right(logic_assume(z)),graph,true);
  Theorem same=topology_equal_chain(logic_eq_symmetry(logic_weaken(z,last)),topology_equal_chain(collapse,logic_weaken(z,first)));
  Theorem distinct=topology_strict_unequal(a,right,logic_weaken(z,before));
  Theorem nonzero=topology_negate_after_contradiction(logic_contradiction(logic_eq_symmetry(same),distinct,boolean.False));
  Theorem zeroOrder=topology_walk_set_apply("ordinal-zero-order",n,n,stop_ordinal(n,natural)),zero=row_rewrite(nonzero,logic_eq_symmetry(zeroOrder));
  Theorem nextAtZero=topology_coordinate_walk_adjacent(&coordinateView,boolean.False,zero);
  Symbol following=term(apply,graph,unary(require_natural_successor(topology_state),boolean.False));
  Theorem firstSpan=topology_guarded_argument(boolean.Pair,first,following,false);
  nextAtZero=row_rewrite(nextAtZero,topology_guarded_argument(require_next_coordinate(topology_state),firstSpan,H,false));
  Theorem canonicalNext=fol_rewrite_reverse(fol_rewrite(adjacent,topology_opened(require_next_coordinate(topology_state),horizontal,H)),topology_opened(require_next_coordinate(topology_state),term(boolean.Pair,a,b),H));
  Theorem second=topology_implication("next-coordinate-unique",term(boolean.Pair,a,term(boolean.Pair,following,b)),H,bool_implications_conjoin(nextAtZero,canonicalNext));
  Symbol row=term(boolean.Pair,graph,span),candidate=term(boolean.Pair,term(boolean.Pair,a,b),span),record=require_grid_cell_record(topology_state);
  Theorem cellEquality=logic_eq_congruence(boolean.Pair,logic_eq_congruence(boolean.Pair,first,second),topology_exact_under(h,proof_refl(span)));
  cellEquality=topology_equal_chain(topology_exact_under(h,topology_opened(require_grid_row_cell(topology_state),row,boolean.False)),cellEquality);
  Theorem pointEq=fol_object_congruence(cellEquality,unary(point,context.Bvar0));
  Theorem candidateGeometry=logic_and_right(logic_from_truth(h,topology_truth("grid-cell-record-geometry",candidate,candidate))),originalGeometry=logic_and_right(logic_from_truth(h,topology_truth("grid-cell-record-geometry",c,c)));
  Theorem records=topology_chain(topology_opened(record,candidate,candidate),proof_symm(topology_opened(record,c,c)));
  Theorem points=topology_exact_under(h,proof_diagonal_congruence(point,records));
  pointEq=topology_equal_chain(pointEq,topology_equal_chain(logic_eq_symmetry(candidateGeometry),topology_equal_chain(points,originalGeometry)));
  Theorem components=topology_guarded_argument(component,pointEq,r->outside,false);
  Symbol d=unary(boolean.P0,span),e=unary(boolean.P1,span),add=require_real_add(topology_state),mean=term(require_real_mul(topology_state),term(add,d,e),unary(require_real_inv(topology_state),term(add,boolean.True,boolean.True)));
  Theorem framePoint=framed_side_point(r,mean,h,true);
  Symbol rowSide=term(require_grid_row_side(topology_state),row,n),coordinate=term(apply,graph,n),midpoint=require_edge_midpoint(topology_state);
  Theorem mid=logic_and_left(logic_from_truth(h,topology_truth("axis-edge-midpoint",term(boolean.Pair,coordinate,span),Y)));
  RowShapes shapes;row_shapes(&shapes);
  mid=fol_align_conclusion(mid,eq_value(unary(midpoint,rowSide),term(require_complex_pair(topology_state),coordinate,mean)));
  row_shapes_end(&shapes);
  mid=topology_equal_chain(mid,topology_guarded_argument(require_complex_pair(topology_state),last,mean,false));
  Theorem terminal=row_rewrite(framePoint,topology_guarded_argument(sets.In,logic_eq_symmetry(mid),r->exterior,false));
  Theorem routeProof=topology_implication("grid-row-boundary-or-exterior",term(boolean.Pair,r->w,term(boolean.Pair,r->grid,span)),term(boolean.Pair,q,r->p),
    bool_implications_conjoin(logic_weaken(h,r->polygon),bool_implications_conjoin(bool_implications_conjoin(cw,vertical),bool_implications_conjoin(nonzero,terminal))));
  /* Transport the whole rounded result once, including its existential arm. */
  FramedRoute lifted=*r;lifted.w=ctx_lift(r->w);lifted.grid=ctx_lift(r->grid);lifted.outside=ctx_lift(r->outside);lifted.exterior=ctx_lift(r->exterior);
  Theorem change=fol_predicate_congruence(components,framed_route_formula(&lifted,context.Bvar0));
  branches[1]=row_rewrite(routeProof,change);
  branches[1]=fol_align_conclusion(branches[1],route);
  return logic_or_cases(alternatives,branches[0],branches[1]);
}
static Theorem framed_grid_boundary_or_exterior(void) {
  const char *deps[]={"framed-grid-exterior-component-cover","grid-row-boundary-or-exterior","grid-cells-valid","grid-cell-point-member","grid-cell-polygon-complement","path-component-self","rectangle-other-components-inside","finite-coordinate-walk","next-coordinate-unique","open-rectangle-membership","rectangle-coordinates","grid-cell-record-geometry","axis-edge-midpoint"};
  for(unsigned j=0;j<sizeof(deps)/sizeof(*deps);++j)require_topology_theorem(topology_state,jordan_challenge(deps[j]));
  require_complex_theorem(topology_state,complex_challenge("cpx-pair-valid"));require_complex_theorem(topology_state,complex_challenge("cpx-set-membership"));
  RowScopes scopes;row_scopes(&scopes);StopScopes stopped;stop_scopes(&stopped);FolFold folds[15];
  Symbol ops[]={require_grid_polygon(topology_state),require_polygon_trace(topology_state),require_plane_complement(topology_state),require_rectangle_exterior(topology_state),require_open_rectangle(topology_state),require_path_joined(topology_state),require_coordinate_walk(topology_state),require_rectilinear_walk(topology_state),require_walk_start(topology_state),require_walk_end(topology_state),require_polygon_edge(topology_state),require_grid_row_cell(topology_state),require_grid_row_side(topology_state),require_finite(topology_state),require_vertex_simple_walk(topology_state)};
  for(unsigned j=0;j<15;++j){proof_recipes_add_constructor(ops[j]);fol_fold_begin(folds+j,ops[j]);}
  ThmBody statement=row_statement("framed-grid-boundary-or-exterior");FramedRoute r={0};r.guard=statement.x;r.outer=boolean.P0;r.w=boolean.P1;r.grid=unary(boolean.P0,Y);r.inner=unary(boolean.P1,Y);r.trace=unary(require_polygon_trace(topology_state),r.w);r.outside=unary(require_plane_complement(topology_state),r.trace);r.inside=term(require_closed_rectangle(topology_state),unary(boolean.P0,r.inner),unary(boolean.P1,r.inner));r.openOuter=term(require_open_rectangle(topology_state),unary(boolean.P0,r.outer),unary(boolean.P1,r.outer));
  Theorem given=logic_assume(r.guard),left=logic_and_left(given),right=logic_and_right(given);r.frame=logic_and_left(left);r.polygon=logic_and_right(left);r.enclosed=logic_and_left(right);r.nested=fol_align_conclusion(logic_and_right(right),term(sets.Subset,r.inside,r.openOuter));
  Theorem cover=topology_implication("framed-grid-exterior-component-cover",X,Y,given);r.p=fol_witness(get_thm(cover)->y,true);r.exterior=term(require_path_component(topology_state),r.p,r.outside);
  Theorem chosen=fol_exists_eliminate(cover),head=logic_and_left(chosen),oldEvery=logic_and_right(chosen);r.point=logic_and_left(head);r.exteriorIncluded=fol_align_conclusion(logic_and_right(head),set_subset(term(require_rectangle_exterior(topology_state),unary(boolean.P0,r.inner),unary(boolean.P1,r.inner)),r.exterior));
  Symbol evaluated=get_thm(fol_evaluate(r.p,fol_body(statement.y,true)))->f;ThmBody resultBody=topology_application(evaluated,boolean.And),both=topology_application(resultBody.y,boolean.And);Symbol all=both.y,z=fol_witness(all,false);
  ThmBody at=topology_application(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);Symbol h=term(boolean.And,r.guard,at.x);Theorem member=logic_and_right(logic_assume(h));
  Theorem cases=row_apply(fol_all_eliminate(logic_weaken(h,oldEvery),z),member);ThmBody options=topology_application(get_thm(cases)->y,boolean.Or),goal=topology_application(at.y,boolean.Or);Theorem branches[2];
  Symbol first=term(boolean.And,h,options.x),second=term(boolean.And,h,options.y);
  branches[0]=logic_or_intro(fol_align_conclusion(logic_and_right(logic_assume(first)),goal.x),goal.y,false);
  Theorem cell=fol_exists_eliminate(logic_and_right(logic_assume(second)));Symbol c=fol_witness(options.y,true);
  proof_profile_enter("framed reachability: route a cell");
  Theorem route=framed_cell_route(&r,c,logic_and_left(cell));
  proof_profile_leave();proof_profile_enter("framed reachability: preserve cover witness");
  FramedRoute lifted=r;lifted.w=ctx_lift(r.w);lifted.grid=ctx_lift(r.grid);lifted.outside=ctx_lift(r.outside);lifted.exterior=ctx_lift(r.exterior);
  Theorem change=fol_predicate_congruence(logic_eq_symmetry(logic_and_right(cell)),framed_route_formula(&lifted,context.Bvar0));
  branches[1]=fol_align_conclusion(row_rewrite(route,change),at.y);
  Theorem every=fol_all_intro(all,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  Theorem result=fol_exists_intro(statement.y,r.p,bool_implications_conjoin(head,bool_implications_conjoin(oldEvery,every)));
  proof_profile_leave();for(int j=14;j>=0;--j)fol_fold_end(folds+j);stop_end(&stopped);row_end(&scopes);return result;
}

static Theorem polygon_indexed_edge_occupied(void) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-edge-step"));
  require_topology_theorem(topology_state,jordan_challenge("polygon-edge-close"));
  StopScopes scopes;stop_scopes(&scopes);FolFold folds[3],binder;
  Symbol same=require_same_grid_edge(topology_state),omit=require_polygon_omits_edge(topology_state),edge=require_polygon_edge(topology_state),edges=require_walk_edges(topology_state),ops[]={same,omit,edge};
  for(unsigned j=0;j<3;++j)fol_fold_begin(folds+j,ops[j]);
  fol_fold_binder_begin(&binder,edges,2);
  ThmBody statement=row_statement("polygon-indexed-edge-occupied");Symbol e=term(edge,X,Y),g=statement.x,h=term(boolean.And,g,term(omit,X,e)),n=topology_walk_count(X);
  Theorem given=logic_and_left(logic_assume(h));
  Theorem natural=fol_align_conclusion_bounded(logic_and_left(given),unary(require_natural(topology_state),n),NULL),member=fol_align_conclusion_bounded(logic_and_right(given),set_in(Y,unary(require_successor(topology_state),n)),NULL);
  Theorem excluded=fol_rewrite(logic_and_right(logic_assume(h)),topology_opened(omit,X,e));
  Theorem cases=fol_rewrite(member,topology_exact_truth(topology_walk_set_truth("successor-membership",n,Y)));
  ThmBody choices=topology_application(get_thm(cases)->y,boolean.Or);Symbol cs[]={choices.x,choices.y};Theorem branches[2];
  for(unsigned last=0;last<2;++last){
    Symbol k=term(boolean.And,h,cs[last]);Theorem selected=logic_and_right(logic_assume(k)),relation,absent;
    if(!last){
      Theorem raw=row_rewrite(selected,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_fixed_natural(n,logic_weaken(k,natural))),Y,true));
      relation=topology_implication("polygon-edge-step",X,Y,raw);
      Symbol predicate=unary(boolean.Not,term(same,context.Bvar0,ctx_lift(e)));
      Theorem all=fol_rewrite(logic_and_left(logic_weaken(k,excluded)),topology_opened(edges,X,predicate));
      absent=row_apply(fol_all_eliminate(all,Y),selected);
    }else{
      Theorem index=topology_equal_chain(selected,logic_eq_symmetry(topology_walk_fixed_natural(n,logic_weaken(k,natural))));
      relation=topology_equal_chain(topology_guarded_argument(edge,index,X,true),logic_from_truth(k,topology_truth("polygon-edge-close",X,Y)));
      absent=logic_and_right(logic_weaken(k,excluded));
    }
    Theorem change=fol_predicate_congruence(topology_guarded_argument(same,relation,e,false),unary(boolean.Not,context.Bvar0));
    absent=row_rewrite(absent,logic_eq_symmetry(change));
    Theorem reflexive=bool_implications_conjoin(topology_exact_under(k,proof_refl(unary(boolean.P0,e))),topology_exact_under(k,proof_refl(unary(boolean.P1,e))));
    Theorem expansion=topology_opened(same,e,e);ThmBody disj=topology_application(get_thm(expansion)->f,boolean.Or);
    reflexive=fol_rewrite_reverse(logic_or_intro(fol_align_conclusion(reflexive,disj.x),disj.y,false),expansion);
    branches[last]=logic_contradiction(reflexive,fol_align_conclusion(absent,unary(boolean.Not,get_thm(reflexive)->y)),boolean.False);
  }
  Theorem result=topology_negate_after_contradiction(logic_or_cases(cases,branches[0],branches[1]));
  fol_fold_end(&binder);for(int j=2;j>=0;--j)fol_fold_end(folds+j);stop_end(&scopes);return result;
}

/* Reconstruct a known complex point from its real projections. */
static Theorem exterior_rebuild(Symbol p,Theorem member) {
  Symbol g=get_thm(member)->x;
  Theorem valid=fol_rewrite(member,complex_equation(topology_state,"cpx-set-membership",p,p));
  Theorem fixed=row_apply(logic_from_truth(g,complex_truth(topology_state,"cpx-normalize",p,p)),valid);
  return topology_equal_chain(topology_exact_under(g,complex_equation(topology_state,"cpx-pair-roundtrip",p,p)),fixed);
}
static Theorem framed_grid_exterior_boundary_label(void) {
  const char *deps[]={"grid-row-boundary-label","polygon-indexed-edge-occupied","grid-polygon-upward-edge","grid-polygon-indexed-edges","grid-edge-aligned","axis-trace-endpoints","polygon-edge-trace-contained","grid-neighbor-le-next","finite-coordinate-walk","open-rectangle-membership","rectangle-coordinates","grid-cell-vertical-side-midpoints","grid-cell-boundary-joined","path-component-equal","axis-edge-midpoint"};
  for(unsigned j=0;j<sizeof(deps)/sizeof(*deps);++j)require_topology_theorem(topology_state,jordan_challenge(deps[j]));
  const char *cp[]={"cpx-pair-roundtrip","cpx-normalize","cpx-set-membership","cpx-pair-valid"};
  for(unsigned j=0;j<4;++j)require_complex_theorem(topology_state,complex_challenge(cp[j]));
  RowScopes scopes;row_scopes(&scopes);StopScopes stopped;stop_scopes(&stopped);FolFold folds[19];
  Symbol polygon=require_grid_polygon(topology_state),edge=require_polygon_edge(topology_state),edgeValid=require_grid_edge(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),pair=require_complex_pair(topology_state),component=require_path_component(topology_state),omit=require_polygon_omits_edge(topology_state);
  Symbol ops[]={polygon,edge,edgeValid,re,im,omit,require_grid_neighbor(topology_state),require_polygon_trace(topology_state),require_plane_complement(topology_state),require_rectangle_exterior(topology_state),require_open_rectangle(topology_state),require_path_joined(topology_state),require_coordinate_walk(topology_state),require_rectilinear_walk(topology_state),require_grid_row_cell(topology_state),require_grid_row_side(topology_state),require_vertex_simple_walk(topology_state),require_walk_start(topology_state),require_walk_end(topology_state)};
  for(unsigned j=0;j<19;++j){proof_recipes_add_constructor(ops[j]);fol_fold_begin(folds+j,ops[j]);}
  ThmBody statement=row_statement("framed-grid-exterior-boundary-label");FramedRoute r={0};r.guard=statement.x;r.outer=boolean.P0;r.w=boolean.P1;r.grid=unary(boolean.P0,Y);r.inner=unary(boolean.P0,unary(boolean.P1,Y));r.p=unary(boolean.P1,unary(boolean.P1,Y));
  r.trace=unary(require_polygon_trace(topology_state),r.w);r.outside=unary(require_plane_complement(topology_state),r.trace);r.exterior=term(component,r.p,r.outside);
  r.inside=term(require_closed_rectangle(topology_state),unary(boolean.P0,r.inner),unary(boolean.P1,r.inner));r.openOuter=term(require_open_rectangle(topology_state),unary(boolean.P0,r.outer),unary(boolean.P1,r.outer));
  Theorem given=logic_assume(r.guard),frameGiven=logic_and_left(given),left=logic_and_left(frameGiven),right=logic_and_right(frameGiven);
  r.frame=logic_and_left(left);r.polygon=logic_and_right(left);r.enclosed=fol_align_conclusion(logic_and_left(right),set_subset(r.trace,r.inside));r.nested=fol_align_conclusion(logic_and_right(right),set_subset(r.inside,r.openOuter));
  r.exteriorIncluded=fol_align_conclusion(logic_and_right(given),set_subset(term(require_rectangle_exterior(topology_state),unary(boolean.P0,r.inner),unary(boolean.P1,r.inner)),r.exterior));
  Symbol g=r.guard,n=topology_walk_count(r.w),H=unary(boolean.P0,r.grid),V=unary(boolean.P1,r.grid);
  proof_profile_enter("exterior label: select vertical edge");
  Theorem poly=fol_rewrite(r.polygon,topology_opened(polygon,r.w,r.grid));
  Theorem simple=logic_and_left(poly),walk=logic_and_left(fol_rewrite(simple,topology_opened(require_vertex_simple_walk(topology_state),r.w,r.w)));
  Theorem natural=logic_and_left(fol_rewrite(walk,topology_walk_structure(r.w)));
  Theorem upward=topology_implication("grid-polygon-upward-edge",r.w,r.grid,r.polygon);Symbol k=fol_witness(get_thm(upward)->y,true);Theorem selected=fol_exists_eliminate(upward),km=logic_and_left(selected),strict=logic_and_right(selected);
  Symbol e=term(edge,r.w,k),a=unary(boolean.P0,e),b=unary(boolean.P1,e),c=unary(re,a),l=unary(im,a),u=unary(im,b),span=term(boolean.Pair,l,u);
  strict=fol_align_conclusion(strict,term(require_real_less(topology_state),l,u));
  Theorem rawBound=row_rewrite(km,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(n,natural)),k,true));
  Theorem edgeFact=row_apply(fol_all_eliminate(topology_implication("grid-polygon-indexed-edges",r.w,r.grid,r.polygon),k),rawBound);
  Theorem edgeParts=fol_rewrite(edgeFact,topology_opened(edgeValid,e,r.grid)),types=logic_and_left(edgeParts),alternatives=logic_and_right(edgeParts);
  ThmBody choices=topology_application(get_thm(alternatives)->y,boolean.Or);Symbol cs[]={choices.x,choices.y};Theorem branches[2];
  branches[0]=logic_and_right(logic_assume(term(boolean.And,g,cs[0])));
  Symbol h=term(boolean.And,g,cs[1]);Theorem impossible=logic_and_left(logic_and_right(logic_assume(h)));
  impossible=fol_align_conclusion(impossible,eq_value(l,u));
  branches[1]=logic_contradiction(impossible,topology_strict_unequal(l,u,logic_weaken(h,strict)),cs[0]);
  Theorem vertical=logic_or_cases(alternatives,branches[0],branches[1]),sameX=logic_and_left(vertical),cMember=logic_and_left(logic_and_right(vertical)),neighbor=logic_and_right(logic_and_right(vertical));
  Theorem spanNext=topology_implication("grid-neighbor-le-next",span,V,bool_implications_conjoin(neighbor,topology_strict_to_weak(l,u,strict)));
  Theorem rebuildA=exterior_rebuild(a,logic_and_left(types)),rebuildB=exterior_rebuild(b,logic_and_right(types));
  rebuildB=topology_equal_chain(topology_guarded_argument(pair,sameX,u,false),rebuildB);
  Theorem definition=topology_opened(edge,r.w,k);ThmBody recordBody=topology_application(get_thm(definition)->f,boolean.Pair);
  Theorem projA=topology_chain(proof_diagonal_congruence(boolean.P0,definition),fol_equal(unary(boolean.P0,recordBody.out),recordBody.x));
  Theorem projB=topology_chain(proof_diagonal_congruence(boolean.P1,definition),fol_equal(unary(boolean.P1,recordBody.out),recordBody.y));
  Theorem record=topology_chain(definition,proof_symm(proof_congruence(boolean.Pair,projA,projB)));
  Theorem canonical=topology_equal_chain(topology_exact_under(g,record),logic_eq_congruence(boolean.Pair,logic_eq_symmetry(rebuildA),logic_eq_symmetry(rebuildB)));
  Theorem aligned=topology_implication("grid-edge-aligned",e,r.grid,edgeFact);
  Theorem endpoints=topology_implication("axis-trace-endpoints",a,b,aligned),inTrace=logic_and_left(endpoints);
  Theorem fixed=row_apply(logic_from_truth(g,complex_truth(topology_state,"cpx-normalize",a,a)),fol_rewrite(logic_and_left(types),complex_equation(topology_state,"cpx-set-membership",a,a)));
  inTrace=row_rewrite(inTrace,topology_guarded_argument(sets.In,fixed,term(require_axis_trace(topology_state),a,b),false));
  Theorem traceIncluded=topology_implication("polygon-edge-trace-contained",r.w,k,rawBound);
  /* A previously loaded containment law may retain the named indexed trace.
   * Open only that interface before consuming it as an endpoint segment. */
  ThmBody traceSubset=topology_application(get_thm(traceIncluded)->y,sets.Subset);
  Symbol namedTrace=term(require_polygon_edge_trace(topology_state),r.w,k);
  if(traceSubset.x==namedTrace)
    traceIncluded=fol_rewrite(traceIncluded,proof_congruence(sets.Subset,topology_opened(require_polygon_edge_trace(topology_state),r.w,k),proof_refl(r.trace)));
  traceIncluded=fol_align_conclusion_bounded(traceIncluded,set_subset(term(require_axis_trace(topology_state),a,b),r.trace),NULL);
  inTrace=topology_subset_member(a,term(require_axis_trace(topology_state),a,b),r.trace,traceIncluded,inTrace);
  Theorem inInner=topology_subset_member(a,r.trace,r.inside,r.enclosed,inTrace),inOuter=topology_subset_member(a,r.inside,r.openOuter,r.nested,inInner);
  Theorem coords=row_rewrite(inOuter,logic_from_truth(g,topology_truth("open-rectangle-membership",r.outer,a)));
  Theorem before=logic_and_left(logic_and_left(logic_and_right(coords)));
  Symbol frameLeft=unary(boolean.P0,unary(boolean.P0,r.outer));before=fol_align_conclusion(before,term(require_real_less(topology_state),frameLeft,c));
  proof_profile_leave();proof_profile_enter("exterior label: frame-to-edge row");
  Theorem frameH=logic_and_left(r.frame),frameRest=logic_and_right(frameH),finite=logic_and_left(frameH),realSet=logic_and_left(frameRest),frameMember=logic_and_left(logic_and_right(frameRest));
  Theorem ex=topology_implication("finite-coordinate-walk",term(boolean.Pair,frameLeft,c),H,bool_implications_conjoin(finite,bool_implications_conjoin(realSet,bool_implications_conjoin(bool_implications_conjoin(frameMember,cMember),topology_strict_to_weak(frameLeft,c,before)))));
  Symbol q=fol_witness(get_thm(ex)->y,true);Theorem walkData=fol_exists_eliminate(ex),cw=logic_and_left(walkData),ends=logic_and_right(walkData);
  CoordinateWalkView view=topology_coordinate_walk_view(q,H,cw);Symbol length=view.length,graph=view.graph,apply=require_graph_apply(topology_state),row=term(boolean.Pair,graph,span);
  Theorem first=topology_equal_chain(topology_coordinate_walk_start_value(&view),logic_and_left(ends)),last=topology_equal_chain(topology_coordinate_walk_end_value(&view),logic_and_right(ends));
  Symbol zeroCase=term(boolean.And,g,eq_value(length,boolean.False));Theorem equalIndex=logic_and_right(logic_assume(zeroCase));
  Theorem collapsed=topology_guarded_argument(apply,equalIndex,graph,true);
  Theorem equalEnds=topology_equal_chain(logic_eq_symmetry(logic_weaken(zeroCase,last)),topology_equal_chain(collapsed,logic_weaken(zeroCase,first)));
  Theorem nonzero=topology_negate_after_contradiction(logic_contradiction(logic_eq_symmetry(equalEnds),topology_strict_unequal(frameLeft,c,logic_weaken(zeroCase,before)),boolean.False));
  Theorem sideEq=topology_exact_under(g,topology_opened(require_grid_row_side(topology_state),row,length));
  Theorem one=topology_guarded_argument(pair,last,l,false),two=topology_guarded_argument(pair,last,u,false);
  sideEq=topology_equal_chain(sideEq,topology_equal_chain(logic_eq_congruence(boolean.Pair,one,two),logic_eq_symmetry(canonical)));
  Theorem occupied=topology_implication("polygon-indexed-edge-occupied",r.w,k,bool_implications_conjoin(natural,km));
  Theorem change=fol_predicate_congruence(sideEq,unary(boolean.Not,term(omit,ctx_lift(r.w),context.Bvar0)));
  occupied=row_rewrite(occupied,logic_eq_symmetry(change));
  Theorem hit=topology_implication("grid-row-boundary-label",term(boolean.Pair,r.w,term(boolean.Pair,r.grid,span)),term(boolean.Pair,q,r.p),bool_implications_conjoin(r.polygon,bool_implications_conjoin(bool_implications_conjoin(cw,spanNext),bool_implications_conjoin(nonzero,occupied))));
  proof_profile_leave();proof_profile_enter("exterior label: identify starting component");
  Theorem rowNat=topology_coordinate_walk_natural(&view),zeroOrder=topology_walk_set_apply("ordinal-zero-order",length,length,stop_ordinal(length,rowNat));
  Theorem zero=row_rewrite(nonzero,logic_eq_symmetry(zeroOrder)),adjacent=topology_coordinate_walk_adjacent(&view,boolean.False,zero);
  Symbol cell0=term(require_grid_row_cell(topology_state),row,boolean.False);Theorem cellShape=topology_opened(require_grid_row_cell(topology_state),row,boolean.False);Symbol cell=get_thm(cellShape)->f;
  Theorem valid=fol_rewrite_reverse(bool_implications_conjoin(adjacent,spanNext),topology_opened(require_grid_cell(topology_state),cell,r.grid));
  Symbol mean=term(require_real_mul(topology_state),term(require_real_add(topology_state),l,u),unary(require_real_inv(topology_state),term(require_real_add(topology_state),boolean.True,boolean.True)));
  Symbol fp=term(pair,frameLeft,mean),midpoint=require_edge_midpoint(topology_state);
  Theorem framePoint=framed_side_point(&r,mean,g,false);
  Theorem mid=logic_and_left(logic_from_truth(g,topology_truth("axis-edge-midpoint",term(boolean.Pair,term(apply,graph,boolean.False),span),Y)));
  Theorem sideShape=topology_opened(require_grid_row_side(topology_state),row,boolean.False);
  Symbol expandedSide=get_thm(sideShape)->f;
  mid=fol_align_conclusion(mid,eq_value(unary(midpoint,expandedSide),term(pair,term(apply,graph,boolean.False),mean)));
  mid=fol_rewrite_reverse(mid,proof_congruence(equality_axioms.Eq,proof_diagonal_congruence(midpoint,sideShape),proof_refl(term(pair,term(apply,graph,boolean.False),mean))));
  mid=topology_equal_chain(mid,topology_guarded_argument(pair,first,mean,false));
  Theorem inside=logic_and_left(topology_implication("grid-cell-vertical-side-midpoints",cell,term(boolean.Pair,r.grid,r.outside),valid));
  Symbol closed=term(require_closed_rectangle(topology_state),unary(boolean.P0,cell),unary(boolean.P1,cell));
  inside=fol_align_conclusion(inside,set_in(unary(midpoint,expandedSide),closed));
  inside=fol_rewrite_reverse(inside,proof_congruence(sets.In,proof_diagonal_congruence(midpoint,sideShape),proof_refl(closed)));
  inside=row_rewrite(inside,topology_guarded_argument(sets.In,mid,closed,false));
  Theorem member=fol_rewrite(framePoint,topology_component_member(fp,r.p,r.outside));
  Theorem joined=topology_implication("grid-cell-boundary-joined",term(boolean.Pair,cell,r.w),term(boolean.Pair,r.grid,fp),bool_implications_conjoin(bool_implications_conjoin(valid,r.polygon),bool_implications_conjoin(inside,logic_and_left(member))));
  Theorem from=topology_implication("path-component-equal",term(boolean.Pair,r.p,fp),r.outside,logic_and_right(member));
  Theorem to=topology_implication("path-component-equal",term(boolean.Pair,fp,unary(require_grid_cell_point(topology_state),cell)),r.outside,joined);
  Theorem equal=topology_equal_chain(from,to);Symbol initial=term(component,unary(require_grid_cell_point(topology_state),cell0),r.outside);
  equal=fol_rewrite_reverse(equal,proof_congruence(equality_axioms.Eq,proof_refl(r.exterior),proof_congruence(component,proof_diagonal_congruence(require_grid_cell_point(topology_state),cellShape),proof_refl(r.outside))));
  equal=fol_align_conclusion(equal,eq_value(r.exterior,initial));
  FramedRoute lifted=r;lifted.w=ctx_lift(r.w);lifted.grid=ctx_lift(r.grid);lifted.outside=ctx_lift(r.outside);
  Theorem transport=fol_predicate_congruence(logic_eq_symmetry(equal),framed_label_formula(&lifted,context.Bvar0));
  Theorem result=fol_align_conclusion(row_rewrite(hit,transport),statement.y);
  proof_profile_leave();for(int j=18;j>=0;--j)fol_fold_end(folds+j);stop_end(&stopped);row_end(&scopes);return result;
}

static Theorem framed_grid_boundary_reachability(void) {
  require_topology_theorem(topology_state,jordan_challenge("framed-grid-boundary-or-exterior"));
  require_topology_theorem(topology_state,jordan_challenge("framed-grid-exterior-boundary-label"));
  RowScopes scopes;row_scopes(&scopes);StopScopes stops;stop_scopes(&stops);FolFold folds[6];
  Symbol ops[]={require_polygon_trace(topology_state),require_plane_complement(topology_state),require_rectangle_exterior(topology_state),require_polygon_edge(topology_state),require_grid_polygon(topology_state),require_open_rectangle(topology_state)};
  for(unsigned j=0;j<6;++j)fol_fold_begin(folds+j,ops[j]);
  ThmBody statement=row_statement("framed-grid-boundary-reachability");Symbol g=statement.x;
  Theorem premise=logic_assume(g),cover=topology_implication("framed-grid-boundary-or-exterior",X,Y,premise);
  Symbol p=fol_witness(get_thm(cover)->y,true);Theorem chosen=fol_exists_eliminate(cover),head=logic_and_left(chosen),both=logic_and_right(chosen),oldCover=logic_and_left(both),route=logic_and_right(both);
  FramedRoute r={0};r.w=boolean.P1;r.grid=unary(boolean.P0,Y);r.outside=unary(require_plane_complement(topology_state),unary(require_polygon_trace(topology_state),r.w));r.exterior=term(require_path_component(topology_state),p,r.outside);
  Theorem exteriorHit=topology_implication("framed-grid-exterior-boundary-label",X,term(boolean.Pair,r.grid,term(boolean.Pair,unary(boolean.P1,Y),p)),bool_implications_conjoin(premise,logic_and_right(head)));
  ThmBody goal=topology_application(get_thm(fol_evaluate(p,fol_body(statement.y,true)))->f,boolean.And),rest=topology_application(goal.y,boolean.And),newFacts=topology_application(rest.y,boolean.And);
  Symbol all=newFacts.y,z=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x);Theorem member=logic_and_right(logic_assume(h));
  Theorem alternatives=row_apply(fol_all_eliminate(logic_weaken(h,route),z),member);ThmBody choices=topology_application(get_thm(alternatives)->y,boolean.Or);Theorem branches[2];
  Symbol equalGuard=term(boolean.And,h,choices.x),hitGuard=term(boolean.And,h,choices.y);
  FramedRoute lifted=r;lifted.w=ctx_lift(r.w);lifted.grid=ctx_lift(r.grid);lifted.outside=ctx_lift(r.outside);
  Theorem change=fol_predicate_congruence(logic_eq_symmetry(logic_and_right(logic_assume(equalGuard))),framed_label_formula(&lifted,context.Bvar0));
  branches[0]=fol_align_conclusion(row_rewrite(logic_weaken(equalGuard,exteriorHit),change),at.y);
  branches[1]=fol_align_conclusion(logic_and_right(logic_assume(hitGuard)),at.y);
  Theorem every=fol_all_intro(all,logic_curry(logic_or_cases(alternatives,branches[0],branches[1])));
  Theorem result=fol_exists_intro(statement.y,p,bool_implications_conjoin(head,bool_implications_conjoin(oldCover,bool_implications_conjoin(exteriorHit,every))));
  for(int j=5;j>=0;--j)fol_fold_end(folds+j);
  stop_end(&stops);row_end(&scopes);return result;
}

TopologyDerivation topology_row_traversal_derivation(const char *name) {
  if(!strcmp(name,"framed-grid-boundary-reachability"))return framed_grid_boundary_reachability;
  if(!strcmp(name,"framed-grid-exterior-boundary-label"))return framed_grid_exterior_boundary_label;
  if(!strcmp(name,"polygon-indexed-edge-occupied"))return polygon_indexed_edge_occupied;
  if(!strcmp(name,"grid-row-boundary-label"))return grid_row_boundary_label;
  if(!strcmp(name,"framed-grid-boundary-or-exterior"))return framed_grid_boundary_or_exterior;
  if(!strcmp(name,"grid-row-boundary-or-exterior"))return grid_row_boundary_or_exterior;
  if(!strcmp(name,"grid-cell-vertical-side-midpoints"))return grid_cell_vertical_side_midpoints;
  if(!strcmp(name,"polygon-occupied-edge-index"))return polygon_occupied_edge_index;
  if(!strcmp(name,"polygon-occupied-label"))return polygon_occupied_label;
  if(!strcmp(name,"grid-cell-edge-label"))return grid_cell_edge_label;
  if(!strcmp(name,"grid-cell-vertical-side-labels"))return grid_cell_vertical_side_labels;
  if(!strcmp(name,"finite-first-event"))return finite_first_event;
  if(!strcmp(name,"finite-stopped-sequence"))return finite_stopped_sequence;
  return NULL;
}
