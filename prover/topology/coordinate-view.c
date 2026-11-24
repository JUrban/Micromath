#include "internal.h"
#include "coordinate-view.h"
#include "prover/logic/proof-view.h"

/* Binary heap indices describe only the private definition layout. Callers use
 * mathematical names and never depend on the conjunction association. */
static Theorem part(Theorem *cache,unsigned index) {
  theory_require(index>0 && index<16,"coordinate view field");
  if(!cache[index]){
    Theorem parent=part(cache,index/2);
    cache[index]=index%2?logic_and_right(parent):logic_and_left(parent);
  }
  return cache[index];
}
static Theorem opened_fact(Theorem fact,Symbol op,Symbol x,Symbol y) {
  ScratchMark mark=theory_scratch_mark();
  FolFold fold;fol_fold_begin(&fold,op);
  Theorem equation=topology_opened(op,x,y);
  Theorem aligned=fol_align_conclusion_bounded(fact,get_thm(equation)->out,NULL);
  Theorem result=logic_rewrite(aligned,equation);
  fol_fold_end(&fold);return theory_scratch_return(mark,result);
}
NextCoordinateView topology_next_coordinate_view(Symbol span,Symbol coordinates,Theorem fact) {
  proof_guarded_view(fact);
  return (NextCoordinateView){.span=span,.coordinates=coordinates,.fact=fact};
}
static Theorem next_part(NextCoordinateView *v,unsigned index) {
  if(!v->parts[1])v->parts[1]=opened_fact(v->fact,require_next_coordinate(topology_state),v->span,v->coordinates);
  return part(v->parts,index);
}
static unsigned endpoint(CoordinateEndpoint e) {
  theory_require(e==COORDINATE_LOWER || e==COORDINATE_UPPER,"coordinate endpoint");
  return e==COORDINATE_UPPER;
}
Theorem topology_next_real(NextCoordinateView *v,CoordinateEndpoint e){return next_part(v,4+endpoint(e));}
Theorem topology_next_member(NextCoordinateView *v,CoordinateEndpoint e){return next_part(v,12+endpoint(e));}
Theorem topology_next_strict(NextCoordinateView *v){return next_part(v,14);}
Theorem topology_next_no_intermediate(NextCoordinateView *v){return next_part(v,15);}

CoordinateWalkView topology_coordinate_walk_view(Symbol walk,Symbol coordinates,Theorem fact) {
  proof_guarded_view(fact);
  return (CoordinateWalkView){.walk=walk,.coordinates=coordinates,
    .length=topology_walk_count(walk),.graph=walk,.fact=fact};
}
static Theorem walk_part(CoordinateWalkView *v,unsigned index) {
  if(!v->parts[1])v->parts[1]=opened_fact(v->fact,require_coordinate_walk(topology_state),v->walk,v->coordinates);
  return part(v->parts,index);
}
Theorem topology_coordinate_walk_natural(CoordinateWalkView *v) {
  if(!v->natural){
    Theorem walk=walk_part(v,2);
    v->natural=logic_and_left(fol_rewrite(walk,topology_walk_structure(v->walk)));
  }
  return v->natural;
}
Theorem topology_coordinate_walk_start_value(CoordinateWalkView *v) {
  if(!v->start){
    Theorem definition=topology_opened(require_walk_start(topology_state),v->walk,v->walk);
    v->start=topology_exact_under(get_thm(v->fact)->x,proof_symm(definition));
  }
  return v->start;
}
Theorem topology_coordinate_walk_end_value(CoordinateWalkView *v) {
  if(!v->end){
    Theorem natural=topology_coordinate_walk_natural(v);
    Symbol g=get_thm(v->fact)->x;
    Theorem definition=topology_exact_under(g,topology_opened(require_walk_end(topology_state),v->walk,v->walk));
    Theorem index=topology_walk_fixed_natural(v->length,natural);
    Theorem value=topology_guarded_argument(require_graph_apply(topology_state),index,v->graph,true);
    v->end=logic_eq_symmetry(topology_equal_chain(definition,value));
  }
  return v->end;
}
Theorem topology_coordinate_walk_adjacencies(CoordinateWalkView *v) {
  if(!v->adjacent){
    Theorem edges=walk_part(v,15);
    Symbol predicate=term(require_next_coordinate(topology_state),context.Bvar0,ctx_lift(v->coordinates));
    v->adjacent=opened_fact(edges,require_walk_edges(topology_state),v->walk,predicate);
  }
  return v->adjacent;
}
Theorem topology_coordinate_walk_adjacent(CoordinateWalkView *v,Symbol i,Theorem member) {
  proof_guarded_view(member);
  /* Specializing a quantified predicate must preserve these named operations,
   * even when the caller has no geometry fold scopes of its own. */
  Symbol ops[]={require_next_coordinate(topology_state),require_graph_apply(topology_state),
    require_natural_successor(topology_state)};
  FolFold folds[3];
  for(unsigned j=0;j<3;++j)fol_fold_begin(folds+j,ops[j]);
  Theorem all=topology_coordinate_walk_adjacencies(v);
  Symbol guard=get_thm(member)->x;
  if(get_thm(all)->x!=guard)all=logic_weaken(guard,all);
  Theorem result=fol_apply_bounded(fol_all_eliminate(all,i),member,NULL);
  for(int j=2;j>=0;--j)fol_fold_end(folds+j);
  return result;
}
