#include "prover/topology/internal.h"
#include <stdlib.h>
#include "definitions/jordan/crosscuts.h"
#include "definitions/jordan/edge-sets.h"
#include "definitions/jordan/edge-parity.h"
#include "definitions/jordan/edge-traversal.h"
#include "definitions/jordan/two-connected.h"

typedef struct {FolFold uniform[12],named[9];} K33Scopes;
static void k33_scopes(K33Scopes *v) {
  topology_uniform_scopes(v->uniform);
  Symbol ops[]={require_grid_polygon(topology_state),require_grid_crosscut(topology_state),require_same_polygon_side(topology_state),require_walk_interior(topology_state),require_polygon_trace(topology_state),require_plane_complement(topology_state),require_path_component(topology_state),require_path_joined(topology_state),require_at_most_two_path_components(topology_state)};
  for(unsigned i=0;i<9;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(v->named+i,ops[i]);}
}
static void k33_end(K33Scopes *v) {
  for(int i=8;i>=0;--i)fol_fold_end(v->named+i);
  topology_uniform_end(v->uniform);
}
static ThmBody k33_statement(const char *name) {
  Symbol c=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
}
/* The representatives are selected once per crosscut. No component or path
 * definition is unfolded inside the three pigeonhole cases. */
PROFILE_STATIC_PROOF(three_crosscuts_share_side,(void),()) {
  const char *deps[]={"grid-crosscut-side","grid-polygon-at-most-two","path-component-equal"};
  for(unsigned j=0;j<3;++j)require_topology_theorem(topology_state,jordan_challenge(deps[j]));
  K33Scopes scopes;k33_scopes(&scopes);ThmBody law=k33_statement("three-crosscuts-share-side");Symbol g=law.x;
  Symbol grid=unary(boolean.P0,Y),paths=unary(boolean.P1,Y),p[]={unary(boolean.P0,paths),unary(boolean.P0,unary(boolean.P1,paths)),unary(boolean.P1,unary(boolean.P1,paths))},outside=unary(require_plane_complement(topology_state),unary(require_polygon_trace(topology_state),X)),component=require_path_component(topology_state),side=require_same_polygon_side(topology_state);
  Theorem given=logic_assume(g),polygon=logic_and_left(given),cuts=logic_and_right(given),cut[]={logic_and_left(cuts),logic_and_left(logic_and_right(cuts)),logic_and_right(logic_and_right(cuts))},member[3],subset[3];Symbol z[3],inside[3],parts[3];
  for(unsigned j=0;j<3;++j){
    Theorem ex=topology_implication("grid-crosscut-side",p[j],term(boolean.Pair,X,grid),bool_implications_conjoin(cut[j],polygon));
    z[j]=fol_witness(get_thm(ex)->y,true);Theorem witness=fol_exists_eliminate(ex);member[j]=logic_and_left(witness);subset[j]=logic_and_right(witness);
    inside[j]=unary(require_walk_interior(topology_state),p[j]);parts[j]=term(component,z[j],outside);
  }
  Theorem bound=topology_implication("grid-polygon-at-most-two",X,grid,polygon);
  Theorem all=fol_rewrite(bound,topology_opened(require_at_most_two_path_components(topology_state),outside,outside));
  Theorem choices=fol_apply_bounded(fol_all_eliminate(all,term(boolean.Pair,term(boolean.Pair,z[0],z[1]),z[2])),bool_implications_conjoin(bool_implications_conjoin(member[0],member[1]),member[2]),NULL);
  ThmBody alternatives=topology_application(get_thm(choices)->y,boolean.Or),tail=topology_application(alternatives.y,boolean.Or);
  Symbol conditions[]={alternatives.x,tail.x,tail.y};unsigned from[]={0,0,1},to[]={1,2,2};Theorem answers[3];
  Symbol finalTail=topology_application(law.y,boolean.Or).y;
  for(unsigned j=0;j<3;++j){
    unsigned a=from[j],b=to[j];Symbol parent=j?term(boolean.And,g,alternatives.y):g,h=term(boolean.And,parent,conditions[j]);
    Theorem same=topology_implication("path-component-equal",term(boolean.Pair,z[a],z[b]),outside,logic_and_right(logic_assume(h)));
    Theorem other=fol_eq_rewrite_bounded(logic_weaken(h,subset[b]),topology_guarded_argument(sets.Subset,logic_eq_symmetry(same),inside[b],true),NULL);
    Theorem unionSubset=bool_implication_transitive(bool_implications_conjoin(topology_matched(logic_weaken(h,subset[a]),set_subset(inside[a],parts[a])),topology_matched(other,set_subset(inside[b],parts[a]))),set_union_subset(inside[a],inside[b],parts[a]));
    Theorem def=topology_opened(side,X,term(boolean.Pair,p[a],p[b]));
    Theorem common=fol_rewrite_reverse(fol_exists_intro(get_thm(def)->f,z[a],bool_implications_conjoin(logic_weaken(h,member[a]),unionSubset)),def);
    if(!j)answers[j]=logic_or_intro(common,finalTail,false);
    else {
      ThmBody ft=topology_application(finalTail,boolean.Or);
      common=logic_or_intro(common,j==1?ft.y:ft.x,j==2);
      answers[j]=logic_or_intro(common,topology_application(law.y,boolean.Or).x,true);
    }
  }
  Theorem result=logic_or_cases(choices,answers[0],logic_or_cases(logic_and_right(logic_assume(term(boolean.And,g,alternatives.y))),answers[1],answers[2]));
  k33_end(&scopes);return result;
}

typedef struct {Symbol grid,path[3],index[6],crossing[3];} K33Input;
static K33Input k33_input(void) {
  K33Input v={0};v.grid=unary(boolean.P0,Y);Symbol data=unary(boolean.P1,Y),ids=unary(boolean.P0,data),paths=unary(boolean.P1,data),ab=unary(boolean.P0,ids),cd=unary(boolean.P0,unary(boolean.P1,ids)),ef=unary(boolean.P1,unary(boolean.P1,ids));
  v.path[0]=unary(boolean.P0,paths);v.path[1]=unary(boolean.P0,unary(boolean.P1,paths));v.path[2]=unary(boolean.P1,unary(boolean.P1,paths));
  Symbol pairs[]={ab,cd,ef};for(unsigned j=0;j<3;++j){v.index[2*j]=unary(boolean.P0,pairs[j]);v.index[2*j+1]=unary(boolean.P1,pairs[j]);}
  const unsigned from[]={0,0,1},to[]={1,2,2};
  for(unsigned j=0;j<3;++j){unsigned a=from[j],b=to[j];Symbol indices=term(boolean.Pair,term(boolean.Pair,v.index[a],v.index[b]),term(boolean.Pair,v.index[a+3],v.index[b+3]));v.crossing[j]=term(boolean.Pair,v.grid,term(boolean.Pair,indices,term(boolean.Pair,v.path[a],v.path[b])));}
  return v;
}
static Theorem k33_natural_transitive(Symbol n,Theorem natural) {
  Theorem ordinal=logic_and_left(fol_rewrite(natural,topology_opened(require_natural(topology_state),n,n)));
  Theorem transitive=logic_and_left(fol_rewrite(ordinal,topology_opened(require_ordinal(topology_state),n,n)));
  return topology_matched(transitive,set_subset(set_bigunion(n),n));
}
PROFILE_STATIC_PROOF(grid_k33_crossing_reduction,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("three-crosscuts-share-side"));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-successor"));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-member"));
  K33Scopes scopes;k33_scopes(&scopes);FolFold extra[5];
  Symbol ops[]={require_natural(topology_state),require_ordinal(topology_state),require_successor(topology_state),require_walk_trace(topology_state),require_rectilinear_walk(topology_state)};
  for(unsigned j=0;j<5;++j){proof_recipes_add_constructor(ops[j]);fol_fold_begin(extra+j,ops[j]);}
  K33Input v=k33_input();ThmBody law=k33_statement("grid-k33-crossing-reduction");Symbol g=law.x;
  Theorem assumed=logic_assume(g),given=logic_and_left(assumed),rules=logic_and_right(assumed),rule[]={logic_and_left(rules),logic_and_left(logic_and_right(rules)),logic_and_right(logic_and_right(rules))};
  Theorem polygon=logic_and_left(given),rest=logic_and_right(given),order=logic_and_left(rest);rest=logic_and_right(rest);
  Theorem cuts=logic_and_left(rest),cut[]={logic_and_left(cuts),logic_and_left(logic_and_right(cuts)),logic_and_right(logic_and_right(cuts))};rest=logic_and_right(rest);
  Theorem ends=logic_and_left(rest),end[]={logic_and_left(ends),logic_and_left(logic_and_right(ends)),logic_and_right(logic_and_right(ends))},apart=logic_and_right(rest),disjoint[]={logic_and_left(apart),logic_and_left(logic_and_right(apart)),logic_and_right(logic_and_right(apart))};
  Theorem adjacent[5];for(unsigned j=0;j<5;++j){adjacent[j]=logic_and_left(order);order=logic_and_right(order);}
  Theorem bound[6],natural[6];bound[5]=order;
  Theorem simple=logic_and_left(fol_rewrite(polygon,topology_opened(require_grid_polygon(topology_state),X,v.grid))),nn=topology_polygon_natural(simple);
  Symbol domain=unary(require_successor(topology_state),topology_walk_count(X));Theorem nd=topology_walk_set_apply("nat-successor",topology_walk_count(X),topology_walk_count(X),nn),transitive=k33_natural_transitive(domain,nd);
  for(int j=4;j>=0;--j)bound[j]=set_theory_transitive_member(domain,v.index[j+1],v.index[j],transitive,topology_matched(bound[j+1],set_in(v.index[j+1],domain)),topology_matched(adjacent[j],set_in(v.index[j],v.index[j+1])));
  for(unsigned j=0;j<6;++j)natural[j]=topology_walk_set_apply("nat-member",domain,v.index[j],bool_implications_conjoin(nd,bound[j]));
  Theorem gap[4];unsigned first[]={0,1,2,3};
  for(unsigned j=0;j<4;++j){unsigned i=first[j];gap[j]=set_theory_transitive_member(v.index[i+2],v.index[i+1],v.index[i],k33_natural_transitive(v.index[i+2],natural[i+2]),topology_matched(adjacent[i+1],set_in(v.index[i+1],v.index[i+2])),topology_matched(adjacent[i],set_in(v.index[i],v.index[i+1])));}
  Theorem orders[]={bool_implications_conjoin(adjacent[0],bool_implications_conjoin(gap[1],bool_implications_conjoin(adjacent[3],bound[4]))),bool_implications_conjoin(gap[0],bool_implications_conjoin(adjacent[2],bool_implications_conjoin(gap[3],bound[5]))),bool_implications_conjoin(adjacent[1],bool_implications_conjoin(gap[2],bool_implications_conjoin(adjacent[4],bound[5])))};
  Theorem choices=topology_implication("three-crosscuts-share-side",X,term(boolean.Pair,v.grid,term(boolean.Pair,v.path[0],term(boolean.Pair,v.path[1],v.path[2]))),bool_implications_conjoin(polygon,cuts));
  ThmBody alternatives=topology_application(get_thm(choices)->y,boolean.Or),tail=topology_application(alternatives.y,boolean.Or);Symbol conditions[]={alternatives.x,tail.x,tail.y};Theorem branches[3];
  unsigned from[]={0,0,1},to[]={1,2,2};Symbol crossing=definition_require(topology_state,&jordan_challenge("polygon-crossing-obstruction")->recipe);
  for(unsigned j=0;j<3;++j){
    unsigned a=from[j],b=to[j];Symbol parent=j?term(boolean.And,g,alternatives.y):g,h=term(boolean.And,parent,conditions[j]);
    Theorem side=fol_rewrite(logic_and_right(logic_assume(h)),topology_opened(require_same_polygon_side(topology_state),X,term(boolean.Pair,v.path[a],v.path[b])));
    Theorem premise=bool_implications_conjoin(logic_weaken(h,polygon),bool_implications_conjoin(logic_weaken(h,orders[j]),bool_implications_conjoin(bool_implications_conjoin(logic_weaken(h,cut[a]),logic_weaken(h,cut[b])),bool_implications_conjoin(bool_implications_conjoin(logic_weaken(h,end[a]),logic_weaken(h,end[b])),side))));
    Theorem implication=fol_rewrite(logic_weaken(h,rule[j]),topology_opened(crossing,X,v.crossing[j]));
    Theorem clash=fol_apply_bounded(implication,premise,NULL);
    Theorem present=fol_align_conclusion_bounded(logic_weaken(h,disjoint[j]),topology_application(get_thm(clash)->y,boolean.Not).x,NULL);
    branches[j]=logic_contradiction(present,clash,boolean.False);
  }
  Theorem result=logic_or_cases(choices,branches[0],logic_or_cases(logic_and_right(logic_assume(term(boolean.And,g,alternatives.y))),branches[1],branches[2]));
  for(int j=4;j>=0;--j)fol_fold_end(extra+j);
  k33_end(&scopes);return result;
}
static Theorem ka_conjunction_align(Theorem fact,Symbol target);
PROFILE_STATIC_PROOF(grid_k33_obstruction,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("grid-k33-three-arcs"));
  require_topology_theorem(topology_state,jordan_challenge("three-arcs-grid-connected-obstruction"));
  K33Scopes scopes;k33_scopes(&scopes);FolFold folds[9];
  Symbol slice=require_slice_walk(topology_state),concat=require_concat_walk(topology_state),reverse=require_reverse_walk(topology_state),edgeWalk=require_edge_walk(topology_state),sub=require_integer_sub(topology_state),start=require_walk_start(topology_state),end=require_walk_end(topology_state),trace=require_walk_trace(topology_state),apply=require_graph_apply(topology_state);
  FolOperator ops[]={{slice,0,-1},{concat,0,-1},{reverse,0,1},{edgeWalk,0,-1},{sub,0,-1},{start,0,1},{end,0,1},{trace,0,1},{apply,0,-1}};fol_operators_begin(folds,9,ops);
  K33Input v=k33_input();ThmBody law=k33_statement("grid-k33-obstruction");
  Symbol a=term(slice,X,term(boolean.Pair,v.index[0],term(sub,v.index[2],v.index[0])));
  Symbol b=term(concat,term(slice,X,term(boolean.Pair,v.index[2],term(sub,v.index[3],v.index[2]))),unary(reverse,v.path[0]));
  Symbol closing=term(edgeWalk,unary(end,X),unary(start,X));
  Symbol wrap=term(concat,term(slice,X,term(boolean.Pair,v.index[5],term(sub,topology_walk_count(X),v.index[5]))),term(concat,closing,term(slice,X,term(boolean.Pair,boolean.False,v.index[0]))));
  Symbol c=term(concat,v.path[2],wrap),arms=term(boolean.Pair,a,term(boolean.Pair,b,c));
  Symbol marks=term(boolean.Pair,term(apply,X,v.index[1]),term(boolean.Pair,term(apply,X,v.index[3]),term(apply,X,v.index[5])));
  Symbol connections=term(boolean.Pair,unary(trace,v.path[1]),term(boolean.Pair,unary(trace,term(slice,X,term(boolean.Pair,v.index[3],term(sub,v.index[4],v.index[3])))),unary(trace,term(slice,X,term(boolean.Pair,v.index[4],term(sub,v.index[5],v.index[4]))))));
  Symbol data=term(boolean.Pair,v.grid,term(boolean.Pair,term(apply,X,v.index[4]),term(boolean.Pair,marks,connections)));
  Theorem geometry=topology_implication("grid-k33-three-arcs",X,Y,logic_assume(law.x));
  ThmBody application=*get_thm(theory_node(get_thm(geometry)->y).definition);
  geometry=fol_rewrite(geometry,topology_opened(application.f,application.x,application.y));
  Theorem rule=logic_from_truth(law.x,topology_truth("three-arcs-grid-connected-obstruction",arms,data));
  ThmBody implication=topology_application(get_thm(rule)->y,boolean.Impl);
  geometry=ka_conjunction_align(geometry,implication.x);
  Theorem result=logic_apply(rule,geometry);
  fol_operators_end(folds,9);k33_end(&scopes);return result;
}

static Theorem three_cycle_parity(Symbol *w,Symbol grid,Symbol families,Symbol point,Theorem finite,Theorem *familiesEqual,Theorem *polygon) {
  Symbol g=get_thm(finite)->x,data=term(boolean.Pair,grid,point),ep=require_edge_parity(topology_state),xor=require_xor(topology_state);
  Theorem sum=topology_implication("edge-parity-three-paths",families,data,finite),change[3];
  for(unsigned i=0;i<3;++i) {
    Theorem edges=topology_guarded_argument(ep,familiesEqual[i],data,false);
    Theorem bridge=topology_implication("polygon-edge-parity",w[i],data,polygon[i]);
    change[i]=topology_equal_chain(logic_eq_symmetry(edges),bridge);
  }
  Theorem converted=logic_eq_congruence(xor,change[0],logic_eq_congruence(xor,change[1],change[2]));
  (void)g;return topology_equal_chain(logic_eq_symmetry(converted),sum);
}
PROFILE_STATIC_PROOF(three_cycle_crosscut_obstruction,(void),()) {
  const char *deps[]={"polygon-opposite-parity-point","polygon-opposite-parity-separated","grid-crosscut-opposite-component","plane-complement-antitone","polygon-component-trap","path-component-self","polygon-parity-component","edge-parity-three-paths","polygon-edge-parity"};
  for(unsigned i=0;i<9;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  K33Scopes scopes;k33_scopes(&scopes);FolFold extra[6];Symbol ops[]={require_polygon_edge_set(topology_state),require_edge_parity(topology_state),require_polygon_parity(topology_state),require_walk_trace(topology_state),require_polygon_edge(topology_state),require_edge_midpoint(topology_state)};
  for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  ThmBody law=k33_statement("three-cycle-crosscut-obstruction");Symbol g=law.x,grid=unary(boolean.P0,Y),data=unary(boolean.P1,Y),pathData=unary(boolean.P0,data),p=unary(boolean.P0,pathData),z=unary(boolean.P1,pathData),rest=unary(boolean.P1,data),families=unary(boolean.P0,rest),ids=unary(boolean.P1,rest),w[]={boolean.P0,unary(boolean.P0,boolean.P1),unary(boolean.P1,boolean.P1)};
  Symbol outside[3];for(unsigned i=0;i<3;++i)outside[i]=unary(require_plane_complement(topology_state),unary(require_polygon_trace(topology_state),w[i]));
  Theorem given=logic_assume(g),polys=logic_and_left(given),tail=logic_and_right(given),finite=logic_and_left(tail);tail=logic_and_right(tail);Theorem equal=logic_and_left(tail);tail=logic_and_right(tail);Theorem cut=logic_and_left(tail);tail=logic_and_right(tail);Theorem side=logic_and_left(tail);tail=logic_and_right(tail);Theorem covers=logic_and_left(tail);tail=logic_and_right(tail);Theorem zm=logic_and_left(tail);tail=logic_and_right(tail);Theorem indices=logic_and_left(tail),hits=logic_and_right(tail);
  Theorem polygon[]={logic_and_left(polys),logic_and_left(logic_and_right(polys)),logic_and_right(logic_and_right(polys))},familiesEqual[]={logic_and_left(equal),logic_and_left(logic_and_right(equal)),logic_and_right(logic_and_right(equal))};
  Theorem ex=topology_implication("polygon-opposite-parity-point",w[0],term(boolean.Pair,grid,z),polygon[0]);Symbol q=fol_witness(get_thm(ex)->y,true);Theorem chosen=fol_exists_eliminate(ex),qm=logic_and_left(chosen),opposite=logic_and_right(chosen);
  /* The separation theorem expects parity(z)=not(parity(q)); reverse it by
   * applying not twice, without a second geometric argument. */
  Theorem reversed=fol_object_congruence(opposite,unary(boolean.Not,context.Bvar0));
  Symbol parity=require_polygon_parity(topology_state),pz=term(parity,w[0],z);
  reversed=topology_equal_chain(reversed,topology_exact_under(g,boolean_equation(unary(boolean.Not,unary(boolean.Not,pz)),pz,1,&pz)));
  Theorem separated=topology_implication("polygon-opposite-parity-separated",term(boolean.Pair,w[0],grid),term(boolean.Pair,z,q),bool_implications_conjoin(polygon[0],logic_eq_symmetry(reversed)));
  Theorem avoid=topology_implication("grid-crosscut-opposite-component",p,term(boolean.Pair,term(boolean.Pair,w[0],grid),term(boolean.Pair,z,q)),bool_implications_conjoin(cut,bool_implications_conjoin(side,separated)));
  Symbol component=require_path_component(topology_state),v=term(component,q,outside[0]),wall=set_union2(unary(require_polygon_trace(topology_state),w[0]),unary(require_walk_trace(topology_state),p)),outWall=unary(require_plane_complement(topology_state),wall);
  Theorem validQ=logic_and_left(fol_rewrite(qm,topology_complement_member(q,unary(require_polygon_trace(topology_state),w[0]))));
  Theorem self=topology_implication("path-component-self",q,outside[0],bool_implications_conjoin(validQ,qm)),transport[2];
  for(unsigned i=0;i<2;++i) {
    Theorem cover=i?logic_and_right(covers):logic_and_left(covers),bound=i?logic_and_right(indices):logic_and_left(indices),hit=i?logic_and_right(hits):logic_and_left(hits);
    Symbol index=unary(i?boolean.P1:boolean.P0,ids),trace=unary(require_polygon_trace(topology_state),w[i+1]);
    Theorem inclusion=topology_implication("plane-complement-antitone",trace,wall,cover);
    Theorem subset=topology_subset_chain(v,outWall,outside[i+1],avoid,inclusion);
    Theorem premise=bool_implications_conjoin(bool_implications_conjoin(polygon[0],polygon[i+1]),bool_implications_conjoin(qm,bool_implications_conjoin(bound,bool_implications_conjoin(subset,hit))));
    Theorem trapped=topology_implication("polygon-component-trap",term(boolean.Pair,w[0],w[i+1]),term(boolean.Pair,grid,term(boolean.Pair,term(boolean.Pair,q,z),index)),premise);
    Theorem member=topology_subset_member(q,v,term(component,z,outside[i+1]),trapped,self);
    transport[i]=logic_eq_symmetry(topology_implication("polygon-parity-component",term(boolean.Pair,w[i+1],grid),term(boolean.Pair,z,q),bool_implications_conjoin(polygon[i+1],member)));
  }
  Theorem atQ=three_cycle_parity(w,grid,families,q,finite,familiesEqual,polygon),atZ=three_cycle_parity(w,grid,families,z,finite,familiesEqual,polygon);Symbol xor=require_xor(topology_state);
  Theorem change=logic_eq_congruence(xor,opposite,logic_eq_congruence(xor,transport[0],transport[1]));
  Symbol atoms[]={pz,term(parity,w[1],z),term(parity,w[2],z)},word=term(xor,atoms[0],term(xor,atoms[1],atoms[2]));
  ThmBody changed=topology_application(get_thm(change)->y,equality_axioms.Eq);
  Theorem algebra=topology_exact_under(g,boolean_equation(changed.y,unary(boolean.Not,word),3,atoms));
  Theorem clash=topology_equal_chain(logic_eq_symmetry(atQ),topology_equal_chain(change,algebra));
  clash=topology_equal_chain(clash,fol_object_congruence(atZ,unary(boolean.Not,context.Bvar0)));
  clash=topology_equal_chain(clash,topology_exact_under(g,boolean_equation(unary(boolean.Not,boolean.False),boolean.True,0,NULL)));
  Theorem truth=logic_from_truth(g,proof_equation(proof_refl(boolean.True)));
  Theorem result=fol_eq_rewrite_bounded(truth,logic_eq_symmetry(clash),NULL);
  (void)zm;for(int i=5;i>=0;--i)fol_fold_end(extra+i);k33_end(&scopes);return result;
}
static Theorem three_arcs_grid_polygons_build(bool nonempty) {
  const char *deps[]={nonempty?"nonempty-grid-arms-polygon":"two-arcs-grid-polygon-edges","reverse-walk-simple","reverse-walk-graph","reverse-walk-endpoints","reverse-walk-trace","reverse-grid-walk-edges","reverse-walk-edge-set"};
  for(unsigned i=0;i<7;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  K33Scopes scopes;k33_scopes(&scopes);FolFold extra[9];
  Symbol simple=require_vertex_simple_walk(topology_state),valid=require_rectilinear_walk(topology_state),edges=require_walk_edges(topology_state),trace=require_walk_trace(topology_state),start=require_walk_start(topology_state),end=require_walk_end(topology_state),reverse=require_reverse_walk(topology_state),we=require_walk_edge_set(topology_state),pe=require_polygon_edge_set(topology_state);
  FolOperator ops[]={{simple,0,1},{valid,0,1},{edges,2,-1},{trace,0,1},{start,0,1},{end,0,1},{reverse,0,1},{we,0,1},{pe,0,1}};fol_operators_begin(extra,9,ops);
  ThmBody law=k33_statement(nonempty?"nonempty-three-arcs-grid-polygons":"three-arcs-grid-polygons");Symbol g=law.x,w[]={boolean.P0,unary(boolean.P0,boolean.P1),unary(boolean.P1,boolean.P1)};
  Theorem given=logic_assume(g),shape=logic_and_left(given),tail=logic_and_right(given),joins=logic_and_left(tail),only=logic_and_right(tail),shapes[]={logic_and_left(shape),logic_and_left(logic_and_right(shape)),logic_and_right(logic_and_right(shape))},js[]={logic_and_left(joins),logic_and_right(joins)},os[]={logic_and_left(only),logic_and_left(logic_and_right(only)),logic_and_right(logic_and_right(only))};
  Theorem si[3],ed[3],large[3],va[3],na[3],nz[3];
  for(unsigned i=0;i<3;++i) {
    si[i]=logic_and_left(shapes[i]);Theorem rest=logic_and_right(shapes[i]);ed[i]=logic_and_left(rest);large[i]=logic_and_right(rest);
    va[i]=logic_and_left(fol_rewrite(si[i],topology_opened(simple,w[i],w[i])));
    na[i]=logic_and_left(fol_rewrite(va[i],topology_walk_structure(w[i])));
    Symbol n=topology_walk_count(w[i]);nz[i]=nonempty?topology_matched(large[i],unary(boolean.Not,eq_value(n,boolean.False))):set_member_nonempty(n,boolean.True,fol_align_conclusion_bounded(large[i],set_in(boolean.True,n),NULL));
  }
  Symbol polygon=require_grid_polygon(topology_state),r=unary(reverse,w[1]),cycles[3];Theorem payload[3];
  for(unsigned i=0;i<3;++i) {
    Symbol a=i<2?w[0]:r,b=i<2?w[i+1]:w[2];Theorem sa,sb,ea,eb,join,intersection,enough,nonzero;
    if(i<2){sa=si[0];sb=si[i+1];ea=ed[0];eb=ed[i+1];join=js[i];intersection=os[i];enough=nonempty?nz[0]:large[0];nonzero=nz[i+1];}
    else {
      sa=topology_implication("reverse-walk-simple",w[1],w[1],si[1]);sb=si[2];
      ea=topology_implication("reverse-grid-walk-edges",w[1],Y,bool_implications_conjoin(na[1],ed[1]));eb=ed[2];
      Theorem ends=topology_implication("reverse-walk-endpoints",w[1],w[1],na[1]);
      Theorem first=topology_equal_chain(logic_and_right(ends),topology_equal_chain(logic_eq_symmetry(logic_and_left(js[0])),logic_and_left(js[1])));
      Theorem second=topology_equal_chain(logic_and_right(js[1]),topology_equal_chain(logic_eq_symmetry(logic_and_right(js[0])),logic_eq_symmetry(logic_and_left(ends))));
      join=bool_implications_conjoin(first,second);
      Theorem reversedTrace=topology_implication("reverse-walk-trace",w[1],w[1],va[1]);
      Theorem meet=topology_guarded_argument(require_intersection(topology_state),logic_eq_symmetry(reversedTrace),unary(trace,w[2]),false);
      Symbol oldEnds=set_upair(unary(start,w[0]),unary(end,w[0])),newMeet=set_intersect2(unary(trace,r),unary(trace,w[2]));
      intersection=fol_eq_rewrite_bounded(os[2],topology_guarded_argument(sets.Subset,meet,oldEnds,false),NULL);
      Theorem rs=topology_equal_chain(logic_and_left(ends),logic_and_right(js[0])),re=topology_equal_chain(logic_and_right(ends),logic_eq_symmetry(logic_and_left(js[0])));
      Theorem endpointSet=fol_object_congruence(rs,set_upair(context.Bvar0,ctx_lift(unary(end,r))));
      endpointSet=topology_equal_chain(endpointSet,fol_object_congruence(re,set_upair(ctx_lift(unary(start,w[0])),context.Bvar0)));
      intersection=fol_eq_rewrite_bounded(intersection,topology_guarded_argument(sets.Subset,logic_eq_symmetry(endpointSet),newMeet,true),NULL);
      Theorem length=logic_and_left(logic_from_truth(g,topology_truth("reverse-walk-graph",w[1],w[1])));
      enough=nonempty?fol_eq_rewrite_bounded(nz[1],fol_predicate_congruence(logic_eq_symmetry(length),unary(boolean.Not,eq_value(context.Bvar0,boolean.False))),NULL):fol_eq_rewrite_bounded(large[1],topology_guarded_argument(sets.In,logic_eq_symmetry(length),boolean.True,true),NULL);nonzero=nz[2];
    }
    Theorem premise=bool_implications_conjoin(bool_implications_conjoin(sa,sb),bool_implications_conjoin(bool_implications_conjoin(ea,eb),bool_implications_conjoin(join,bool_implications_conjoin(intersection,bool_implications_conjoin(enough,nonzero)))));
    Theorem ex=topology_implication(nonempty?"nonempty-grid-arms-polygon":"two-arcs-grid-polygon-edges",term(boolean.Pair,a,b),Y,premise),at=fol_exists_eliminate(ex),facts=nonempty?at:logic_and_right(logic_and_right(at));
    Theorem poly=logic_and_left(facts);cycles[i]=topology_application(get_thm(poly)->y,polygon).x;
    if(i==2) {
      Theorem equations=logic_and_right(facts),t=logic_and_left(equations),e=logic_and_right(equations);
      Theorem reversedTrace=topology_implication("reverse-walk-trace",w[1],w[1],va[1]);
      Theorem reversedEdges=topology_implication("reverse-walk-edge-set",w[1],Y,bool_implications_conjoin(va[1],bool_implications_conjoin(nz[1],ed[1])));
      t=topology_equal_chain(t,topology_guarded_argument(sets.Union2,reversedTrace,unary(trace,w[2]),false));
      e=topology_equal_chain(e,topology_guarded_argument(sets.Union2,reversedEdges,unary(we,w[2]),false));
      payload[i]=bool_implications_conjoin(poly,bool_implications_conjoin(t,e));
    }else payload[i]=facts;
  }
  Symbol witness=term(boolean.Pair,cycles[0],term(boolean.Pair,cycles[1],cycles[2]));
  Theorem result=fol_exists_intro(law.y,witness,bool_implications_conjoin(payload[0],bool_implications_conjoin(payload[1],payload[2])));
  fol_operators_end(extra,9);k33_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(three_arcs_grid_polygons,(void),()) {return three_arcs_grid_polygons_build(false);}
PROFILE_STATIC_PROOF(nonempty_three_arcs_grid_polygons,(void),()) {return three_arcs_grid_polygons_build(true);}

/* A tiny membership recipe, shared by the finite geometric assembly below. */
static Theorem arc_union_inclusion(Symbol g,Symbol a,Symbol b,bool right) {
  Symbol from=right?b:a,to=set_union2(a,b),z=set_subset_witness(from,to),h=term(boolean.And,g,set_in(z,from));
  Theorem member=logic_or_intro(logic_and_right(logic_assume(h)),set_in(z,right?a:b),right);
  return set_subset_intro(from,to,logic_curry(fol_rewrite_reverse(member,set_union2_membership(z,a,b))));
}
static Theorem three_arcs_grid_separators_build(bool nonempty) {
  const char *deps[]={nonempty?"nonempty-three-arcs-grid-polygons":"three-arcs-grid-polygons","walk-edge-family","nontrivial-walk-edge-set-support","walk-edge-set-finite","nontrivial-grid-walk-endpoints","grid-edge-families-apart","simple-walk-endpoints-distinct","walk-end-in-trace","walk-start-in-trace"};
  for(unsigned i=0;i<9;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  K33Scopes scopes;k33_scopes(&scopes);FolFold folds[11];
  Symbol simple=require_vertex_simple_walk(topology_state),valid=require_rectilinear_walk(topology_state),edges=require_walk_edges(topology_state),trace=require_walk_trace(topology_state),start=require_walk_start(topology_state),end=require_walk_end(topology_state),we=require_walk_edge_set(topology_state),pe=require_polygon_edge_set(topology_state),family=require_grid_edge_family(topology_state),finite=require_finite(topology_state);
  FolOperator ops[]={{simple,0,1},{valid,0,1},{edges,2,-1},{trace,0,1},{start,0,1},{end,0,1},{we,0,1},{pe,0,1},{family,0,-1},{finite,0,1},{sets.Disjoint,0,-1}};fol_operators_begin(folds,11,ops);
  ThmBody law=k33_statement(nonempty?"nonempty-three-arcs-grid-separators":"three-arcs-grid-separators");Symbol g=law.x,w[]={boolean.P0,unary(boolean.P0,boolean.P1),unary(boolean.P1,boolean.P1)},es[3],ts[3];
  Theorem given=logic_assume(g),shape=logic_and_left(given),tail=logic_and_right(given),joins=logic_and_left(tail),only=logic_and_right(tail),shapes[]={logic_and_left(shape),logic_and_left(logic_and_right(shape)),logic_and_right(logic_and_right(shape))},js[]={logic_and_left(joins),logic_and_right(joins)},os[]={logic_and_left(only),logic_and_left(logic_and_right(only)),logic_and_right(logic_and_right(only))};
  Theorem si[3],ed[3],va[3],na[3],nz[3],fs[3],supports[3],fins[3];
  for(unsigned i=0;i<3;++i) {
    es[i]=unary(we,w[i]);ts[i]=unary(trace,w[i]);si[i]=logic_and_left(shapes[i]);Theorem rest=logic_and_right(shapes[i]);ed[i]=logic_and_left(rest);
    va[i]=logic_and_left(fol_rewrite(si[i],topology_opened(simple,w[i],w[i])));na[i]=logic_and_left(fol_rewrite(va[i],topology_walk_structure(w[i])));
    Symbol n=topology_walk_count(w[i]);nz[i]=nonempty?topology_matched(logic_and_right(rest),unary(boolean.Not,eq_value(n,boolean.False))):set_member_nonempty(n,boolean.True,fol_align_conclusion_bounded(logic_and_right(rest),set_in(boolean.True,n),NULL));
    fs[i]=topology_implication("walk-edge-family",w[i],Y,bool_implications_conjoin(na[i],ed[i]));
    supports[i]=topology_implication("nontrivial-walk-edge-set-support",w[i],Y,bool_implications_conjoin(va[i],nz[i]));
    fins[i]=logic_from_truth(g,topology_truth("walk-edge-set-finite",w[i],Y));
  }
  Theorem endpoints=topology_implication("nontrivial-grid-walk-endpoints",w[0],Y,bool_implications_conjoin(va[0],bool_implications_conjoin(nz[0],ed[0]))),apart[3];
  Symbol u=unary(start,w[0]),v=unary(end,w[0]),ends=set_upair(u,v);unsigned left[]={0,0,1},right[]={1,2,2};
  for(unsigned i=0;i<3;++i) {
    unsigned a=left[i],b=right[i];
    Theorem meet=topology_guarded_argument(require_intersection(topology_state),supports[a],set_bigunion(es[b]),false);
    meet=topology_equal_chain(meet,topology_guarded_argument(require_intersection(topology_state),supports[b],ts[a],true));
    Theorem sub=fol_eq_rewrite_bounded(os[i],topology_guarded_argument(sets.Subset,logic_eq_symmetry(meet),ends,false),NULL);
    apart[i]=topology_implication("grid-edge-families-apart",term(boolean.Pair,es[a],es[b]),term(boolean.Pair,Y,term(boolean.Pair,u,v)),bool_implications_conjoin(bool_implications_conjoin(fs[a],fs[b]),bool_implications_conjoin(endpoints,sub)));
  }
  Theorem ex=topology_implication(nonempty?"nonempty-three-arcs-grid-polygons":"three-arcs-grid-polygons",X,Y,given);Symbol witness=fol_witness(get_thm(ex)->y,true);Theorem cycles=fol_exists_eliminate(ex),cs[]={logic_and_left(cycles),logic_and_left(logic_and_right(cycles)),logic_and_right(logic_and_right(cycles))};
  Symbol polygon=require_grid_polygon(topology_state),boundary=require_polygon_trace(topology_state),p[3],bt[3];Theorem traceEq[3];
  for(unsigned i=0;i<3;++i){p[i]=topology_application(get_thm(logic_and_left(cs[i]))->y,polygon).x;bt[i]=unary(boundary,p[i]);traceEq[i]=logic_and_left(logic_and_right(cs[i]));}
  Symbol ce[]={unary(start,w[2]),unary(end,w[2])},cutEnds=set_upair(ce[0],ce[1]),meet=set_intersect2(ts[2],bt[0]);
  Theorem endpointEq[]={logic_eq_symmetry(logic_and_left(js[1])),logic_and_right(js[1])};
  Theorem endpointsEq=fol_object_congruence(endpointEq[0],set_upair(context.Bvar0,ctx_lift(ce[1])));
  endpointsEq=topology_equal_chain(endpointsEq,fol_object_congruence(endpointEq[1],set_upair(ctx_lift(v),context.Bvar0)));
  endpointsEq=topology_equal_chain(endpointsEq,topology_exact_under(g,set_upair_commutative(v,u)));
  Symbol z=set_subset_witness(meet,cutEnds),h=term(boolean.And,g,set_in(z,meet));
  Theorem member=fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(z,ts[2],bt[0]));
  Theorem inBoundary=fol_eq_rewrite_bounded(logic_and_right(member),topology_guarded_argument(sets.In,logic_weaken(h,traceEq[0]),z,true),NULL);
  Theorem choices=fol_rewrite(inBoundary,set_union2_membership(z,ts[0],ts[1])),branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol k=term(boolean.And,h,set_in(z,ts[i]));
    Theorem inBoth=fol_rewrite_reverse(bool_implications_conjoin(logic_and_right(logic_assume(k)),logic_weaken(k,logic_and_left(member))),set_intersection_membership(z,ts[i],ts[2]));
    Theorem sub=fol_align_conclusion_bounded(logic_weaken(k,os[i+1]),set_subset(set_intersect2(ts[i],ts[2]),ends),NULL);
    Theorem inEnds=topology_subset_member(z,set_intersect2(ts[i],ts[2]),ends,sub,inBoth);
    branches[i]=fol_eq_rewrite_bounded(inEnds,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_weaken(k,endpointsEq)),z,true),NULL);
  }
  Theorem forward=set_subset_intro(meet,cutEnds,logic_curry(fol_align_conclusion_bounded(logic_or_cases(choices,branches[0],branches[1]),set_in(z,cutEnds),NULL))),hits[2];
  for(unsigned i=0;i<2;++i) {
    Theorem inCut=i?topology_implication("walk-end-in-trace",w[2],Y,va[2]):logic_from_truth(g,topology_truth("walk-start-in-trace",w[2],Y));
    Theorem inA=i?logic_from_truth(g,topology_truth("walk-start-in-trace",w[0],Y)):topology_implication("walk-end-in-trace",w[0],Y,va[0]);
    inA=fol_eq_rewrite_bounded(inA,topology_guarded_argument(sets.In,logic_eq_symmetry(endpointEq[i]),ts[0],false),NULL);
    Theorem inUnion=fol_rewrite_reverse(logic_or_intro(inA,set_in(ce[i],ts[1]),false),set_union2_membership(ce[i],ts[0],ts[1]));
    inBoundary=fol_eq_rewrite_bounded(inUnion,topology_guarded_argument(sets.In,logic_eq_symmetry(traceEq[0]),ce[i],true),NULL);
    hits[i]=fol_rewrite_reverse(bool_implications_conjoin(inCut,inBoundary),set_intersection_membership(ce[i],ts[2],bt[0]));
  }
  Theorem backward=fol_apply_bounded(logic_from_truth(g,proof_equation(set_upair_subset(ce[0],ce[1],meet))),bool_implications_conjoin(hits[0],hits[1]),NULL);
  Theorem intersection=fol_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(meet,cutEnds));
  Theorem distinct=topology_implication("simple-walk-endpoints-distinct",w[2],Y,bool_implications_conjoin(si[2],nz[2]));
  Theorem cut=fol_rewrite_reverse(bool_implications_conjoin(si[2],bool_implications_conjoin(ed[2],bool_implications_conjoin(distinct,intersection))),topology_opened(require_grid_crosscut(topology_state),w[2],term(boolean.Pair,p[0],Y)));
  Theorem covers[2];Symbol unionAB=set_union2(ts[0],ts[1]),wall=set_union2(bt[0],ts[2]);
  for(unsigned i=0;i<2;++i) {
    Theorem sub=arc_union_inclusion(g,ts[0],ts[1],i!=0);
    sub=fol_eq_rewrite_bounded(sub,topology_guarded_argument(sets.Subset,logic_eq_symmetry(traceEq[0]),ts[i],true),NULL);
    sub=fol_apply_bounded(logic_from_truth(g,proof_equation(set_union_monotone(ts[i],bt[0],ts[2]))),sub,NULL);
    covers[i]=fol_eq_rewrite_bounded(sub,topology_guarded_argument(sets.Subset,logic_eq_symmetry(traceEq[i+1]),wall,false),NULL);
  }
  Theorem families=bool_implications_conjoin(bool_implications_conjoin(fins[0],bool_implications_conjoin(fins[1],fins[2])),bool_implications_conjoin(apart[0],bool_implications_conjoin(apart[1],apart[2])));
  Theorem geometry=bool_implications_conjoin(families,bool_implications_conjoin(cut,bool_implications_conjoin(covers[0],covers[1])));
  Theorem result=fol_exists_intro(law.y,witness,bool_implications_conjoin(cycles,geometry));
  (void)unionAB;fol_operators_end(folds,11);k33_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(three_arcs_grid_separators,(void),()) {return three_arcs_grid_separators_build(false);}
PROFILE_STATIC_PROOF(nonempty_three_arcs_grid_separators,(void),()) {return three_arcs_grid_separators_build(true);}

/* The only geometric witness needed by the theta comparison: choose an
 * ordinary edge of an arc, recover its index in the enclosing cycle, and put
 * that cycle edge's midpoint in the open arc.  Recovering an index from the
 * edge image avoids reindexing concatenated walks. */
static Theorem k33_interior_member(Symbol p,Symbol w) {
  Symbol trace=unary(require_walk_trace(topology_state),w),ends=set_upair(unary(require_walk_start(topology_state),w),unary(require_walk_end(topology_state),w));
  Theorem def=topology_opened(require_walk_interior(topology_state),w,w);
  Theorem explicit=fol_equal(get_thm(def)->f,set_difference(trace,ends));
  return topology_chain(proof_congruence(sets.In,proof_refl(p),topology_chain(def,explicit)),set_difference_membership(p,trace,ends));
}
static void k33_arc_midpoint(Symbol w,Symbol arc,Symbol grid,Theorem polygon,Theorem simple,Theorem edges,Theorem longEnough,Symbol pick,Theorem included,Symbol *index,Theorem *bound,Theorem *hit) {
  Symbol g=get_thm(polygon)->x,we=require_walk_edge_set(topology_state),pe=require_polygon_edge_set(topology_state),edge=require_polygon_edge(topology_state),mid=require_edge_midpoint(topology_state),interior=require_grid_edge_interior(topology_state),n=topology_walk_count(arc),family=unary(we,arc),cycleFamily=unary(pe,w);
  Theorem valid=logic_and_left(fol_rewrite(simple,topology_opened(require_vertex_simple_walk(topology_state),arc,arc))),natural=logic_and_left(fol_rewrite(valid,topology_walk_structure(arc)));
  Theorem nonzero=set_member_nonempty(n,pick,longEnough),support=topology_implication("nontrivial-walk-edge-set-support",arc,grid,bool_implications_conjoin(valid,nonzero));
  Theorem def=topology_opened(we,arc,arc);ThmBody image=topology_application(get_thm(def)->f,sets.Image);
  Symbol e=get_thm(fol_value(pick,image.y))->f;
  Theorem nb=fol_eq_rewrite_bounded(longEnough,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_fixed_natural(n,natural)),pick,true),NULL);
  Theorem same=logic_from_truth(g,proof_equation(eq_reflexive(e)));
  Theorem mem=set_image_membership(e,image.x,image.y);
  Theorem em=fol_rewrite_reverse(fol_exists_intro(get_thm(mem)->f,pick,bool_implications_conjoin(nb,same)),mem);
  em=fol_rewrite_reverse(em,proof_congruence(sets.In,proof_refl(e),def));
  Theorem cm=topology_subset_member(e,family,cycleFamily,included,em);
  Theorem pd=topology_opened(pe,w,w);ThmBody pi=topology_application(get_thm(pd)->f,sets.Image);
  Theorem ex=fol_rewrite(fol_rewrite(cm,proof_congruence(sets.In,proof_refl(e),pd)),set_image_membership(e,pi.x,pi.y));
  *index=fol_witness(get_thm(ex)->y,true);Theorem origin=fol_exists_eliminate(ex),edgeEq=logic_and_right(origin);
  Theorem polyParts=fol_rewrite(polygon,topology_opened(require_grid_polygon(topology_state),w,grid));
  Theorem pv=logic_and_left(fol_rewrite(logic_and_left(polyParts),topology_opened(require_vertex_simple_walk(topology_state),w,w)));
  Theorem pn=logic_and_left(fol_rewrite(pv,topology_walk_structure(w)));
  proof_profile_enter("theta midpoint: cyclic bound");
  *bound=fol_eq_rewrite_bounded(logic_and_left(origin),topology_guarded_argument(sets.In,topology_walk_next_as_successor(topology_walk_count(w),pn),*index,true),NULL);
  proof_profile_leave();proof_profile_enter("theta midpoint: indexed edge");
  Theorem allEdges=topology_implication("grid-polygon-indexed-edges",w,grid,polygon);
  Theorem isEdge=fol_apply_bounded(fol_all_eliminate(allEdges,*index),logic_and_left(origin),NULL);
  proof_profile_leave();
  Symbol ep=term(edge,w,*index),point=unary(mid,ep),segment=term(require_polygon_edge_trace(topology_state),w,*index);
  Theorem middle=topology_implication("grid-edge-midpoint-interior",ep,grid,isEdge);
  Theorem im=fol_rewrite(middle,topology_exact_truth(topology_truth("edge-interior-membership",ep,point)));
  Theorem inSegment=fol_rewrite_reverse(logic_and_left(im),proof_congruence(sets.In,proof_refl(point),topology_polygon_trace_as_axis(w,*index)));
  edgeEq=fol_align_conclusion_bounded(edgeEq,eq_value(e,segment),NULL);
  Theorem inE=fol_eq_rewrite_bounded(inSegment,topology_guarded_argument(sets.In,logic_eq_symmetry(edgeEq),point,true),NULL);
  Theorem big=set_bigunion_membership(point,family);
  Theorem inTrace=fol_rewrite_reverse(fol_exists_intro(get_thm(big)->f,e,bool_implications_conjoin(em,inE)),big);
  inTrace=fol_eq_rewrite_bounded(inTrace,topology_guarded_argument(sets.In,support,point,true),NULL);
  Theorem vertices=topology_implication("nontrivial-grid-walk-endpoints",arc,grid,bool_implications_conjoin(valid,bool_implications_conjoin(nonzero,edges))),different[2];
  Symbol ends[]={unary(require_walk_start(topology_state),arc),unary(require_walk_end(topology_state),arc)};
  for(unsigned j=0;j<2;++j) {
    Theorem absent=topology_implication("grid-edge-interior-vertex",term(boolean.Pair,ep,ends[j]),grid,bool_implications_conjoin(isEdge,j?logic_and_right(vertices):logic_and_left(vertices)));
    Symbol h=term(boolean.And,g,eq_value(point,ends[j]));
    Theorem bad=fol_eq_rewrite_bounded(logic_weaken(h,middle),topology_guarded_argument(sets.In,logic_and_right(logic_assume(h)),unary(interior,ep),false),NULL);
    different[j]=topology_negate_after_contradiction(logic_contradiction(bad,logic_weaken(h,absent),boolean.False));
  }
  Symbol atoms[]={eq_value(point,ends[0]),eq_value(point,ends[1])};
  Theorem absent=bool_implications_conjoin(different[0],different[1]);
  absent=fol_rewrite(absent,boolean_equation(get_thm(absent)->y,unary(boolean.Not,term(boolean.Or,atoms[0],atoms[1])),2,atoms));
  absent=fol_rewrite_reverse(absent,proof_diagonal_congruence(boolean.Not,set_upair_membership(point,ends[0],ends[1])));
  *hit=fol_rewrite_reverse(bool_implications_conjoin(inTrace,absent),k33_interior_member(point,arc));
}
static Theorem k33_first_index(Symbol w,Theorem simple,Theorem count,bool nonempty) {
  Symbol n=topology_walk_count(w);
  Theorem valid=logic_and_left(fol_rewrite(simple,topology_opened(require_vertex_simple_walk(topology_state),w,w)));
  Theorem natural=logic_and_left(fol_rewrite(valid,topology_walk_structure(w)));
  Theorem ordinal=logic_and_left(fol_rewrite(natural,topology_opened(require_natural(topology_state),n,n)));
  Theorem nz=nonempty?topology_matched(count,unary(boolean.Not,eq_value(n,boolean.False))):set_member_nonempty(n,boolean.True,topology_matched(count,set_in(boolean.True,n)));
  return fol_eq_rewrite_bounded(nz,logic_eq_symmetry(topology_walk_set_apply("ordinal-zero-order",n,n,ordinal)),NULL);
}
static Theorem three_arcs_grid_separation_build(bool nonempty) {
  const char *deps[]={nonempty?"nonempty-three-arcs-grid-separators":"three-arcs-grid-separators","three-cycle-crosscut-obstruction","simple-grid-walk-arc","walk-arc-interior-connected","grid-polygon-complement-open","connected-subset-component","path-component-equal","plane-complement-antitone","nontrivial-walk-edge-set-support","nontrivial-grid-walk-endpoints","grid-polygon-indexed-edges","grid-edge-midpoint-interior","edge-interior-membership","grid-edge-interior-vertex"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  K33Scopes scopes;k33_scopes(&scopes);FolFold folds[24];
  Symbol simple=require_vertex_simple_walk(topology_state),valid=require_rectilinear_walk(topology_state),edges=require_walk_edges(topology_state),trace=require_walk_trace(topology_state),start=require_walk_start(topology_state),end=require_walk_end(topology_state),we=require_walk_edge_set(topology_state),pe=require_polygon_edge_set(topology_state),inside=require_walk_interior(topology_state),component=require_path_component(topology_state),comp=require_plane_complement(topology_state),boundary=require_polygon_trace(topology_state),connected=require_plane_connected(topology_state),open=require_plane_open(topology_state),walkArc=require_walk_arc(topology_state);
  FolOperator ops[]={{simple,0,1},{valid,0,1},{edges,2,-1},{trace,0,1},{start,0,1},{end,0,1},{we,0,1},{pe,0,1},{connected,0,1},{open,0,1},{walkArc,0,-1},{require_polygon_edge(topology_state),0,-1},{require_polygon_edge_trace(topology_state),0,-1},{require_edge_midpoint(topology_state),0,1},{require_grid_edge_interior(topology_state),0,1},{require_natural(topology_state),0,1},{require_grid_vertex(topology_state),0,-1},{require_natural_successor(topology_state),0,1},{require_successor(topology_state),0,1},{require_to_nat(topology_state),0,1},{require_graph_apply(topology_state),0,-1},{require_grid_edge(topology_state),0,-1},{require_finite(topology_state),0,1},{sets.Disjoint,0,-1}};fol_operators_begin(folds,24,ops);
  ThmBody law=k33_statement(nonempty?"nonempty-three-arcs-grid-separation":"three-arcs-grid-separation");Symbol g=law.x,grid=unary(boolean.P0,Y),data=unary(boolean.P1,Y),z=unary(boolean.P0,data),marks=unary(boolean.P1,data),w[]={boolean.P0,unary(boolean.P0,boolean.P1),unary(boolean.P1,boolean.P1)},m[]={unary(boolean.P0,marks),unary(boolean.P0,unary(boolean.P1,marks)),unary(boolean.P1,unary(boolean.P1,marks))};
  Theorem given=logic_assume(g),shape=logic_and_left(given),rest=logic_and_right(given),marked=logic_and_left(rest),outsideAll=logic_and_right(rest);
  Theorem shapes=logic_and_left(shape),joins=logic_and_left(logic_and_right(shape)),only=logic_and_right(logic_and_right(shape));
  Theorem sh[]={logic_and_left(shapes),logic_and_left(logic_and_right(shapes)),logic_and_right(logic_and_right(shapes))},mi[]={logic_and_left(marked),logic_and_left(logic_and_right(marked)),logic_and_right(logic_and_right(marked))},os[]={logic_and_left(only),logic_and_left(logic_and_right(only)),logic_and_right(logic_and_right(only))};
  Theorem ex=topology_implication(nonempty?"nonempty-three-arcs-grid-separators":"three-arcs-grid-separators",X,grid,shape);Symbol witness=fol_witness(get_thm(ex)->y,true);Theorem supplied=fol_exists_eliminate(ex),cycles=logic_and_left(supplied),geometry=logic_and_right(supplied),cs[]={logic_and_left(cycles),logic_and_left(logic_and_right(cycles)),logic_and_right(logic_and_right(cycles))};
  Symbol p[3],bt[3],out[3],ts[3],ins[3];Theorem polys[3],te[3],ee[3],si[3],ed[3],length[3];
  for(unsigned i=0;i<3;++i) {
    polys[i]=logic_and_left(cs[i]);p[i]=topology_application(get_thm(polys[i])->y,require_grid_polygon(topology_state)).x;bt[i]=unary(boundary,p[i]);out[i]=unary(comp,bt[i]);ts[i]=unary(trace,w[i]);ins[i]=unary(inside,w[i]);
    te[i]=logic_and_left(logic_and_right(cs[i]));ee[i]=logic_and_right(logic_and_right(cs[i]));si[i]=logic_and_left(sh[i]);ed[i]=logic_and_left(logic_and_right(sh[i]));length[i]=nonempty?k33_first_index(w[i],si[i],logic_and_right(logic_and_right(sh[i])),true):fol_align_conclusion_bounded(logic_and_right(logic_and_right(sh[i])),set_in(boolean.True,topology_walk_count(w[i])),NULL);
  }
  ThmBody evaluated=topology_application(get_thm(fol_evaluate(witness,fol_body(law.y,true)))->f,boolean.And);
  Symbol positive=topology_application(evaluated.y,boolean.Not).x,h=term(boolean.And,g,positive);
  Theorem sameSides=logic_and_right(logic_assume(h)),side[]={logic_and_left(sameSides),logic_and_left(logic_and_right(sameSides)),logic_and_right(logic_and_right(sameSides))},sub[3];
  Symbol commonEnds=set_upair(unary(start,w[0]),unary(end,w[0]));
  for(unsigned i=0;i<3;++i) {
    unsigned other[2],at=0;for(unsigned j=0;j<3;++j)if(i!=j)other[at++]=j;
    Theorem nonzero=set_member_nonempty(topology_walk_count(w[i]),nonempty?boolean.False:boolean.True,logic_weaken(h,length[i]));
    Theorem ar=topology_implication("simple-grid-walk-arc",w[i],grid,bool_implications_conjoin(logic_weaken(h,si[i]),bool_implications_conjoin(logic_weaken(h,ed[i]),nonzero)));
    Symbol f=fol_witness(get_thm(ar)->y,true);Theorem cn=topology_implication("walk-arc-interior-connected",f,w[i],fol_exists_eliminate(ar));
    Theorem typed=logic_and_left(fol_rewrite(cn,topology_opened(connected,ins[i],ins[i])));
    Symbol v=set_subset_witness(ins[i],out[2-i]),k=term(boolean.And,h,set_in(v,ins[i]));
    Theorem im=fol_rewrite(logic_and_right(logic_assume(k)),k33_interior_member(v,w[i]));
    Theorem absent=logic_and_right(im);
    if(i) {
      Theorem j=i==1?logic_and_left(joins):logic_and_right(joins);
      Theorem e0=logic_eq_symmetry(logic_and_left(j)),e1=logic_and_right(j);
      Theorem endsEq=fol_object_congruence(e0,set_upair(context.Bvar0,ctx_lift(unary(end,w[i]))));
      endsEq=topology_equal_chain(endsEq,fol_object_congruence(e1,set_upair(ctx_lift(unary(end,w[0])),context.Bvar0)));
      endsEq=topology_equal_chain(endsEq,topology_exact_under(g,set_upair_commutative(unary(end,w[0]),unary(start,w[0]))));
      absent=fol_eq_rewrite_bounded(absent,fol_predicate_congruence(logic_weaken(k,endsEq),unary(boolean.Not,set_in(ctx_lift(v),context.Bvar0))),NULL);
    }
    Symbol bad=term(boolean.And,k,set_in(v,bt[2-i]));
    Theorem inUnion=fol_eq_rewrite_bounded(logic_and_right(logic_assume(bad)),topology_guarded_argument(sets.In,logic_weaken(bad,te[2-i]),v,true),NULL);
    Theorem choices=fol_rewrite(inUnion,set_union2_membership(v,ts[other[0]],ts[other[1]])),branches[2];
    for(unsigned j=0;j<2;++j) {
      unsigned b=other[j],a=i<b?i:b,c=i<b?b:i,ix=a==0?(c==1?0:1):2;
      Symbol local=term(boolean.And,bad,set_in(v,ts[b]));
      Theorem own=logic_weaken(local,logic_and_left(im)),foreign=logic_and_right(logic_assume(local));
      Theorem meet=fol_rewrite_reverse(bool_implications_conjoin(a==i?own:foreign,a==i?foreign:own),set_intersection_membership(v,ts[a],ts[c]));
      Theorem onEnds=topology_subset_member(v,set_intersect2(ts[a],ts[c]),commonEnds,logic_weaken(local,os[ix]),meet);
      branches[j]=logic_contradiction(onEnds,logic_weaken(local,absent),boolean.False);
    }
    Theorem away=topology_negate_after_contradiction(logic_or_cases(choices,branches[0],branches[1]));
    Theorem complex=topology_subset_member(v,ins[i],require_complex_set(topology_state),logic_weaken(k,typed),logic_and_right(logic_assume(k)));
    Theorem inclusion=set_subset_intro(ins[i],out[2-i],logic_curry(fol_rewrite_reverse(bool_implications_conjoin(complex,away),topology_complement_member(v,bt[2-i]))));
    Theorem opened=topology_implication("grid-polygon-complement-open",p[2-i],grid,logic_weaken(h,polys[2-i]));
    sub[i]=topology_implication("connected-subset-component",term(boolean.Pair,m[i],ins[i]),out[2-i],bool_implications_conjoin(opened,bool_implications_conjoin(cn,bool_implications_conjoin(inclusion,logic_weaken(h,mi[i])))));
    Theorem joined=logic_and_right(fol_rewrite(side[i],topology_component_member(m[i],z,out[2-i])));
    Theorem equal=topology_implication("path-component-equal",term(boolean.Pair,z,m[i]),out[2-i],joined);
    sub[i]=fol_eq_rewrite_bounded(sub[i],topology_guarded_argument(sets.Subset,logic_eq_symmetry(equal),ins[i],true),NULL);
  }
  Symbol ids[2];Theorem bounds[2],hits[2];
  for(unsigned j=0;j<2;++j) {
    unsigned i=1-j;Symbol fa=unary(we,w[0]),fb=unary(we,w[1]),whole=unary(pe,p[0]);
    Theorem inc=arc_union_inclusion(h,fa,fb,i!=0);
    inc=fol_eq_rewrite_bounded(inc,topology_guarded_argument(sets.Subset,logic_eq_symmetry(logic_weaken(h,ee[0])),i?fb:fa,true),NULL);
    Theorem inArc;k33_arc_midpoint(p[0],w[i],grid,logic_weaken(h,polys[0]),logic_weaken(h,si[i]),logic_weaken(h,ed[i]),logic_weaken(h,length[i]),nonempty?boolean.False:boolean.True,inc,ids+j,bounds+j,&inArc);
    Symbol point=unary(require_edge_midpoint(topology_state),term(require_polygon_edge(topology_state),p[0],ids[j]));
    hits[j]=topology_subset_member(point,ins[i],term(component,z,out[j+1]),sub[i],inArc);(void)whole;
  }
  Symbol wall=set_union2(ts[0],set_union2(ts[1],ts[2])),zoutside=out[0];
  Symbol t=set_subset_witness(bt[0],wall),local=term(boolean.And,h,set_in(t,bt[0]));
  Theorem inAB=fol_eq_rewrite_bounded(logic_and_right(logic_assume(local)),topology_guarded_argument(sets.In,logic_weaken(local,te[0]),t,true),NULL);
  Theorem either=fol_rewrite(inAB,set_union2_membership(t,ts[0],ts[1])),contained[2];
  Symbol left=term(boolean.And,local,set_in(t,ts[0])),right=term(boolean.And,local,set_in(t,ts[1]));
  contained[0]=fol_rewrite_reverse(logic_or_intro(logic_and_right(logic_assume(left)),set_in(t,set_union2(ts[1],ts[2])),false),set_union2_membership(t,ts[0],set_union2(ts[1],ts[2])));
  Theorem inBC=fol_rewrite_reverse(logic_or_intro(logic_and_right(logic_assume(right)),set_in(t,ts[2]),false),set_union2_membership(t,ts[1],ts[2]));
  contained[1]=fol_rewrite_reverse(logic_or_intro(inBC,set_in(t,ts[0]),true),set_union2_membership(t,ts[0],set_union2(ts[1],ts[2])));
  Theorem cover=set_subset_intro(bt[0],wall,logic_curry(logic_or_cases(either,contained[0],contained[1])));
  Theorem anti=topology_implication("plane-complement-antitone",bt[0],wall,cover);
  Theorem zm=topology_subset_member(z,unary(comp,wall),zoutside,anti,logic_weaken(h,outsideAll));
  Theorem core=bool_implications_conjoin(bool_implications_conjoin(bounds[0],bounds[1]),bool_implications_conjoin(hits[0],hits[1]));
  core=bool_implications_conjoin(zm,core);
  core=bool_implications_conjoin(logic_weaken(h,logic_and_right(logic_and_right(geometry))),core);
  core=bool_implications_conjoin(sub[2],core);
  core=bool_implications_conjoin(logic_weaken(h,logic_and_left(logic_and_right(geometry))),core);
  core=bool_implications_conjoin(bool_implications_conjoin(logic_weaken(h,ee[0]),bool_implications_conjoin(logic_weaken(h,ee[1]),logic_weaken(h,ee[2]))),core);
  core=bool_implications_conjoin(logic_weaken(h,logic_and_left(geometry)),core);
  core=bool_implications_conjoin(bool_implications_conjoin(logic_weaken(h,polys[0]),bool_implications_conjoin(logic_weaken(h,polys[1]),logic_weaken(h,polys[2]))),core);
  Symbol families=term(boolean.Pair,unary(we,w[0]),term(boolean.Pair,unary(we,w[1]),unary(we,w[2]))),coreData=term(boolean.Pair,grid,term(boolean.Pair,term(boolean.Pair,w[2],z),term(boolean.Pair,families,term(boolean.Pair,ids[0],ids[1]))));
  Theorem rawCore=logic_from_truth(h,topology_truth("three-cycle-crosscut-obstruction",term(boolean.Pair,p[0],term(boolean.Pair,p[1],p[2])),coreData));
  Theorem clash=fol_apply_bounded(rawCore,core,NULL);
  Theorem denied=topology_negate_after_contradiction(clash);
  Theorem result=fol_exists_intro(law.y,witness,bool_implications_conjoin(cycles,denied));
  fol_operators_end(folds,24);k33_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(three_arcs_grid_separation,(void),()) {return three_arcs_grid_separation_build(false);}
PROFILE_STATIC_PROOF(nonempty_three_arcs_grid_separation,(void),()) {return three_arcs_grid_separation_build(true);}

static Theorem three_arcs_grid_connected_obstruction_build(bool nonempty) {
  const char *separation=nonempty?"nonempty-three-arcs-grid-separation":"three-arcs-grid-separation";
  const char *name=nonempty?"nonempty-three-arcs-grid-connected-obstruction":"three-arcs-grid-connected-obstruction";
  const char *deps[]={separation,"grid-polygon-complement-open","connected-subset-component"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  K33Scopes scopes;k33_scopes(&scopes);FolFold folds[4];
  Symbol connected=require_plane_connected(topology_state),open=require_plane_open(topology_state),trace=require_walk_trace(topology_state),component=require_path_component(topology_state),comp=require_plane_complement(topology_state),boundary=require_polygon_trace(topology_state);
  FolOperator ops[]={{connected,0,1},{open,0,1},{trace,0,1},{sets.Disjoint,0,-1}};fol_operators_begin(folds,4,ops);
  ThmBody law=k33_statement(name);Symbol g=law.x,grid=unary(boolean.P0,Y),data=unary(boolean.P1,Y),z=unary(boolean.P0,data),rest=unary(boolean.P1,data),marks=unary(boolean.P0,rest),sets=unary(boolean.P1,rest);
  Symbol w[]={boolean.P0,unary(boolean.P0,boolean.P1),unary(boolean.P1,boolean.P1)},m[]={unary(boolean.P0,marks),unary(boolean.P0,unary(boolean.P1,marks)),unary(boolean.P1,unary(boolean.P1,marks))},s[]={unary(boolean.P0,sets),unary(boolean.P0,unary(boolean.P1,sets)),unary(boolean.P1,unary(boolean.P1,sets))};
  Theorem given=logic_assume(g),links=logic_and_right(given),link[]={logic_and_left(links),logic_and_left(logic_and_right(links)),logic_and_right(logic_and_right(links))};
  Theorem sep=topology_implication(separation,X,term(boolean.Pair,grid,term(boolean.Pair,z,marks)),logic_and_left(given));
  Theorem facts=fol_exists_eliminate(sep),cycles=logic_and_left(facts),denied=logic_and_right(facts),cs[]={logic_and_left(cycles),logic_and_left(logic_and_right(cycles)),logic_and_right(logic_and_right(cycles))},sides[3];
  for(unsigned i=0;i<3;++i) {
    unsigned u=i==0?1:0,v=i==2?1:2;Theorem polygon=logic_and_left(cs[2-i]),te=logic_and_left(logic_and_right(cs[2-i]));
    Symbol p=topology_application(get_thm(polygon)->y,require_grid_polygon(topology_state)).x,bt=unary(boundary,p),outside=unary(comp,bt),unionTrace=set_union2(unary(trace,w[u]),unary(trace,w[v]));
    Theorem cn=logic_and_left(link[i]),tail=logic_and_right(link[i]),members=logic_and_left(tail),apart=logic_and_right(tail);
    Theorem typed=logic_and_left(fol_rewrite(cn,topology_opened(connected,s[i],s[i])));
    Symbol a=set_subset_witness(s[i],outside),h=term(boolean.And,g,set_in(a,s[i]));
    Theorem hit=logic_and_right(logic_assume(h)),complex=topology_subset_member(a,s[i],require_complex_set(topology_state),logic_weaken(h,typed),hit);
    Theorem absent=set_disjoint_member(s[i],unionTrace,a,fol_align_conclusion_bounded(logic_weaken(h,apart),set_disjoint(s[i],unionTrace),NULL),hit);
    absent=fol_eq_rewrite_bounded(absent,fol_predicate_congruence(logic_eq_symmetry(logic_weaken(h,te)),unary(boolean.Not,set_in(ctx_lift(a),context.Bvar0))),NULL);
    Theorem sub=set_subset_intro(s[i],outside,logic_curry(fol_rewrite_reverse(bool_implications_conjoin(complex,absent),topology_complement_member(a,bt))));
    Theorem opened=topology_implication("grid-polygon-complement-open",p,grid,polygon);
    Theorem onSide=topology_implication("connected-subset-component",term(boolean.Pair,z,s[i]),outside,bool_implications_conjoin(opened,bool_implications_conjoin(cn,bool_implications_conjoin(sub,logic_and_left(members)))));
    sides[i]=topology_subset_member(m[i],s[i],term(component,z,outside),onSide,logic_and_right(members));
  }
  Theorem yes=bool_implications_conjoin(sides[0],bool_implications_conjoin(sides[1],sides[2]));
  denied=fol_align_conclusion_bounded(denied,unary(boolean.Not,get_thm(yes)->y),NULL);
  Theorem result=logic_contradiction(yes,denied,boolean.False);
  fol_operators_end(folds,4);k33_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(three_arcs_grid_connected_obstruction,(void),()) {return three_arcs_grid_connected_obstruction_build(false);}
PROFILE_STATIC_PROOF(nonempty_three_arcs_grid_connected_obstruction,(void),()) {return three_arcs_grid_connected_obstruction_build(true);}
PROFILE_STATIC_PROOF(simple_grid_prefix_vertex,(void),()) {
  const char *deps[]={"vertex-simple-injective","grid-edge-vertex-endpoint"};for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *sd[]={"nat-successor","nat-member","ordinal-subset-order","successor-membership","transitive-successor-subset","nat-zero"};for(unsigned i=0;i<6;++i)require_set_theory_theorem(topology_state,set_theory_challenge(sd[i]));
  K33Scopes scopes;k33_scopes(&scopes);FolFold folds[12];Symbol simple=require_vertex_simple_walk(topology_state),valid=require_rectilinear_walk(topology_state),edges=require_walk_edges(topology_state),edge=require_grid_edge(topology_state),apply=require_graph_apply(topology_state),trace=require_walk_trace(topology_state),succ=require_successor(topology_state),next=require_natural_successor(topology_state),nat=require_natural(topology_state),vertex=require_grid_vertex(topology_state),to=require_to_nat(topology_state),axis=require_axis_trace(topology_state);
  FolOperator ops[]={{simple,0,1},{valid,0,1},{edges,2,-1},{edge,0,-1},{apply,0,-1},{trace,0,1},{succ,0,1},{next,0,1},{nat,0,1},{vertex,0,-1},{to,0,1},{axis,0,-1}};fol_operators_begin(folds,12,ops);
  ThmBody law=k33_statement("simple-grid-prefix-vertex"),imp=topology_application(law.y,boolean.Impl);Symbol g=law.x,h=term(boolean.And,g,imp.x),w=boolean.P0,grid=boolean.P1,j=unary(boolean.P0,Y),k=unary(boolean.P1,Y),n=topology_walk_count(w),f=(w),p=term(apply,f,k),domain=unary(succ,n),prefixDomain=unary(succ,j);
  Theorem given=logic_weaken(h,logic_assume(g)),simp=logic_and_left(given),tail=logic_and_right(given),edgeFacts=logic_and_left(tail);tail=logic_and_right(tail);Theorem bounds=logic_and_left(tail),isVertex=logic_and_right(tail),jb=logic_and_left(bounds),kb=logic_and_right(bounds);
  Theorem va=logic_and_left(fol_rewrite(simp,topology_opened(simple,w,w))),nn=logic_and_left(fol_rewrite(va,topology_walk_structure(w)));
  Theorem ns=topology_walk_set_apply("nat-successor",n,n,nn),nj=topology_walk_set_apply("nat-member",domain,j,bool_implications_conjoin(ns,jb));
  Theorem oj=logic_and_left(fol_rewrite(nj,topology_opened(nat,j,j))),on=logic_and_left(fol_rewrite(nn,topology_opened(nat,n,n)));
  Theorem cases=fol_rewrite(jb,topology_exact_truth(topology_walk_set_truth("successor-membership",n,j)));
  Theorem order=topology_walk_set_apply("ordinal-subset-order",j,n,bool_implications_conjoin(oj,on));
  Theorem included=fol_eq_rewrite_bounded(cases,logic_eq_symmetry(order),NULL);
  Theorem closedLaw=topology_walk_set_apply("transitive-successor-subset",j,domain,k33_natural_transitive(domain,ns));
  Theorem closedInclusion=fol_eq_rewrite_bounded(jb,logic_eq_symmetry(closedLaw),NULL);
  Theorem firstBound=topology_natural_zero_successor(j,nj);
  Theorem zeroBound=topology_subset_member(boolean.False,prefixDomain,domain,closedInclusion,firstBound);
  Theorem def=topology_prefix_trace_open(j,f);ThmBody sum=topology_application(get_thm(def)->f,sets.Union2),iu=topology_application(sum.y,sets.Iunion);
  Theorem member=fol_rewrite(logic_and_right(logic_assume(h)),proof_congruence(sets.In,proof_refl(p),def));
  Theorem choices=fol_rewrite(member,set_union2_membership(p,sum.x,sum.y));Symbol l=term(boolean.And,h,set_in(p,sum.x)),r=term(boolean.And,h,set_in(p,sum.y));
  Theorem value=fol_rewrite(logic_and_right(logic_assume(l)),set_singleton_membership(p,term(apply,f,boolean.False)));
  Theorem inject=topology_implication("vertex-simple-injective",w,term(boolean.Pair,k,boolean.False),bool_implications_conjoin(logic_weaken(l,simp),bool_implications_conjoin(logic_weaken(l,kb),logic_weaken(l,zeroBound))));
  Theorem equal=fol_apply_bounded(inject,value,NULL);
  Theorem left=fol_eq_rewrite_bounded(logic_weaken(l,firstBound),topology_guarded_argument(sets.In,logic_eq_symmetry(equal),prefixDomain,false),NULL);
  Theorem ex=fol_rewrite(logic_and_right(logic_assume(r)),set_iunion_membership(p,iu.x,iu.y));Symbol i=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex),ij=logic_and_left(at);
  ij=fol_eq_rewrite_bounded(ij,topology_guarded_argument(sets.In,topology_walk_fixed_natural(j,logic_weaken(r,nj)),i,true),NULL);
  Theorem inN=topology_subset_member(i,j,n,logic_weaken(r,included),ij),ni=topology_walk_set_apply("nat-member",j,i,bool_implications_conjoin(logic_weaken(r,nj),ij));
  Symbol predicate=term(edge,context.Bvar0,ctx_lift(grid)),niSym=unary(next,i),points[]={term(apply,f,i),term(apply,f,niSym)};
  Theorem all=fol_rewrite(logic_weaken(r,edgeFacts),topology_opened(edges,w,predicate));
  Theorem isEdge=fol_apply_bounded(fol_all_eliminate(all,i),inN,NULL);
  Theorem hit=fol_align_conclusion_bounded(logic_and_right(at),set_in(p,term(axis,points[0],points[1])),NULL);
  Theorem endpoints=topology_implication("grid-edge-vertex-endpoint",term(boolean.Pair,term(boolean.Pair,points[0],points[1]),p),grid,bool_implications_conjoin(isEdge,bool_implications_conjoin(logic_weaken(r,isVertex),hit)));
  Theorem nextBound=topology_walk_next_member(j,i,logic_weaken(r,nj),ij);
  nextBound=fol_eq_rewrite_bounded(nextBound,topology_guarded_argument(sets.In,topology_walk_next_as_successor(j,logic_weaken(r,nj)),niSym,true),NULL);
  Theorem oldBound=topology_walk_successor_member(j,i,logic_weaken(r,nj),logic_or_intro(ij,eq_value(i,j),false));
  oldBound=fol_eq_rewrite_bounded(oldBound,topology_guarded_argument(sets.In,topology_walk_next_as_successor(j,logic_weaken(r,nj)),i,true),NULL);
  Theorem localBound[]={oldBound,nextBound},answers[2];Symbol ids[]={i,niSym};
  for(unsigned b=0;b<2;++b) {
    Symbol t=term(boolean.And,r,eq_value(p,points[b]));
    Theorem global=topology_subset_member(ids[b],prefixDomain,domain,logic_weaken(t,closedInclusion),logic_weaken(t,localBound[b]));
    Theorem rule=topology_implication("vertex-simple-injective",w,term(boolean.Pair,k,ids[b]),bool_implications_conjoin(logic_weaken(t,simp),bool_implications_conjoin(logic_weaken(t,kb),global)));
    Theorem eq=fol_apply_bounded(rule,logic_and_right(logic_assume(t)),NULL);
    answers[b]=fol_eq_rewrite_bounded(logic_weaken(t,localBound[b]),topology_guarded_argument(sets.In,logic_eq_symmetry(eq),prefixDomain,false),NULL);
  }
  Theorem result=logic_curry(logic_or_cases(choices,left,logic_or_cases(endpoints,answers[0],answers[1])));
  (void)ni;fol_operators_end(folds,12);k33_end(&scopes);return result;
}
#include "k33-boundary.inc"
#include "k33-adapter.inc"
#include "cycle-cuts.inc"
TopologyDerivation topology_k33_derivation(const char *name) {
  if(!strcmp(name,"grid-polygon-cut-arms"))return grid_polygon_cut_arms;
  if(!strcmp(name,"grid-polygon-cut-vertices"))return grid_polygon_cut_vertices;
  if(!strcmp(name,"grid-walk-avoiding"))return grid_walk_avoiding;
  if(!strcmp(name,"grid-polygon-avoiding-indices"))return grid_polygon_avoiding_indices;
  if(!strcmp(name,"grid-polygon-avoiding-vertex"))return grid_polygon_avoiding_vertex;
  if(!strcmp(name,"grid-k33-three-arcs"))return grid_k33_three_arcs;
  if(!strcmp(name,"prefix-trace-monotone"))return prefix_trace_monotone;
  if(!strcmp(name,"slice-walk-trace-formula"))return slice_walk_trace_formula;
  if(!strcmp(name,"simple-grid-prefix-slice-intersection"))return simple_grid_prefix_slice_intersection;
  if(!strcmp(name,"walk-prefix-vertex"))return walk_prefix_vertex;
  if(!strcmp(name,"slice-walk-prefix-containment"))return slice_walk_prefix_containment;
  if(!strcmp(name,"simple-grid-slice-vertex"))return simple_grid_slice_vertex;
  if(!strcmp(name,"one-edge-grid-walk"))return one_edge_grid_walk;
  if(!strcmp(name,"simple-grid-prefix-vertex"))return simple_grid_prefix_vertex;
  if(!strcmp(name,"nonempty-three-arcs-grid-connected-obstruction"))return nonempty_three_arcs_grid_connected_obstruction;
  if(!strcmp(name,"three-arcs-grid-connected-obstruction"))return three_arcs_grid_connected_obstruction;
  if(!strcmp(name,"nonempty-three-arcs-grid-separation"))return nonempty_three_arcs_grid_separation;
  if(!strcmp(name,"three-arcs-grid-separation"))return three_arcs_grid_separation;
  if(!strcmp(name,"nonempty-three-arcs-grid-separators"))return nonempty_three_arcs_grid_separators;
  if(!strcmp(name,"three-arcs-grid-separators"))return three_arcs_grid_separators;
  if(!strcmp(name,"nonempty-three-arcs-grid-polygons"))return nonempty_three_arcs_grid_polygons;
  if(!strcmp(name,"three-arcs-grid-polygons"))return three_arcs_grid_polygons;
  if(!strcmp(name,"three-cycle-crosscut-obstruction"))return three_cycle_crosscut_obstruction;
  if(!strcmp(name,"grid-k33-crossing-reduction"))return grid_k33_crossing_reduction;
  if(!strcmp(name,"grid-k33-obstruction"))return grid_k33_obstruction;
  if(!strcmp(name,"three-crosscuts-share-side"))return three_crosscuts_share_side;
  return NULL;
}
