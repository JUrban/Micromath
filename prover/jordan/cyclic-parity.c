#include "prover/topology/internal.h"
#include "definitions/jordan/chain.h"
#include "definitions/jordan/edge-sets.h"

/* Cyclic cancellation uses the same indices as polygonEdgeC: ordinary edges
 * below n and a separately stored closing edge at n. */
typedef struct { FolFold uniform[12],named[16],graph; } CyclicScopes;
static void cyclic_scopes(CyclicScopes *s) {
  topology_uniform_scopes(s->uniform);
  Symbol ops[]={require_ray_endpoint_change(topology_state),require_polygon_endpoint_values(topology_state),require_polygon_edge(topology_state),require_natural_successor(topology_state),require_to_nat(topology_state),require_natural(topology_state),require_successor(topology_state),require_sequence_changes(topology_state),require_cycle_changes(topology_state),require_set_parity(topology_state),require_xor(topology_state),require_polygon_crossings(topology_state),require_symmetric_difference(topology_state),require_polygon_trace(topology_state),require_grid_edge(topology_state),require_axis_aligned(topology_state)};
  for(unsigned k=0;k<16;++k){proof_recipes_add_constructor(ops[k]);fol_fold_begin(s->named+k,ops[k]);}
  fol_fold_binder_begin(&s->graph,require_function_graph(topology_state),2);
}
static void cyclic_end(CyclicScopes *s) {
  fol_fold_end(&s->graph);for(int k=15;k>=0;--k)fol_fold_end(s->named+k);topology_uniform_end(s->uniform);
}
static Theorem ray_endpoint_change_rounded(void) {
  FolFold folds[12];topology_uniform_scopes(folds);
  Symbol p=term(require_ray_endpoint_change(topology_state),X,Y);
  Theorem result=topology_chain(ite_round_definition(p),proof_symm(logic_proposition(p)));
  topology_uniform_end(folds);return eq_introduce(result);
}
static Theorem polygon_endpoint_value(void) {
  (void)fun_graph_value(topology_state,X,Y,X);
  CyclicScopes scopes;cyclic_scopes(&scopes);
  Symbol w=boolean.P0,move=boolean.P1,values=require_polygon_endpoint_values(topology_state),apply=require_graph_apply(topology_state),g=set_in(Y,unary(require_natural_successor(topology_state),topology_walk_count(w)));
  Theorem def=topology_opened(values,w,move);ThmBody graph=topology_application(get_thm(def)->f,require_function_graph(topology_state));
  Theorem result=bool_implication_transitive(topology_matched(logic_assume(g),set_in(Y,graph.x)),fun_graph_value(topology_state,graph.x,graph.y,Y));
  result=topology_equal_chain(result,topology_exact_under(g,fol_value(Y,graph.y)));
  Theorem opening=topology_chain(proof_congruence(apply,def,proof_refl(Y)),topology_opened(apply,get_thm(def)->f,Y));
  result=topology_equal_chain(topology_exact_under(g,opening),result);
  cyclic_end(&scopes);return result;
}
static Symbol endpoint_value(Symbol w,Symbol move,Symbol k) {
  return unary(conditional.RoundBool,term(require_graph_apply(topology_state),term(require_polygon_endpoint_values(topology_state),w,move),k));
}
static Symbol endpoint_delta(Symbol w,Symbol move,Symbol k) {
  return term(require_ray_endpoint_change(topology_state),term(require_graph_apply(topology_state),w,k),move);
}
static Theorem endpoint_value_at(Symbol w,Symbol move,Symbol k,Theorem member) {
  Symbol g=get_thm(member)->x;
  Theorem value=topology_implication("polygon-endpoint-value",term(boolean.Pair,w,move),k,member);
  value=logic_eq_congruence(conditional.RoundBool,value,value);
  /* RoundBool is unary: use diagonal congruence, not its unused argument. */
  Symbol delta=endpoint_delta(w,move,k),raw=term(require_graph_apply(topology_state),term(require_polygon_endpoint_values(topology_state),w,move),k);
  value=topology_matched(value,eq_value(unary(conditional.RoundBool,raw),unary(conditional.RoundBool,delta)));
  Theorem rounded=logic_from_truth(g,topology_truth("ray-endpoint-change-rounded",term(require_graph_apply(topology_state),w,k),move));
  return topology_equal_chain(value,rounded);
}
static Theorem endpoint_pair_delta(Theorem edge,Symbol move) {
  Symbol delta=require_ray_endpoint_change(topology_state),xor=require_xor(topology_state);
  return fol_object_congruence(edge,term(xor,term(delta,unary(boolean.P0,context.Bvar0),ctx_lift(move)),term(delta,unary(boolean.P1,context.Bvar0),ctx_lift(move))));
}
static Theorem polygon_endpoint_step(void) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-endpoint-value"));require_topology_theorem(topology_state,jordan_challenge("ray-endpoint-change-rounded"));require_topology_theorem(topology_state,jordan_challenge("polygon-edge-step"));
  CyclicScopes scopes;cyclic_scopes(&scopes);
  Symbol n=topology_walk_count(X),move=unary(boolean.P0,Y),k=unary(boolean.P1,Y),nat=unary(require_natural(topology_state),n),g=term(boolean.And,nat,set_in(k,n)),next=require_natural_successor(topology_state),nk=unary(next,k);
  Theorem given=logic_assume(g),number=logic_and_left(given),member=logic_and_right(given),fixed=topology_walk_fixed_natural(n,number);
  Theorem old=logic_eq_rewrite(member,topology_guarded_argument(sets.In,logic_eq_symmetry(fixed),k,true));
  Theorem edge=topology_implication("polygon-edge-step",X,k,old),change=endpoint_pair_delta(edge,move);
  Theorem bounds[2];bounds[0]=topology_walk_successor_member(n,k,number,logic_or_intro(member,eq_value(k,n),false));bounds[1]=topology_walk_next_member(n,k,number,member);
  Theorem a=endpoint_value_at(X,move,k,bounds[0]),b=endpoint_value_at(X,move,nk,bounds[1]);
  Theorem values=logic_eq_congruence(require_xor(topology_state),a,b);
  Theorem result=topology_equal_chain(change,logic_eq_symmetry(values));cyclic_end(&scopes);return result;
}
static Theorem polygon_endpoint_close(void) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-endpoint-value"));require_topology_theorem(topology_state,jordan_challenge("ray-endpoint-change-rounded"));require_topology_theorem(topology_state,jordan_challenge("polygon-edge-close"));
  CyclicScopes scopes;cyclic_scopes(&scopes);
  Symbol n=topology_walk_count(X),g=unary(require_natural(topology_state),n),next=unary(require_natural_successor(topology_state),n),edge=require_polygon_edge(topology_state),delta=require_ray_endpoint_change(topology_state),xor=require_xor(topology_state),apply=require_graph_apply(topology_state);
  Theorem number=logic_assume(g),fixed=topology_walk_fixed_natural(n,number);
  Theorem e=topology_guarded_argument(edge,logic_eq_symmetry(fixed),X,true);e=topology_equal_chain(e,logic_from_truth(g,topology_truth("polygon-edge-close",X,Y)));
  Theorem change=endpoint_pair_delta(e,Y),first=topology_opened(require_walk_start(topology_state),X,X),last=topology_polygon_last_value(number);
  first=topology_chain(first,fol_equal(get_thm(first)->f,term(apply,X,boolean.False)));
  Theorem a=topology_guarded_argument(delta,last,Y,false),b=topology_exact_under(g,proof_congruence(delta,first,proof_refl(Y)));change=topology_equal_chain(change,logic_eq_congruence(xor,a,b));
  Theorem bounds[2]={topology_natural_zero_successor(n,number),topology_ordinal_self_successor_member(n,g)};
  Symbol ids[]={boolean.False,n};Theorem values[2];
  for(unsigned k=0;k<2;++k){bounds[k]=logic_eq_rewrite(bounds[k],topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(n,number)),ids[k],true));values[k]=endpoint_value_at(X,Y,ids[k],topology_matched(bounds[k],set_in(ids[k],next)));}
  change=topology_equal_chain(change,logic_eq_symmetry(logic_eq_congruence(xor,values[1],values[0])));
  Symbol atoms[]={endpoint_value(X,Y,n),endpoint_value(X,Y,boolean.False)};
  change=topology_equal_chain(change,topology_exact_under(g,boolean_equation(term(xor,atoms[0],atoms[1]),term(xor,atoms[1],atoms[0]),2,atoms)));
  cyclic_end(&scopes);return change;
}

/* The geometric input, factored independently of open/closing index cases. */
PROFILE_STATIC_PROOF(polygon_change_at, (Symbol grid,Symbol move,Symbol k,Theorem polygon,Theorem movement,Theorem disjoint,Theorem bound), (grid,move,k,polygon,movement,disjoint,bound)) {
  Symbol indexed=require_polygon_edge(topology_state),e=term(indexed,X,k),trace=require_axis_trace(topology_state),a=unary(boolean.P0,move),b=unary(boolean.P1,move),edgeTrace=term(trace,unary(boolean.P0,e),unary(boolean.P1,e)),boundary=unary(require_polygon_trace(topology_state),X),segment=term(trace,a,b);
  Theorem edges=topology_implication("grid-polygon-indexed-edges",X,grid,polygon),edge=fol_all_eliminate(edges,k);
  edge=logic_apply(edge,topology_matched(bound,topology_application(get_thm(edge)->y,boolean.Impl).x));
  Theorem aligned=topology_implication("grid-edge-aligned",e,grid,edge);
  Theorem included=topology_implication("polygon-edge-trace-contained",X,k,bound);
  included=topology_matched(included,set_subset(edgeTrace,boundary));
  disjoint=logic_rewrite(topology_matched(disjoint,set_disjoint(boundary,segment)),set_disjoint_symmetric(boundary,segment));
  Theorem restriction=set_disjoint_subset(segment,boundary,edgeTrace),apart=bool_implication_transitive(topology_matched(bool_implications_conjoin(disjoint,included),get_thm(restriction)->x),restriction);
  apart=logic_rewrite(apart,set_disjoint_symmetric(segment,edgeTrace));
  return topology_implication("ray-crossing-endpoint-change",e,move,bool_implications_conjoin(aligned,bool_implications_conjoin(movement,apart)));
}
PROFILE_STATIC_PROOF(cyclic_difference_member, (Symbol k,Symbol a,Symbol b), (k,a,b)) {
  Symbol cross=require_ray_crossing(topology_state),edge=term(require_polygon_edge(topology_state),X,k),ca=term(require_polygon_crossings(topology_state),X,a),cb=term(require_polygon_crossings(topology_state),X,b),xor=require_xor(topology_state),domain=unary(require_natural_successor(topology_state),topology_walk_count(X));
  Theorem shape=topology_exact_truth(topology_cardinal_truth("symmetric-difference-membership",term(boolean.Pair,ca,cb),k));
  Theorem ma=topology_exact_truth(topology_truth("polygon-crossings-membership",X,term(boolean.Pair,k,a))),mb=topology_exact_truth(topology_truth("polygon-crossings-membership",X,term(boolean.Pair,k,b)));
  shape=topology_chain(shape,proof_congruence(xor,ma,mb));Symbol atoms[]={set_in(k,domain),term(cross,edge,a),term(cross,edge,b)},left=term(xor,term(boolean.And,atoms[0],atoms[1]),term(boolean.And,atoms[0],atoms[2])),right=term(boolean.And,atoms[0],term(xor,atoms[1],atoms[2]));
  return topology_chain(topology_chain(shape,fol_equal(get_thm(shape)->f,left)),boolean_equation(left,right,3,atoms));
}
PROFILE_STATIC_PROOF(cyclic_changes_member, (Symbol k,Symbol f), (k,f)) {
  Symbol n=topology_walk_count(X),seq=require_sequence_changes(topology_state),xor=require_xor(topology_state),close=term(xor,unary(conditional.RoundBool,term(require_graph_apply(topology_state),f,boolean.False)),unary(conditional.RoundBool,term(require_graph_apply(topology_state),f,n)));
  Theorem shape=topology_exact_truth(topology_cardinal_truth("cycle-changes-membership",term(boolean.Pair,n,f),k));
  Symbol closing=term(boolean.And,eq_value(k,n),close),old=set_in(k,term(seq,n,f));
  shape=topology_chain(shape,fol_equal(get_thm(shape)->f,term(boolean.Or,old,closing)));
  Theorem prefix=topology_exact_truth(topology_cardinal_truth("sequence-changes-membership",term(boolean.Pair,n,f),k));
  return topology_chain(shape,proof_congruence(boolean.Or,prefix,proof_refl(closing)));
}
PROFILE_STATIC_PROOF(polygon_crossings_cycle, (void), ()) {
  const char *deps[]={"polygon-endpoint-step","polygon-endpoint-close","polygon-edge-trace-contained","grid-polygon-indexed-edges","grid-edge-aligned","ray-crossing-endpoint-change","polygon-crossings-membership"};
  for(unsigned k=0;k<7;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  const char *cards[]={"cycle-changes-membership","sequence-changes-membership","symmetric-difference-membership"};for(unsigned k=0;k<3;++k)require_cardinal_theorem(topology_state,cardinal_challenge(cards[k]));
  CyclicScopes scopes;cyclic_scopes(&scopes);
  Symbol grid=unary(boolean.P0,Y),move=unary(boolean.P1,Y),a=unary(boolean.P0,move),b=unary(boolean.P1,move),n=topology_walk_count(X),domain=unary(require_natural_successor(topology_state),n),values=term(require_polygon_endpoint_values(topology_state),X,move),ca=term(require_polygon_crossings(topology_state),X,a),cb=term(require_polygon_crossings(topology_state),X,b),difference=term(require_symmetric_difference(topology_state),ca,cb),cycle=term(require_cycle_changes(topology_state),n,values),setsAt[]={difference,cycle};
  Symbol challenge=definition_require(topology_state,&jordan_challenge("polygon-crossings-cycle")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),polygon=logic_and_left(given),motion=logic_and_right(given),movement=logic_and_left(motion),disjoint=logic_and_right(motion),parts=logic_rewrite(polygon,topology_opened(require_grid_polygon(topology_state),X,grid)),number=topology_polygon_natural(logic_and_left(parts)),subsets[2];
  for(unsigned side=0;side<2;++side){
    Symbol k=set_subset_witness(setsAt[side],setsAt[1-side]),h=term(boolean.And,g,set_in(k,setsAt[side]));
    Theorem shapes[]={cyclic_difference_member(k,a,b),cyclic_changes_member(k,values)},source=logic_rewrite(topology_matched(logic_and_right(logic_assume(h)),get_thm(shapes[side])->out),shapes[side]),cases;
    if(!side){
      Theorem bound=logic_and_left(source),asSucc=topology_walk_next_as_successor(n,logic_weaken(h,number));bound=logic_eq_rewrite(bound,topology_guarded_argument(sets.In,asSucc,k,true));
      cases=logic_rewrite(bound,topology_exact_truth(topology_walk_set_truth("successor-membership",n,k)));
    }else cases=source;
    ThmBody alternatives=topology_application(get_thm(cases)->y,boolean.Or);Symbol choices[]={alternatives.x,alternatives.y};Theorem branches[2];
    for(unsigned closing=0;closing<2;++closing){
      Symbol local=term(boolean.And,h,choices[closing]);Theorem choice=logic_and_right(logic_assume(local)),index=side?logic_and_left(choice):choice,nn=logic_weaken(local,number),condition=side?logic_and_right(choice):logic_weaken(local,logic_and_right(source));
      if(side&&!closing)index=logic_eq_rewrite(index,topology_guarded_argument(sets.In,topology_walk_fixed_natural(n,nn),k,true));
      Theorem either=logic_or_intro(index,closing?set_in(k,n):eq_value(k,n),closing!=0),bound=topology_walk_successor_member(n,k,nn,either);
      Theorem changed=polygon_change_at(grid,move,k,logic_weaken(local,polygon),logic_weaken(local,movement),logic_weaken(local,disjoint),topology_matched(bound,set_in(k,domain))),endpoint;
      if(!closing)endpoint=topology_implication("polygon-endpoint-step",X,term(boolean.Pair,move,k),bool_implications_conjoin(nn,index));
      else {
        Theorem edge=topology_guarded_argument(require_polygon_edge(topology_state),index,X,true);
        endpoint=topology_equal_chain(endpoint_pair_delta(edge,move),topology_implication("polygon-endpoint-close",X,move,nn));
      }
      changed=topology_equal_chain(changed,endpoint);
      if(side){
        Theorem ray=logic_eq_rewrite(topology_matched(condition,topology_application(get_thm(changed)->y,equality_axioms.Eq).y),logic_eq_symmetry(changed));
        branches[closing]=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(bound,ray),get_thm(shapes[0])->f),shapes[0]);
      }else{
        Theorem delta=logic_eq_rewrite(topology_matched(condition,topology_application(get_thm(changed)->y,equality_axioms.Eq).x),changed);
        if(!closing)index=logic_eq_rewrite(index,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_fixed_natural(n,nn)),k,true));
        Theorem pair=bool_implications_conjoin(index,delta);ThmBody target=topology_application(get_thm(shapes[1])->f,boolean.Or);
        pair=topology_matched(pair,closing?target.y:target.x);Theorem member=logic_or_intro(pair,closing?target.x:target.y,closing!=0);
        branches[closing]=logic_rewrite_reverse(member,shapes[1]);
      }
    }
    Theorem member=logic_or_cases(cases,branches[0],branches[1]);subsets[side]=set_subset_intro(setsAt[side],setsAt[1-side],logic_curry(topology_matched(member,set_in(k,setsAt[1-side]))));
  }
  Theorem result=logic_rewrite(bool_implications_conjoin(subsets[0],subsets[1]),set_extensionality(difference,cycle));cyclic_end(&scopes);return result;
}

PROFILE_STATIC_PROOF(polygon_parity_upward_move, (void), ()) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-crossings-cycle"));require_topology_theorem(topology_state,jordan_challenge("polygon-crossings-finite"));require_cardinal_theorem(topology_state,cardinal_challenge("cycle-changes-parity"));require_cardinal_theorem(topology_state,cardinal_challenge("finite-parity-equality"));
  CyclicScopes scopes;cyclic_scopes(&scopes);
  Symbol grid=unary(boolean.P0,Y),move=unary(boolean.P1,Y),a=unary(boolean.P0,move),b=unary(boolean.P1,move),sp=require_set_parity(topology_state),parity=require_polygon_parity(topology_state),values=term(require_polygon_endpoint_values(topology_state),X,move),ca=term(require_polygon_crossings(topology_state),X,a),cb=term(require_polygon_crossings(topology_state),X,b),challenge=definition_require(topology_state,&jordan_challenge("polygon-parity-upward-move")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),changed=topology_implication("polygon-crossings-cycle",X,Y,given),transport=fol_object_congruence(changed,unary(sp,context.Bvar0)),parts=logic_rewrite(logic_and_left(given),topology_opened(require_grid_polygon(topology_state),X,grid)),number=topology_polygon_natural(logic_and_left(parts));
  Theorem rule=topology_cardinal_truth("cycle-changes-parity",topology_walk_count(X),values);ThmBody law=topology_application(get_thm(rule)->f,boolean.Impl);
  Theorem even=logic_apply(logic_from_truth(g,rule),topology_matched(number,law.x));even=topology_equal_chain(transport,even);
  Theorem negative=logic_eq_congruence(boolean.Not,even,even);negative=topology_equal_chain(negative,topology_exact_under(g,bool_evaluate(unary(boolean.Not,boolean.False))));
  Theorem no=logic_eq_rewrite(logic_from_truth(g,proof_refl(boolean.True)),logic_eq_symmetry(negative));
  Theorem finite=bool_implications_conjoin(logic_from_truth(g,topology_truth("polygon-crossings-finite",X,a)),logic_from_truth(g,topology_truth("polygon-crossings-finite",X,b)));
  rule=topology_cardinal_truth("finite-parity-equality",ca,cb);law=topology_application(get_thm(rule)->f,boolean.Impl);
  Theorem criterion=logic_apply(logic_from_truth(g,rule),topology_matched(finite,law.x)),same=logic_eq_rewrite(topology_matched(no,topology_application(get_thm(criterion)->y,equality_axioms.Eq).y),logic_eq_symmetry(criterion));
  Theorem left=topology_opened(parity,X,a),right=topology_opened(parity,X,b);ThmBody sides=topology_application(get_thm(same)->y,equality_axioms.Eq);left=topology_chain(left,fol_equal(get_thm(left)->f,sides.x));right=topology_chain(right,fol_equal(get_thm(right)->f,sides.y));
  Theorem result=topology_equal_chain(topology_exact_under(g,left),topology_equal_chain(same,topology_exact_under(g,proof_symm(right))));cyclic_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(polygon_parity_vertical_move, (void), ()) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-parity-upward-move"));require_topology_theorem(topology_state,jordan_challenge("axis-trace-symmetric"));require_real_theorem(topology_state,real_challenge("real-le-linear"));
  CyclicScopes scopes;cyclic_scopes(&scopes);
  Symbol grid=unary(boolean.P0,Y),move=unary(boolean.P1,Y),a=unary(boolean.P0,move),b=unary(boolean.P1,move),im=require_complex_imag_part(topology_state),boundary=unary(require_polygon_trace(topology_state),X),challenge=definition_require(topology_state,&jordan_challenge("polygon-parity-vertical-move")->recipe),g=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(g),polygon=logic_and_left(given),rest=logic_and_right(given),same=logic_and_left(rest),apart=logic_and_right(rest),cases=logic_from_truth(g,real_truth(topology_state,"real-le-linear",unary(im,a),unary(im,b))),branches[2];ThmBody choices=topology_application(get_thm(cases)->y,boolean.Or);Symbol conditions[]={choices.x,choices.y};
  for(unsigned k=0;k<2;++k){
    Symbol h=term(boolean.And,g,conditions[k]);Theorem vertical=logic_weaken(h,same),disjoint=logic_weaken(h,apart);Symbol params=Y;
    if(k){
      Theorem aligned=logic_or_intro(vertical,eq_value(unary(im,a),unary(im,b)),false);aligned=logic_rewrite_reverse(topology_matched(aligned,get_thm(topology_opened(require_axis_aligned(topology_state),a,b))->f),topology_opened(require_axis_aligned(topology_state),a,b));
      Theorem reversed=topology_implication("axis-trace-symmetric",a,b,aligned),change=topology_guarded_argument(sets.Disjoint,reversed,boundary,true);
      disjoint=logic_eq_rewrite(topology_matched(disjoint,topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);vertical=logic_eq_symmetry(vertical);params=term(boolean.Pair,grid,term(boolean.Pair,b,a));
    }
    Theorem motion=bool_implications_conjoin(bool_implications_conjoin(vertical,logic_and_right(logic_assume(h))),disjoint),premise=bool_implications_conjoin(logic_weaken(h,polygon),motion);
    branches[k]=topology_implication("polygon-parity-upward-move",X,params,premise);if(k)branches[k]=logic_eq_symmetry(branches[k]);
  }
  Symbol target=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).y;
  Theorem result=logic_or_cases(cases,topology_matched(branches[0],target),topology_matched(branches[1],target));cyclic_end(&scopes);return result;
}

#include "cut-parity.inc"

TopologyDerivation topology_cyclic_parity_derivation(const char *name) {
  if(!strcmp(name,"grid-cycle-single-cut-impossible"))return grid_cycle_single_cut_impossible;
  if(!strcmp(name,"polygon-cut-parity"))return polygon_cut_parity;
  if(!strcmp(name,"polygon-crossings-cycle"))return polygon_crossings_cycle;
  if(!strcmp(name,"polygon-parity-upward-move"))return polygon_parity_upward_move;
  if(!strcmp(name,"polygon-parity-vertical-move"))return polygon_parity_vertical_move;
  if(!strcmp(name,"ray-endpoint-change-rounded"))return ray_endpoint_change_rounded;
  if(!strcmp(name,"polygon-endpoint-value"))return polygon_endpoint_value;
  if(!strcmp(name,"polygon-endpoint-step"))return polygon_endpoint_step;
  if(!strcmp(name,"polygon-endpoint-close"))return polygon_endpoint_close;
  return NULL;
}
