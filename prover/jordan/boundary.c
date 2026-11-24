#include "prover/topology/internal.h"

typedef struct { FolFold uniform[12],named[10]; } BoundaryScopes;
static void boundary_scopes(BoundaryScopes *s) {
  topology_uniform_scopes(s->uniform);
  Symbol ops[]={require_natural(topology_state),require_successor(topology_state),require_natural_successor(topology_state),require_to_nat(topology_state),require_graph_apply(topology_state),require_polygon_edge(topology_state),require_vertex_simple_walk(topology_state),require_rectilinear_walk(topology_state),require_walk_start(topology_state),require_walk_end(topology_state)};
  for(unsigned i=0;i<10;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(s->named+i,ops[i]);}
}
static void boundary_end(BoundaryScopes *s) {
  for(int i=9;i>=0;--i)fol_fold_end(s->named+i);
  topology_uniform_end(s->uniform);
}
static ThmBody boundary_statement(const char *name) {
  Symbol c=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
}
static Theorem apply_matched(Theorem law,Theorem premise) {
  return logic_apply(law,topology_matched(premise,topology_application(get_thm(law)->y,boolean.Impl).x));
}
static Theorem rewrite_matched(Theorem fact,Theorem equation) {
  return logic_eq_rewrite(topology_matched(fact,topology_application(get_thm(equation)->y,equality_axioms.Eq).x),equation);
}
static Theorem endpoint_first(Symbol i,Symbol guard) {
  return logic_from_truth(guard,topology_truth("polygon-edge-first",X,i));
}
PROFILE_STATIC_PROOF(polygon_edge_first_injective,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("polygon-edge-first"));
  require_topology_theorem(topology_state,jordan_challenge("vertex-simple-injective"));
  BoundaryScopes scopes;boundary_scopes(&scopes);
  ThmBody statement=boundary_statement("polygon-edge-first-injective"),claim=topology_application(statement.y,boolean.Impl);
  Symbol i=unary(boolean.P0,Y),j=unary(boolean.P1,Y),g=term(boolean.And,statement.x,claim.x);
  Theorem values=topology_equal_chain(logic_eq_symmetry(endpoint_first(i,g)),topology_equal_chain(logic_and_right(logic_assume(g)),endpoint_first(j,g)));
  Theorem law=topology_implication("vertex-simple-injective",X,Y,logic_and_left(logic_assume(g)));
  Theorem result=logic_curry(apply_matched(law,values));boundary_end(&scopes);return result;
}

/* Identify the next vertex and its domain membership in either branch of
 * the cyclic index. This helper never unfolds the vertex graph. */
static void last_endpoint(Symbol i,bool closing,Theorem natural,Theorem branch,Theorem *value,Theorem *bound,Symbol *index) {
  FolFold startView;fol_unfold_begin(&startView,require_walk_start(topology_state));
  Symbol n=topology_walk_count(X),apply=require_graph_apply(topology_state),edge=require_polygon_edge(topology_state),g=get_thm(natural)->x,next=require_natural_successor(topology_state),succ=require_successor(topology_state);
  Theorem pair;
  if(closing) {
    *index=boolean.False;
    Theorem normalized=topology_equal_chain(branch,logic_eq_symmetry(topology_walk_fixed_natural(n,natural)));
    pair=topology_equal_chain(topology_guarded_argument(edge,normalized,X,true),logic_from_truth(g,topology_truth("polygon-edge-close",X,Y)));
    *bound=topology_natural_zero_successor(n,natural);
    *value=fol_object_congruence(pair,unary(boolean.P1,context.Bvar0));
    *value=topology_equal_chain(*value,topology_exact_under(g,fol_equal(topology_application(get_thm(*value)->y,equality_axioms.Eq).y,term(apply,X,*index))));
  } else {
    *index=unary(succ,i);
    Theorem member=rewrite_matched(branch,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_fixed_natural(n,natural)),i,true));
    pair=topology_implication("polygon-edge-step",X,i,member);
    *value=fol_object_congruence(pair,unary(boolean.P1,context.Bvar0));
    *value=topology_matched(*value,eq_value(unary(boolean.P1,term(edge,X,i)),term(apply,X,unary(next,i))));
    Theorem ni=topology_walk_set_apply("nat-member",n,i,bool_implications_conjoin(natural,branch));
    Theorem normalized=topology_walk_next_as_successor(i,ni);
    *value=topology_equal_chain(*value,topology_guarded_argument(apply,normalized,X,true));
    *bound=topology_walk_next_member(n,i,natural,branch);
    *bound=rewrite_matched(*bound,topology_guarded_argument(sets.In,normalized,unary(next,n),false));
    *bound=rewrite_matched(*bound,topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,natural),*index,true));
  }
  *bound=topology_matched(*bound,set_in(*index,unary(succ,n)));
  fol_fold_end(&startView);
}
PROFILE_STATIC_PROOF(polygon_edge_last_injective,(void),()) {
  const char *deps[]={"polygon-edge-step","polygon-edge-close","vertex-simple-injective"};
  for(unsigned k=0;k<3;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  const char *setdeps[]={"successor-membership","successor-injective","successor-nonzero","nat-member"};
  for(unsigned k=0;k<4;++k)require_set_theory_theorem(topology_state,set_theory_challenge(setdeps[k]));
  BoundaryScopes scopes;boundary_scopes(&scopes);
  ThmBody statement=boundary_statement("polygon-edge-last-injective"),claim=topology_application(statement.y,boolean.Impl);
  Symbol i=unary(boolean.P0,Y),j=unary(boolean.P1,Y),n=topology_walk_count(X),g=term(boolean.And,statement.x,claim.x);
  Theorem given=logic_and_left(logic_assume(g)),simple=logic_and_left(given),bounds=logic_and_right(given),natural=topology_polygon_natural(simple),cases[2],outer[2];
  Symbol ids[]={i,j};
  for(unsigned k=0;k<2;++k)cases[k]=logic_rewrite(topology_matched(k?logic_and_right(bounds):logic_and_left(bounds),set_in(ids[k],unary(require_successor(topology_state),n))),topology_exact_truth(topology_walk_set_truth("successor-membership",n,ids[k])));
  Theorem endpoint[2][2],bound[2][2];Symbol index[2][2];
  for(unsigned k=0;k<2;++k)for(unsigned close=0;close<2;++close) {
    Symbol branch=close?eq_value(ids[k],n):set_in(ids[k],n),h=term(boolean.And,g,branch);
    last_endpoint(ids[k],close,logic_weaken(h,natural),logic_and_right(logic_assume(h)),&endpoint[k][close],&bound[k][close],&index[k][close]);
  }
  for(unsigned left=0;left<2;++left) {
    Symbol ci=left?eq_value(i,n):set_in(i,n),h=term(boolean.And,g,ci);Theorem inner[2];
    for(unsigned right=0;right<2;++right) {
      Symbol cj=right?eq_value(j,n):set_in(j,n),guard=term(boolean.And,h,cj),u,v;
      if(left && right) {
        inner[right]=topology_equal_chain(logic_extract(guard,ci),logic_eq_symmetry(logic_extract(guard,cj)));
        continue;
      }
      u=index[0][left];v=index[1][right];
      Theorem rightGuard=bool_implications_conjoin(logic_extract(guard,g),logic_extract(guard,cj));
      Theorem vi=logic_weaken(guard,endpoint[0][left]),vj=bool_implication_transitive(rightGuard,endpoint[1][right]),bi=logic_weaken(guard,bound[0][left]),bj=bool_implication_transitive(rightGuard,bound[1][right]);
      Theorem equal=topology_equal_chain(logic_eq_symmetry(vi),topology_equal_chain(logic_weaken(guard,logic_and_right(logic_assume(g))),vj));
      Theorem injective=topology_implication("vertex-simple-injective",X,term(boolean.Pair,u,v),bool_implications_conjoin(logic_weaken(guard,simple),bool_implications_conjoin(bi,bj)));
      equal=apply_matched(injective,equal);
      if(!left && !right)inner[right]=topology_walk_set_apply("successor-injective",i,j,equal);
      else {
        Theorem nonzero=logic_from_truth(guard,topology_walk_set_truth("successor-nonzero",left?j:i,Y));
        if(left)equal=logic_eq_symmetry(equal);
        inner[right]=logic_contradiction(equal,nonzero,eq_value(i,j));
      }
    }
    outer[left]=logic_or_cases(logic_weaken(h,cases[1]),inner[0],inner[1]);
  }
  Theorem result=logic_curry(logic_or_cases(cases[0],outer[0],outer[1]));boundary_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(polygon_vertex_incidence,(void),()) {
  const char *deps[]={"polygon-edge-first","polygon-edge-first-injective","polygon-edge-last-injective"};
  for(unsigned k=0;k<3;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  BoundaryScopes scopes;boundary_scopes(&scopes);ThmBody statement=boundary_statement("polygon-vertex-incidence");Symbol g=statement.x;
  Symbol i=unary(boolean.P0,Y),rest=unary(boolean.P1,Y),k=unary(boolean.P0,rest),j=unary(boolean.P1,rest),edge=require_polygon_edge(topology_state),other=term(edge,X,j),first=unary(boolean.P0,other),last=unary(boolean.P1,other),vertex=term(require_graph_apply(topology_state),X,k);
  Theorem given=logic_assume(g),simple=logic_and_left(given),parts=logic_and_right(given),bounds=logic_and_left(parts),incident=logic_and_right(parts),incoming=logic_and_left(incident),cases=logic_rewrite(topology_matched(logic_and_right(incident),set_in(vertex,term(sets.Upair,first,last))),set_upair_membership(vertex,first,last));
  Theorem bi=logic_and_left(bounds),bk=logic_and_left(logic_and_right(bounds)),bj=logic_and_right(logic_and_right(bounds)),branches[2];
  for(unsigned side=0;side<2;++side) {
    Symbol h=term(boolean.And,g,eq_value(vertex,side?last:first));
    Theorem values=logic_eq_symmetry(logic_and_right(logic_assume(h)));
    values=topology_equal_chain(values,logic_eq_symmetry(side?logic_weaken(h,incoming):endpoint_first(k,h)));
    Theorem law=topology_implication(side?"polygon-edge-last-injective":"polygon-edge-first-injective",X,term(boolean.Pair,j,side?i:k),bool_implications_conjoin(logic_weaken(h,simple),bool_implications_conjoin(logic_weaken(h,bj),logic_weaken(h,side?bi:bk))));
    Theorem equal=apply_matched(law,values);
    branches[side]=logic_or_intro(equal,eq_value(j,side?k:i),!side);
  }
  Theorem result=logic_or_cases(cases,branches[0],branches[1]);boundary_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_polygon_vertex_degree_two,(void),()) {
  const char *deps[]={"polygon-incoming-edge","polygon-vertex-incidence","grid-polygon-indexed-edges","grid-edge-distinct","polygon-edge-first"};
  for(unsigned k=0;k<5;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  BoundaryScopes scopes;boundary_scopes(&scopes);FolFold polygonFold,edgeFold;Symbol polygon=require_grid_polygon(topology_state),gridEdge=require_grid_edge(topology_state);fol_fold_begin(&polygonFold,polygon);fol_fold_begin(&edgeFold,gridEdge);
  ThmBody law=boundary_statement("grid-polygon-vertex-degree-two");Symbol g=law.x,grid=unary(boolean.P0,Y),k=unary(boolean.P1,Y),edge=require_polygon_edge(topology_state),n=topology_walk_count(X),domain=unary(require_successor(topology_state),n),apply=require_graph_apply(topology_state),vertex=term(apply,X,k);
  Theorem given=logic_assume(g),valid=logic_and_left(given),bk=topology_matched(logic_and_right(given),set_in(k,domain));
  Theorem simple=logic_and_left(logic_rewrite(valid,topology_opened(polygon,X,grid))),nn=topology_polygon_natural(simple);
  Theorem ex=topology_implication("polygon-incoming-edge",X,k,bool_implications_conjoin(nn,bk));Symbol i=fol_witness(get_thm(ex)->y,true),incoming=term(edge,X,i);
  Theorem parts=fol_exists_eliminate(ex),bi=topology_matched(logic_and_left(parts),set_in(i,domain));
  Theorem last=topology_matched(fol_object_congruence(logic_and_right(parts),unary(boolean.P1,context.Bvar0)),eq_value(unary(boolean.P1,incoming),vertex));
  proof_profile_enter("boundary degree: indexed edge typing");
  Theorem indexedLaw=topology_truth("grid-polygon-indexed-edges",X,grid);ThmBody indexedShape=topology_application(get_thm(indexedLaw)->f,boolean.Impl);
  Theorem indexedPremise=valid;
  if(get_thm(valid)->y!=indexedShape.x)indexedPremise=logic_rewrite(valid,topology_opened(polygon,X,grid));
  Theorem everyEdge=bool_implication_transitive(topology_matched(indexedPremise,indexedShape.x),proof_as_application(indexedLaw,boolean.Impl,indexedShape.x,indexedShape.y));
  Theorem naturalBound=rewrite_matched(bi,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(n,nn)),i,true));
  Theorem isEdge=apply_matched(fol_all_eliminate(everyEdge,i),naturalBound);
  Theorem distinctLaw=topology_truth("grid-edge-distinct",incoming,grid);ThmBody distinctShape=topology_application(get_thm(distinctLaw)->f,boolean.Impl);
  if(get_thm(isEdge)->y!=distinctShape.x)isEdge=logic_rewrite(topology_matched(isEdge,term(gridEdge,incoming,grid)),topology_opened(gridEdge,incoming,grid));
  Theorem different=bool_implication_transitive(topology_matched(isEdge,distinctShape.x),proof_as_application(distinctLaw,boolean.Impl,distinctShape.x,distinctShape.y));
  proof_profile_leave();
  Symbol h=term(boolean.And,g,eq_value(i,k));
  Theorem first=fol_object_congruence(topology_guarded_argument(edge,logic_and_right(logic_assume(h)),X,true),unary(boolean.P0,context.Bvar0));
  first=topology_equal_chain(first,endpoint_first(k,h));
  Theorem same=topology_equal_chain(first,logic_eq_symmetry(logic_weaken(h,last)));
  Theorem distinct=topology_negate_after_contradiction(logic_contradiction(same,logic_weaken(h,different),boolean.False));
  Symbol body=get_thm(fol_evaluate(i,fol_body(law.y,true)))->f;
  ThmBody outer=topology_application(body,boolean.And),tail=topology_application(outer.y,boolean.And),conj=topology_application(tail.y,boolean.And);Symbol all=conj.y,j=fol_witness(all,false);
  ThmBody at=topology_application(get_thm(fol_evaluate(j,fol_body(all,false)))->f,boolean.Impl);
  Symbol q=term(boolean.And,g,at.x),r=term(boolean.And,q,topology_application(at.y,boolean.Impl).x);
  Theorem bounds=bool_implications_conjoin(logic_weaken(r,bi),bool_implications_conjoin(logic_weaken(r,bk),topology_matched(logic_extract(r,at.x),set_in(j,domain))));
  Theorem incidence=bool_implications_conjoin(logic_weaken(r,last),logic_and_right(logic_assume(r)));
  Theorem local=topology_implication("polygon-vertex-incidence",X,term(boolean.Pair,i,term(boolean.Pair,k,j)),bool_implications_conjoin(logic_weaken(r,simple),bool_implications_conjoin(bounds,incidence)));
  Theorem universally=fol_all_intro(all,logic_curry(logic_curry(local)));
  Theorem result=fol_exists_intro(law.y,i,bool_implications_conjoin(bi,bool_implications_conjoin(distinct,bool_implications_conjoin(last,universally))));
  fol_fold_end(&edgeFold);fol_fold_end(&polygonFold);boundary_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(polygon_omit_from_indices,(void),()) {
  const char *deps[]={"polygon-edge-step","polygon-edge-close"};for(unsigned k=0;k<2;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  BoundaryScopes scopes;boundary_scopes(&scopes);FolFold extra[3];Symbol same=require_same_grid_edge(topology_state),omit=require_polygon_omits_edge(topology_state),edges=require_walk_edges(topology_state);
  fol_fold_begin(extra,same);fol_fold_begin(extra+1,omit);fol_fold_binder_begin(extra+2,edges,2);
  ThmBody law=boundary_statement("polygon-omit-from-indices");Symbol g=law.x,n=topology_walk_count(X),domain=unary(require_successor(topology_state),n),edge=require_polygon_edge(topology_state);
  Theorem given=logic_assume(g),nn=topology_matched(logic_and_left(given),unary(require_natural(topology_state),n)),all=logic_and_right(given),def=topology_opened(omit,X,Y);ThmBody parts=topology_application(get_thm(def)->f,boolean.And),walk=topology_application(parts.x,edges);
  Theorem wd=topology_opened(edges,walk.x,walk.y);Symbol every=get_thm(wd)->f,k=fol_witness(every,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x);Theorem nat=logic_weaken(h,nn),member=topology_matched(logic_and_right(logic_assume(h)),set_in(k,n));
  Theorem bound=topology_walk_successor_member(n,k,nat,logic_or_intro(member,eq_value(k,n),false));
  bound=rewrite_matched(bound,topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,nat),k,true));
  Theorem absent=apply_matched(fol_all_eliminate(logic_weaken(h,all),k),bound);
  Theorem old=rewrite_matched(member,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_fixed_natural(n,nat)),k,true));
  Theorem step=topology_implication("polygon-edge-step",X,k,old);
  Theorem change=fol_object_congruence(topology_guarded_argument(same,step,Y,false),unary(boolean.Not,context.Bvar0));
  absent=rewrite_matched(absent,change);
  Theorem walkOmitted=logic_rewrite_reverse(fol_all_intro(every,logic_curry(topology_matched(absent,at.y))),wd);
  Theorem last=apply_matched(fol_all_eliminate(all,n),topology_ordinal_self_successor_member(n,g));
  Theorem closing=topology_equal_chain(topology_guarded_argument(edge,logic_eq_symmetry(topology_walk_fixed_natural(n,nn)),X,true),logic_from_truth(g,topology_truth("polygon-edge-close",X,Y)));
  change=fol_object_congruence(topology_guarded_argument(same,closing,Y,false),unary(boolean.Not,context.Bvar0));
  last=topology_matched(rewrite_matched(last,change),parts.y);
  Theorem result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(walkOmitted,last),get_thm(def)->f),def);
  (void)domain;for(int k=2;k>=0;--k)fol_fold_end(extra+k);boundary_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(same_edge_endpoints,(void),()) {
  Symbol same=require_same_grid_edge(topology_state);FolFold fold;fol_fold_begin(&fold,same);
  ThmBody law=boundary_statement("same-edge-endpoints");Symbol g=law.x,a=boolean.P0,b=boolean.P1,c=unary(boolean.P0,Y),d=unary(boolean.P1,Y);
  Theorem expanded=logic_rewrite(logic_assume(g),topology_opened(same,X,Y));ThmBody cases=topology_application(get_thm(expanded)->y,boolean.Or);Theorem branches[2];
  for(unsigned k=0;k<2;++k) {
    Symbol h=term(boolean.And,g,k?cases.y:cases.x);Theorem equal=logic_and_right(logic_assume(h));
    Theorem pair=logic_eq_congruence(boolean.Pair,logic_and_left(equal),logic_and_right(equal));
    branches[k]=fol_object_congruence(pair,term(sets.Upair,unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)));
    if(k)branches[k]=topology_equal_chain(branches[k],topology_exact_under(h,set_upair_commutative(d,c)));
  }
  Theorem result=logic_or_cases(expanded,branches[0],branches[1]);
  (void)a;(void)b;fol_fold_end(&fold);return result;
}
PROFILE_STATIC_PROOF(polygon_vertex_unused_edge,(void),()) {
  const char *deps[]={"polygon-vertex-incidence","polygon-omit-from-indices","same-edge-endpoints"};for(unsigned k=0;k<3;++k)require_topology_theorem(topology_state,jordan_challenge(deps[k]));
  BoundaryScopes scopes;boundary_scopes(&scopes);FolFold folds[2];Symbol same=require_same_grid_edge(topology_state),omit=require_polygon_omits_edge(topology_state);fol_fold_begin(folds,same);fol_fold_begin(folds+1,omit);
  ThmBody statement=boundary_statement("polygon-vertex-unused-edge");Symbol g=statement.x,pack=unary(boolean.P0,Y),i=unary(boolean.P0,pack),k=unary(boolean.P1,pack),e=unary(boolean.P1,Y),edge=require_polygon_edge(topology_state),vertex=term(require_graph_apply(topology_state),X,k);
  Theorem given=logic_assume(g),simple=logic_and_left(given),rest=logic_and_right(given),bounds=logic_and_left(rest),more=logic_and_right(rest),incident=logic_and_left(more),denied=logic_and_right(more),incoming=logic_and_left(incident),member=logic_and_right(incident),nn=topology_polygon_natural(simple);
  Theorem law=topology_truth("polygon-omit-from-indices",X,e);ThmBody implication=topology_application(get_thm(law)->f,boolean.Impl),premise=topology_application(implication.x,boolean.And);Symbol all=premise.y,j=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(j,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x),test=term(same,term(edge,X,j),e),q=term(boolean.And,h,test),current=term(edge,X,j);
  Theorem endpointLaw=topology_truth("same-edge-endpoints",current,e);ThmBody endpointShape=topology_application(get_thm(endpointLaw)->f,boolean.Impl);
  Theorem sameGiven=logic_and_right(logic_assume(q));
  if(get_thm(sameGiven)->y!=endpointShape.x)sameGiven=logic_rewrite(sameGiven,topology_opened(same,current,e));
  Theorem equality=bool_implication_transitive(topology_matched(sameGiven,endpointShape.x),proof_as_application(endpointLaw,boolean.Impl,endpointShape.x,endpointShape.y));
  Theorem onEdge=rewrite_matched(logic_weaken(q,member),topology_guarded_argument(sets.In,logic_eq_symmetry(equality),vertex,true));
  Theorem indices=bool_implications_conjoin(logic_weaken(q,logic_and_left(bounds)),bool_implications_conjoin(logic_weaken(q,logic_and_right(bounds)),logic_extract(q,at.x)));
  Theorem incidentCurrent=bool_implications_conjoin(logic_weaken(q,incoming),onEdge);
  Theorem cases=topology_implication("polygon-vertex-incidence",X,term(boolean.Pair,i,term(boolean.Pair,k,j)),bool_implications_conjoin(logic_weaken(q,simple),bool_implications_conjoin(indices,incidentCurrent))),branches[2];
  for(unsigned side=0;side<2;++side) {
    Symbol r=term(boolean.And,q,eq_value(j,side?k:i));
    Theorem change=topology_guarded_argument(same,topology_guarded_argument(edge,logic_and_right(logic_assume(r)),X,true),e,false);
    Theorem positive=rewrite_matched(logic_extract(r,test),change);
    branches[side]=logic_contradiction(positive,logic_weaken(r,side?logic_and_right(denied):logic_and_left(denied)),boolean.False);
  }
  Theorem absent=topology_negate_after_contradiction(logic_or_cases(cases,branches[0],branches[1]));
  Theorem every=fol_all_intro(all,logic_curry(topology_matched(absent,at.y)));
  Theorem result=bool_implication_transitive(topology_matched(bool_implications_conjoin(nn,every),implication.x),proof_as_application(law,boolean.Impl,implication.x,implication.y));
  fol_fold_end(folds+1);fol_fold_end(folds);boundary_end(&scopes);return result;
}
TopologyDerivation topology_boundary_derivation(const char *name) {
  if(!strcmp(name,"same-edge-endpoints"))return same_edge_endpoints;
  if(!strcmp(name,"polygon-vertex-unused-edge"))return polygon_vertex_unused_edge;
  if(!strcmp(name,"grid-polygon-vertex-degree-two"))return grid_polygon_vertex_degree_two;
  if(!strcmp(name,"polygon-omit-from-indices"))return polygon_omit_from_indices;
  if(!strcmp(name,"polygon-edge-first-injective"))return polygon_edge_first_injective;
  if(!strcmp(name,"polygon-edge-last-injective"))return polygon_edge_last_injective;
  if(!strcmp(name,"polygon-vertex-incidence"))return polygon_vertex_incidence;
  return NULL;
}
