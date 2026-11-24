#include "prover/topology/internal.h"
#include "definitions/jordan/two-connected.h"
#include "definitions/jordan/edge-traversal.h"
#include "definitions/jordan/edge-sets.h"

typedef struct {FolFold uniform[12],named[22];} ConnScopes;
static void conn_scopes(ConnScopes *s) {
  topology_uniform_scopes(s->uniform);
  FolOperator f[]={
    {require_grid_avoiding_joined(topology_state),0,2},
    {require_grid_avoiding_edge(topology_state),0,2},
    {require_grid_family_vertex(topology_state),0,2},
    {require_grid_two_connected(topology_state),0,2},
    {require_vertex_simple_walk(topology_state),0,1},
    {require_rectilinear_walk(topology_state),0,1},
    {require_walk_edges(topology_state),2,2},
    {require_walk_start(topology_state),0,1},
    {require_walk_end(topology_state),0,1},
    {require_grid_vertex(topology_state),0,2},
    {require_grid_edge(topology_state),0,2},
    {require_axis_trace(topology_state),0,2},
    {require_grid_edge_family(topology_state),0,2},
    {require_finite(topology_state),0,1},
    {require_walk_trace(topology_state),0,1},
    {require_walk_in(topology_state),0,2},
    {require_zero_walk(topology_state),0,1},
    {require_edge_star(topology_state),0,2},
    {require_grid_edge_no_leaves(topology_state),0,2},
    {require_natural(topology_state),0,1},
    {require_natural_successor(topology_state),0,1},
    {require_graph_apply(topology_state),0,2}};
  fol_operators_begin(s->named,22,f);
}
static void conn_end(ConnScopes *s){fol_operators_end(s->named,22);topology_uniform_end(s->uniform);}
static ThmBody conn_law(const char *name) {
  Symbol c=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
}
static Symbol env(Symbol family,Symbol grid,Symbol c){return term(boolean.Pair,family,term(boolean.Pair,grid,c));}
static Symbol reach(Symbol a,Symbol b,Symbol environment){return term(require_grid_avoiding_joined(topology_state),term(boolean.Pair,a,b),environment);}
static Symbol edge_body(Symbol environment){return term(require_grid_avoiding_edge(topology_state),context.Bvar0,ctx_lift(environment));}
static Theorem reach_open(Symbol a,Symbol b,Symbol environment,Theorem fact){return fol_rewrite(topology_matched(fact,reach(a,b,environment)),topology_opened(require_grid_avoiding_joined(topology_state),term(boolean.Pair,a,b),environment));}
static Theorem reach_intro(Symbol a,Symbol b,Symbol environment,Symbol w,Theorem distinct,Theorem simple,Theorem ends,Theorem edges) {
  Theorem def=topology_opened(require_grid_avoiding_joined(topology_state),term(boolean.Pair,a,b),environment);
  Symbol ex=topology_application(get_thm(def)->f,boolean.And).y;
  Theorem exists=fol_exists_intro(ex,w,bool_implications_conjoin(simple,bool_implications_conjoin(ends,edges)));
  return fol_rewrite_reverse(topology_matched(bool_implications_conjoin(distinct,exists),get_thm(def)->f),def);
}
static Theorem simple_valid(Symbol w,Theorem simple){return logic_and_left(fol_rewrite(topology_matched(simple,unary(require_vertex_simple_walk(topology_state),w)),topology_opened(require_vertex_simple_walk(topology_state),w,w)));}

PROFILE_STATIC_PROOF(grid_avoiding_joined_reflexive,(void),()) {
  const char *deps[]={"zero-walk-simple","zero-walk-endpoints","zero-walk-edges"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_complex_theorem(topology_state,complex_challenge("cpx-normalize"));
  ConnScopes s;conn_scopes(&s);ThmBody law=conn_law("grid-avoiding-joined-reflexive");Symbol g=law.x,w=unary(require_zero_walk(topology_state),X);
  Theorem given=logic_assume(g),same=complex_fixed(X,logic_and_left(given));
  Theorem ends=logic_from_truth(g,topology_truth("zero-walk-endpoints",X,X));
  ends=bool_implications_conjoin(topology_equal_chain(logic_and_left(ends),same),topology_equal_chain(logic_and_right(ends),same));
  Theorem result=reach_intro(X,X,Y,w,bool_implications_conjoin(logic_and_right(given),logic_and_right(given)),logic_from_truth(g,topology_truth("zero-walk-simple",X,X)),ends,logic_from_truth(g,topology_truth("zero-walk-edges",X,edge_body(Y))));
  conn_end(&s);return result;
}
PROFILE_STATIC_PROOF(grid_avoiding_joined_transitive,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("walk-simple-splice"));
  ConnScopes s;conn_scopes(&s);ThmBody law=conn_law("grid-avoiding-joined-transitive");Symbol g=law.x,a=boolean.P0,b=unary(boolean.P0,boolean.P1),c=unary(boolean.P1,boolean.P1),w[2];
  Theorem given=logic_assume(g),source[]={reach_open(a,b,Y,logic_and_left(given)),reach_open(b,c,Y,logic_and_right(given))},simple[2],ends[2],edges[2],valid[2];
  for(unsigned i=0;i<2;++i){Theorem ex=logic_and_right(source[i]);w[i]=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);simple[i]=logic_and_left(parts);parts=logic_and_right(parts);ends[i]=logic_and_left(parts);edges[i]=logic_and_right(parts);valid[i]=simple_valid(w[i],simple[i]);}
  Theorem join=topology_equal_chain(logic_and_right(ends[0]),logic_eq_symmetry(logic_and_left(ends[1])));
  Theorem ex=topology_implication("walk-simple-splice",term(boolean.Pair,w[0],w[1]),edge_body(Y),bool_implications_conjoin(bool_implications_conjoin(valid[0],valid[1]),bool_implications_conjoin(join,bool_implications_conjoin(edges[0],edges[1]))));
  Symbol r=fol_witness(get_thm(ex)->y,true);Theorem result=logic_and_right(fol_exists_eliminate(ex)),newEnds=logic_and_left(result),rest=logic_and_right(result);
  newEnds=bool_implications_conjoin(topology_equal_chain(logic_and_left(newEnds),logic_and_left(ends[0])),topology_equal_chain(logic_and_right(newEnds),logic_and_right(ends[1])));
  Theorem different=bool_implications_conjoin(logic_and_left(logic_and_left(source[0])),logic_and_right(logic_and_left(source[1])));
  result=reach_intro(a,c,Y,r,different,logic_and_right(rest),newEnds,logic_and_left(rest));
  conn_end(&s);return result;
}

/* Transfer the edge predicate locally, without expanding walk vertices or
 * revisiting the proof of loop deletion. */
static Theorem widen_edges(Symbol w,Symbol oldEnv,Symbol newEnv,Theorem subset,Theorem fact) {
  Symbol edges=require_walk_edges(topology_state),avoid=require_grid_avoiding_edge(topology_state),g=get_thm(fact)->x;
  Theorem old=fol_rewrite(topology_matched(fact,term(edges,w,edge_body(oldEnv))),topology_opened(edges,w,edge_body(oldEnv)));
  Theorem def=topology_opened(edges,w,edge_body(newEnv));Symbol every=get_thm(def)->f,k=fol_witness(every,false);
  ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem edge=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,old),k),logic_and_right(logic_assume(h)),NULL);
  ThmBody newApp=topology_application(at.y,avoid);Symbol pair=newApp.x;
  edge=fol_rewrite(topology_matched(edge,term(avoid,pair,oldEnv)),topology_opened(avoid,pair,oldEnv));
  Theorem tail=logic_and_right(edge),member=logic_and_left(tail);ThmBody in=topology_application(get_thm(member)->y,sets.In);
  Symbol family=unary(boolean.P0,newEnv);
  member=topology_subset_member(in.x,in.y,family,logic_weaken(h,subset),member);
  Theorem newDef=topology_opened(avoid,pair,newEnv);
  Theorem out=fol_rewrite_reverse(topology_matched(bool_implications_conjoin(logic_and_left(edge),bool_implications_conjoin(member,logic_and_right(tail))),get_thm(newDef)->f),newDef);
  out=fol_all_intro(every,logic_curry(topology_matched(out,at.y)));
  return fol_rewrite_reverse(out,def);
}
PROFILE_STATIC_PROOF(grid_avoiding_joined_monotone,(void),()) {
  ConnScopes s;conn_scopes(&s);ThmBody law=conn_law("grid-avoiding-joined-monotone");Symbol e=unary(boolean.P0,unary(boolean.P0,Y)),f=unary(boolean.P1,unary(boolean.P0,Y)),tail=unary(boolean.P1,Y),oldEnv=term(boolean.Pair,e,tail),newEnv=term(boolean.Pair,f,tail),a=boolean.P0,b=boolean.P1;
  Theorem given=logic_assume(law.x),parts=reach_open(a,b,oldEnv,logic_and_right(given)),ex=logic_and_right(parts);
  Symbol w=fol_witness(get_thm(ex)->y,true);Theorem body=fol_exists_eliminate(ex),rest=logic_and_right(body);
  Theorem edges=widen_edges(w,oldEnv,newEnv,logic_and_left(given),logic_and_right(rest));
  Theorem result=reach_intro(a,b,newEnv,w,logic_and_left(parts),logic_and_left(body),logic_and_left(rest),edges);
  conn_end(&s);return result;
}
PROFILE_STATIC_PROOF(grid_family_vertex_union,(void),()) {
  ConnScopes s;conn_scopes(&s);
  Symbol v=require_grid_family_vertex(topology_state),e=unary(boolean.P0,unary(boolean.P0,Y)),f=unary(boolean.P1,unary(boolean.P0,Y)),grid=unary(boolean.P1,Y),u=set_union2(e,f);
  Symbol envs[]={term(boolean.Pair,e,grid),term(boolean.Pair,f,grid),term(boolean.Pair,u,grid)};
  Theorem defs[3];for(unsigned i=0;i<3;++i)defs[i]=topology_opened(v,X,envs[i]);
  Theorem membership=topology_chain(proof_congruence(sets.In,proof_refl(X),set_bigunion_union(e,f)),set_union2_membership(X,set_bigunion(e),set_bigunion(f)));
  ThmBody parts=topology_application(get_thm(defs[2])->f,boolean.And);
  Theorem result=topology_chain(defs[2],proof_congruence(boolean.And,proof_refl(parts.x),membership));
  Symbol right=term(boolean.Or,get_thm(defs[0])->f,get_thm(defs[1])->f),atoms[]={parts.x,set_in(X,set_bigunion(e)),set_in(X,set_bigunion(f))};
  result=topology_chain(result,boolean_equation(get_thm(result)->f,right,3,atoms));
  result=topology_chain(result,proof_symm(proof_congruence(boolean.Or,defs[0],defs[1])));
  conn_end(&s);return proof_equation(eq_introduce(result));
}

static Symbol family_vertex(Symbol z,Symbol e,Symbol grid) {
  return term(require_grid_family_vertex(topology_state),z,term(boolean.Pair,e,grid));
}
static Theorem vertex_union_eq(Symbol z,Symbol e,Symbol f,Symbol grid) {
  return topology_exact_truth(topology_truth("grid-family-vertex-union",z,term(boolean.Pair,term(boolean.Pair,e,f),grid)));
}
static Theorem vertex_into_union(Symbol z,Symbol e,Symbol f,Symbol grid,bool right,Theorem member) {
  Theorem either=logic_or_intro(member,family_vertex(z,right?e:f,grid),right);
  return fol_rewrite_reverse(either,vertex_union_eq(z,e,f,grid));
}
static Theorem union_inclusion(Symbol e,Symbol f,bool right) {
  Symbol a=right?f:e,u=set_union2(e,f),z=set_subset_witness(a,u),h=term(boolean.And,boolean.True,set_in(z,a));
  Theorem member=logic_or_intro(logic_and_right(logic_assume(h)),set_in(z,right?e:f),right);
  return logic_close(set_subset_intro(a,u,logic_curry(fol_rewrite_reverse(member,set_union2_membership(z,e,f)))));
}
/* Two shared vertices ensure a shared connector remains after deleting c.
 * Choose it once per quantified triple, before splitting endpoint membership. */
static Theorem connector(Symbol e,Symbol f,Symbol grid,Symbol a,Symbol b,Symbol c,Theorem different,Theorem commonA,Theorem commonB) {
  Symbol g=get_thm(different)->x,v=context.Bvar0;
  Symbol body=term(boolean.And,term(boolean.And,family_vertex(v,ctx_lift(e),ctx_lift(grid)),family_vertex(v,ctx_lift(f),ctx_lift(grid))),unary(boolean.Not,eq_value(v,ctx_lift(c))));
  Symbol exists=quant_exists(body),eq=eq_value(a,c),cases[]={eq,unary(boolean.Not,eq)};
  Theorem answers[2];
  for(unsigned i=0;i<2;++i){
    Symbol h=term(boolean.And,g,cases[i]),d=i?a:b;
    Theorem dc;
    if(i)dc=logic_and_right(logic_assume(h));
    else {
      Symbol local=term(boolean.And,h,eq_value(b,c));
      Theorem ab=topology_equal_chain(logic_weaken(local,logic_and_right(logic_assume(h))),logic_eq_symmetry(logic_and_right(logic_assume(local))));
      dc=topology_negate_after_contradiction(logic_contradiction(ab,logic_weaken(local,different),boolean.False));
    }
    answers[i]=fol_exists_intro(exists,d,bool_implications_conjoin(logic_weaken(h,i?commonA:commonB),dc));
  }
  return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(eq))),answers[0],answers[1]);
}
PROFILE_STATIC_PROOF(grid_two_connected_union,(void),()) {
  const char *deps[]={"grid-avoiding-joined-transitive","grid-avoiding-joined-monotone","grid-family-vertex-union","grid-edge-family-union"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-union"));
  ConnScopes s;conn_scopes(&s);ThmBody law=conn_law("grid-two-connected-union");
  Symbol g=law.x,es[]={boolean.P0,boolean.P1},grid=unary(boolean.P0,Y),common=unary(boolean.P1,Y),a=unary(boolean.P0,common),b=unary(boolean.P1,common),u=set_union2(es[0],es[1]),conn=require_grid_two_connected(topology_state);
  Theorem given=logic_assume(g),sources=logic_and_left(given),shared=logic_and_right(given),different=logic_and_left(shared),commonA=logic_and_left(logic_and_right(shared)),commonB=logic_and_right(logic_and_right(shared));
  Theorem finite[2],family[2],three[2],all[2];
  for(unsigned i=0;i<2;++i){
    Theorem def=topology_opened(conn,es[i],grid),fact=fol_rewrite(i?logic_and_right(sources):logic_and_left(sources),def);
    finite[i]=logic_and_left(fact);fact=logic_and_right(fact);family[i]=logic_and_left(fact);fact=logic_and_right(fact);three[i]=logic_and_left(fact);all[i]=logic_and_right(fact);
  }
  Theorem finiteUnion=fol_apply_bounded(logic_from_truth(g,topology_cardinal_truth("finite-union",es[0],es[1])),bool_implications_conjoin(finite[0],finite[1]),NULL);
  Theorem familyUnion=topology_implication("grid-edge-family-union",X,grid,bool_implications_conjoin(family[0],family[1]));
  Theorem def=topology_opened(conn,u,grid);ThmBody goal=topology_application(get_thm(def)->f,boolean.And),rest=topology_application(goal.y,boolean.And),tail=topology_application(rest.y,boolean.And);
  Symbol triple=fol_witness(get_thm(three[0])->y,true);Theorem chosen=fol_exists_eliminate(three[0]);
  Symbol verts[]={unary(boolean.P0,triple),unary(boolean.P0,unary(boolean.P1,triple)),unary(boolean.P1,unary(boolean.P1,triple))};
  Theorem vm[3];for(unsigned i=0;i<3;++i){vm[i]=logic_and_left(chosen);chosen=logic_and_right(chosen);vm[i]=vertex_into_union(verts[i],es[0],es[1],grid,false,vm[i]);}
  Theorem threeUnion=fol_exists_intro(tail.x,triple,bool_implications_conjoin(vm[0],bool_implications_conjoin(vm[1],bool_implications_conjoin(vm[2],chosen))));
  Symbol every=tail.y,z=fol_witness(every,false),p=unary(boolean.P0,z),q=unary(boolean.P0,unary(boolean.P1,z)),c=unary(boolean.P1,unary(boolean.P1,z));
  ThmBody at=topology_application(get_thm(fol_evaluate(z,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem conditions=logic_and_right(logic_assume(h)),members=logic_and_left(conditions),away=logic_and_right(conditions);
  Theorem ex=connector(es[0],es[1],grid,a,b,c,logic_weaken(h,different),logic_weaken(h,commonA),logic_weaken(h,commonB));
  Symbol d=fol_witness(get_thm(ex)->y,true);Theorem witness=fol_exists_eliminate(ex),dMembers=logic_and_left(witness),dc=logic_and_right(witness);
  Theorem alternatives[]={fol_rewrite(logic_and_left(members),vertex_union_eq(p,es[0],es[1],grid)),fol_rewrite(logic_and_right(members),vertex_union_eq(q,es[0],es[1],grid))};
  Theorem inclusions[]={union_inclusion(es[0],es[1],false),union_inclusion(es[0],es[1],true)},outer[2];
  for(unsigned i=0;i<2;++i){
    Symbol local=term(boolean.And,h,family_vertex(p,es[i],grid));Theorem inner[2];
    for(unsigned j=0;j<2;++j){
      Symbol k=term(boolean.And,local,family_vertex(q,es[j],grid));
      Theorem starts[]={logic_weaken(k,logic_and_right(logic_assume(local))),logic_weaken(k,j?logic_and_right(dMembers):logic_and_left(dMembers))};
      Theorem ends[]={logic_weaken(k,i?logic_and_right(dMembers):logic_and_left(dMembers)),logic_and_right(logic_assume(k))};
      Theorem forbidden[]={bool_implications_conjoin(logic_weaken(k,logic_and_left(away)),logic_weaken(k,dc)),bool_implications_conjoin(logic_weaken(k,dc),logic_weaken(k,logic_and_right(away)))};
      Symbol from[]={p,d},to[]={d,q};unsigned which[]={i,j};Theorem paths[2];
      for(unsigned n=0;n<2;++n){
        paths[n]=fol_apply_bounded(fol_all_eliminate(logic_weaken(k,all[which[n]]),term(boolean.Pair,from[n],term(boolean.Pair,to[n],c))),bool_implications_conjoin(bool_implications_conjoin(starts[n],ends[n]),forbidden[n]),NULL);
        paths[n]=topology_implication("grid-avoiding-joined-monotone",term(boolean.Pair,from[n],to[n]),term(boolean.Pair,term(boolean.Pair,es[which[n]],u),term(boolean.Pair,grid,c)),bool_implications_conjoin(logic_from_truth(k,inclusions[which[n]]),paths[n]));
      }
      inner[j]=topology_implication("grid-avoiding-joined-transitive",term(boolean.Pair,p,term(boolean.Pair,d,q)),env(u,grid,c),bool_implications_conjoin(paths[0],paths[1]));
      inner[j]=topology_matched(inner[j],at.y);
    }
    outer[i]=logic_or_cases(logic_weaken(local,alternatives[1]),inner[0],inner[1]);
  }
  Theorem joined=fol_all_intro(every,logic_curry(logic_or_cases(alternatives[0],outer[0],outer[1])));
  Theorem result=fol_rewrite_reverse(topology_matched(bool_implications_conjoin(finiteUnion,bool_implications_conjoin(familyUnion,bool_implications_conjoin(threeUnion,joined))),get_thm(def)->f),def);
  conn_end(&s);return result;
}

PROFILE_STATIC_PROOF(grid_avoiding_joined_first,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("walk-distinct-endpoints-nonzero"));
  require_set_theory_theorem(topology_state,set_theory_challenge("ordinal-zero-order"));
  ConnScopes s;conn_scopes(&s);ThmBody law=conn_law("grid-avoiding-joined-first");Symbol g=law.x,a=boolean.P0,b=boolean.P1;
  Theorem given=logic_assume(g),ex=logic_and_right(reach_open(a,b,Y,logic_and_left(given)));
  Symbol w=fol_witness(get_thm(ex)->y,true),n=topology_walk_count(w),graph=(w),apply=require_graph_apply(topology_state),start=require_walk_start(topology_state),edges=require_walk_edges(topology_state),avoid=require_grid_avoiding_edge(topology_state),next=require_natural_successor(topology_state);
  Theorem parts=fol_exists_eliminate(ex),valid=simple_valid(w,logic_and_left(parts));parts=logic_and_right(parts);Theorem ends=logic_and_left(parts),edgeFacts=logic_and_right(parts);
  Theorem neq=logic_and_right(given),same=logic_eq_congruence(equality_axioms.Eq,logic_and_left(ends),logic_and_right(ends));
  neq=fol_eq_rewrite_bounded(neq,logic_eq_symmetry(logic_eq_argument(boolean.Not,same,Y,false)),NULL);
  Theorem nonzero=topology_implication("walk-distinct-endpoints-nonzero",w,w,neq);
  Theorem natural=logic_and_left(fol_rewrite(valid,topology_walk_structure(w)));
  Theorem ordinal=logic_and_left(fol_rewrite(natural,topology_opened(require_natural(topology_state),n,n)));
  Theorem zero=fol_eq_rewrite_bounded(nonzero,logic_eq_symmetry(topology_walk_set_apply("ordinal-zero-order",n,n,ordinal)),NULL);
  Theorem every=fol_rewrite(edgeFacts,topology_opened(edges,w,edge_body(Y)));
  Theorem first=fol_apply_bounded(fol_all_eliminate(every,boolean.False),zero,NULL);
  Symbol q=term(apply,graph,unary(next,boolean.False)),p=term(apply,graph,boolean.False);
  first=topology_matched(first,term(avoid,term(boolean.Pair,p,q),Y));
  Theorem startEq=topology_equal_chain(topology_exact_under(g,proof_symm(topology_opened(start,w,w))),logic_and_left(ends));
  Theorem pairEq=topology_guarded_argument(boolean.Pair,startEq,q,false);
  first=fol_eq_rewrite_bounded(first,topology_guarded_argument(avoid,pairEq,Y,false),NULL);
  Theorem result=fol_exists_intro(law.y,q,first);conn_end(&s);return result;
}

/* Transport an inequality along two already proved endpoint equalities. */
static Theorem unequal_transport(Theorem different,Theorem left,Theorem right) {
  Theorem eq=logic_eq_congruence(equality_axioms.Eq,left,right);
  return fol_eq_rewrite_bounded(different,logic_eq_argument(boolean.Not,eq,Y,false),NULL);
}
static Theorem same_under(Symbol g,Symbol a){return logic_from_truth(g,proof_equation(eq_reflexive(a)));}
/* Three distinct members supply one outside {p,q}; no cardinal arithmetic. */
static Theorem third_vertex(Symbol e,Symbol grid,Symbol p,Symbol q,Theorem three) {
  Symbol g=get_thm(three)->x,t=fol_witness(get_thm(three)->y,true),v[]={unary(boolean.P0,t),unary(boolean.P0,unary(boolean.P1,t)),unary(boolean.P1,unary(boolean.P1,t))};
  Theorem body=fol_exists_eliminate(three),members[3];
  for(unsigned i=0;i<3;++i){members[i]=logic_and_left(body);body=logic_and_right(body);}
  Theorem uv=logic_and_left(body),uw=logic_and_left(logic_and_right(body)),vw=logic_and_right(logic_and_right(body));
  Symbol b=context.Bvar0,predicate=term(boolean.And,family_vertex(b,ctx_lift(e),ctx_lift(grid)),term(boolean.And,unary(boolean.Not,eq_value(b,ctx_lift(p))),unary(boolean.Not,eq_value(b,ctx_lift(q))))),exists=quant_exists(predicate),up=eq_value(v[0],p),uq=eq_value(v[0],q);
  /* u=p, u=q, or u avoids both. In either equality branch, try v and use w
   * only if v is the other forbidden point. */
  Theorem branch[2];
  Symbol h=term(boolean.And,g,up);
  for(unsigned side=0;side<2;++side){
    Symbol base=side?term(boolean.And,term(boolean.And,g,unary(boolean.Not,up)),uq):h;
    Symbol matched=side?q:p,other=side?p:q,vo=eq_value(v[1],other);
    Theorem uSame=logic_and_right(logic_assume(base));
    Theorem notVm=unequal_transport(logic_weaken(base,uv),uSame,same_under(base,v[1]));
    /* Turn matched != v into v != matched. */
    notVm=fol_rewrite(notVm,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(matched,v[1])));
    Theorem cases[2];
    for(unsigned eqcase=0;eqcase<2;++eqcase){
      Symbol local=term(boolean.And,base,eqcase?unary(boolean.Not,vo):vo),point=eqcase?v[1]:v[2];Theorem nm,no;
      if(eqcase){nm=logic_weaken(local,notVm);no=logic_and_right(logic_assume(local));}
      else {
        nm=unequal_transport(logic_weaken(local,uw),logic_weaken(local,uSame),same_under(local,v[2]));
        no=unequal_transport(logic_weaken(local,vw),logic_and_right(logic_assume(local)),same_under(local,v[2]));
        nm=fol_rewrite(nm,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(matched,v[2])));
        no=fol_rewrite(no,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(other,v[2])));
      }
      Theorem inequalities=side?bool_implications_conjoin(no,nm):bool_implications_conjoin(nm,no);
      cases[eqcase]=fol_exists_intro(exists,point,bool_implications_conjoin(logic_weaken(local,members[eqcase?1:2]),inequalities));
    }
    Theorem choice=logic_or_cases(logic_from_truth(base,proof_symm(bool_or_complement(vo))),cases[0],cases[1]);
    if(!side)branch[0]=choice;
    else {
      Symbol outside=term(boolean.And,g,unary(boolean.Not,up)),local=term(boolean.And,outside,unary(boolean.Not,uq));
      Theorem keep=fol_exists_intro(exists,v[0],bool_implications_conjoin(logic_weaken(local,members[0]),bool_implications_conjoin(logic_weaken(local,logic_and_right(logic_assume(outside))),logic_and_right(logic_assume(local)))));
      branch[1]=logic_or_cases(logic_from_truth(outside,proof_symm(bool_or_complement(uq))),choice,keep);
    }
  }
  return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(up))),branch[0],branch[1]);
}

static Theorem conn_star_member(Symbol z,Symbol family,Symbol vertex) {
  Theorem def=topology_opened(require_edge_star(topology_state),family,vertex);
  ThmBody select=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem result=topology_chain(proof_congruence(sets.In,proof_refl(z),def),set_select_membership(z,select.x,select.y));
  result=topology_chain(result,proof_congruence(boolean.And,proof_refl(set_in(z,family)),fol_evaluate(z,select.y)));
  return topology_chain(result,fol_equal(get_thm(result)->f,term(boolean.And,set_in(z,family),set_in(vertex,z))));
}
PROFILE_STATIC_PROOF(grid_two_connected_no_leaves,(void),()) {
  const char *deps[]={"grid-avoiding-joined-first","grid-edge-star-neighbor","grid-edge-distinct","grid-edge-endpoints","grid-edge-vertices","grid-edge-set-incidence"};
  for(unsigned i=0;i<6;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  ConnScopes s;conn_scopes(&s);ThmBody law=conn_law("grid-two-connected-no-leaves");Symbol g=law.x,conn=require_grid_two_connected(topology_state),axis=require_axis_trace(topology_state),avoid=require_grid_avoiding_edge(topology_state);
  Theorem parts=fol_rewrite(logic_assume(g),topology_opened(conn,X,Y));parts=logic_and_right(parts);Theorem family=logic_and_left(parts);parts=logic_and_right(parts);Theorem three=logic_and_left(parts),all=logic_and_right(parts);
  Theorem def=topology_opened(require_grid_edge_no_leaves(topology_state),X,Y);Symbol every=get_thm(def)->f,pair=fol_witness(every,false),v=unary(boolean.P0,pair),e=unary(boolean.P1,pair);
  ThmBody at=topology_application(get_thm(fol_evaluate(pair,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem given=logic_and_right(logic_assume(h)),vertex=logic_and_left(given),member=logic_and_right(given),incidence=fol_rewrite(member,conn_star_member(e,X,v));
  Theorem supportDef=set_bigunion_membership(v,X),support=fol_rewrite_reverse(fol_exists_intro(get_thm(supportDef)->f,e,incidence),supportDef);
  Theorem fvDef=topology_opened(require_grid_family_vertex(topology_state),v,term(boolean.Pair,X,Y));
  Theorem fv=fol_rewrite_reverse(topology_matched(bool_implications_conjoin(vertex,support),get_thm(fvDef)->f),fvDef);
  Theorem neighbor=topology_implication("grid-edge-star-neighbor",term(boolean.Pair,X,v),term(boolean.Pair,Y,e),bool_implications_conjoin(logic_weaken(h,family),bool_implications_conjoin(vertex,member)));
  Symbol u=fol_witness(get_thm(neighbor)->y,true);neighbor=fol_exists_eliminate(neighbor);Theorem oldEdge=logic_and_left(neighbor),oldShape=logic_and_right(neighbor);
  Theorem vu=topology_implication("grid-edge-distinct",term(boolean.Pair,v,u),Y,oldEdge);
  Theorem third=third_vertex(X,Y,v,u,logic_weaken(h,three));Symbol r=fol_witness(get_thm(third)->y,true);third=fol_exists_eliminate(third);
  Theorem rv=logic_and_left(logic_and_right(third)),ru=logic_and_right(logic_and_right(third));
  Theorem path=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,all),term(boolean.Pair,v,term(boolean.Pair,r,u))),bool_implications_conjoin(bool_implications_conjoin(fv,logic_and_left(third)),bool_implications_conjoin(vu,ru)),NULL);
  Theorem vr=fol_rewrite(rv,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(r,v)));
  Theorem first=topology_implication("grid-avoiding-joined-first",term(boolean.Pair,v,r),env(X,Y,u),bool_implications_conjoin(path,vr));
  Symbol z=fol_witness(get_thm(first)->y,true),p=term(boolean.Pair,v,z),newEdge=term(axis,v,z);
  first=fol_rewrite(fol_exists_eliminate(first),topology_opened(avoid,p,env(X,Y,u)));
  Theorem edge=logic_and_left(first),tail=logic_and_right(first),newMember=logic_and_left(tail),notEnds=logic_and_right(tail);
  Theorem hits=topology_implication("grid-edge-endpoints",p,Y,edge);
  Theorem newStar=fol_rewrite_reverse(bool_implications_conjoin(newMember,logic_and_left(hits)),conn_star_member(newEdge,X,v));
  Symbol k=term(boolean.And,h,eq_value(newEdge,e));Theorem equality=logic_and_right(logic_assume(k));
  Theorem oldHits=topology_implication("grid-edge-endpoints",term(boolean.Pair,v,u),Y,oldEdge);
  Theorem uInOld=fol_eq_rewrite_bounded(logic_and_right(oldHits),topology_guarded_argument(sets.In,logic_eq_symmetry(oldShape),u,true),NULL);
  Theorem uInNew=fol_eq_rewrite_bounded(logic_weaken(k,uInOld),topology_guarded_argument(sets.In,logic_eq_symmetry(equality),u,true),NULL);
  Theorem uVertex=logic_and_right(topology_implication("grid-edge-vertices",term(boolean.Pair,v,u),Y,oldEdge));
  Theorem ends=topology_implication("grid-edge-set-incidence",p,term(boolean.Pair,Y,u),bool_implications_conjoin(logic_weaken(k,edge),logic_weaken(k,uVertex)));
  Theorem cases=fol_rewrite(fol_eq_rewrite_bounded(uInNew,ends,NULL),set_upair_membership(u,v,z)),answers[2];
  Symbol endpoint[]={v,z};Theorem denied[]={logic_and_left(notEnds),logic_and_right(notEnds)};
  for(unsigned i=0;i<2;++i){Symbol local=term(boolean.And,k,eq_value(u,endpoint[i]));answers[i]=logic_contradiction(logic_eq_symmetry(logic_and_right(logic_assume(local))),logic_weaken(local,denied[i]),boolean.False);}
  Theorem different=topology_negate_after_contradiction(logic_or_cases(cases,answers[0],answers[1]));
  Theorem out=fol_exists_intro(at.y,newEdge,bool_implications_conjoin(newStar,different));
  out=fol_rewrite_reverse(fol_all_intro(every,logic_curry(out)),def);
  conn_end(&s);return out;
}

PROFILE_STATIC_PROOF(grid_two_connected_cycle,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("grid-two-connected-no-leaves"));
  require_topology_theorem(topology_state,jordan_challenge("grid-edge-no-leaves-cycle"));
  ConnScopes s;conn_scopes(&s);ThmBody law=conn_law("grid-two-connected-cycle");Symbol g=law.x;
  Theorem parts=fol_rewrite(logic_assume(g),topology_opened(require_grid_two_connected(topology_state),X,Y)),finite=logic_and_left(parts);parts=logic_and_right(parts);
  Theorem family=logic_and_left(parts),three=logic_and_left(logic_and_right(parts));
  Symbol t=fol_witness(get_thm(three)->y,true),v=unary(boolean.P0,t);
  Theorem vertex=logic_and_left(fol_exists_eliminate(three));
  vertex=fol_rewrite(vertex,topology_opened(require_grid_family_vertex(topology_state),v,term(boolean.Pair,X,Y)));
  Theorem ex=fol_rewrite(logic_and_right(vertex),set_bigunion_membership(v,X));Symbol edge=fol_witness(get_thm(ex)->y,true);
  Theorem nonempty=set_member_nonempty(X,edge,logic_and_left(fol_exists_eliminate(ex)));
  Theorem noLeaves=topology_implication("grid-two-connected-no-leaves",X,Y,logic_assume(g));
  Theorem result=topology_implication("grid-edge-no-leaves-cycle",X,Y,bool_implications_conjoin(finite,bool_implications_conjoin(nonempty,bool_implications_conjoin(family,noLeaves))));
  conn_end(&s);return result;
}

#include "ears.inc"
#include "pruning.inc"
#include "surrounding.inc"
#include "marked-cuts.inc"
#include "marked-replacement.inc"
#include "chain.inc"
#include "chain-cuts.inc"
#include "chain-separator.inc"
#include "chain-gluing.inc"
#include "chain-induction.inc"

TopologyDerivation topology_two_connected_derivation(const char *name) {
  if(!strcmp(name,"grid-chain-connected"))return grid_chain_connected;
  if(!strcmp(name,"grid-chain-nontrapping"))return grid_chain_nontrapping;
  if(!strcmp(name,"grid-two-connected-shared-edge"))return grid_two_connected_shared_edge;
  if(!strcmp(name,"grid-three-family-nontrapping"))return grid_three_family_nontrapping;
  if(!strcmp(name,"grid-cycle-separated-bridge"))return grid_cycle_separated_bridge;
  if(!strcmp(name,"grid-two-connected-joined"))return grid_two_connected_joined;
  if(!strcmp(name,"grid-cycle-separator-contacts"))return grid_cycle_separator_contacts;
  if(!strcmp(name,"grid-edge-label-congruence"))return grid_edge_label_congruence;
  if(!strcmp(name,"grid-joined-class-transport"))return grid_joined_class_transport;
  if(!strcmp(name,"grid-cycle-two-edge-cut"))return grid_cycle_two_edge_cut;
  if(!strcmp(name,"grid-trapping-cycle-minimum"))return grid_trapping_cycle_minimum;
  if(!strcmp(name,"grid-cycle-bridge-decrease"))return grid_cycle_bridge_decrease;
  if(!strcmp(name,"three-cycle-trapped-cover"))return three_cycle_trapped_cover;
  if(!strcmp(name,"grid-marked-edge-crosscut"))return grid_marked_edge_crosscut;
  if(!strcmp(name,"grid-walk-family-edges"))return grid_walk_family_edges;
  if(!strcmp(name,"grid-component-crosscut"))return grid_component_crosscut;
  if(!strcmp(name,"walk-boundary-vertices"))return walk_boundary_vertices;
  if(!strcmp(name,"grid-family-edge-joined"))return grid_family_edge_joined;
  if(!strcmp(name,"grid-component-shortest-bridge"))return grid_component_shortest_bridge;
  if(!strcmp(name,"grid-family-joined-symmetric"))return grid_family_joined_symmetric;
  if(!strcmp(name,"simple-walk-split"))return simple_walk_split;
  if(!strcmp(name,"grid-family-joined-reflexive"))return grid_family_joined_reflexive;
  if(!strcmp(name,"grid-family-joined-transitive"))return grid_family_joined_transitive;
  if(!strcmp(name,"grid-avoiding-joined-reflexive"))return grid_avoiding_joined_reflexive;
  if(!strcmp(name,"grid-avoiding-joined-transitive"))return grid_avoiding_joined_transitive;
  if(!strcmp(name,"grid-avoiding-joined-monotone"))return grid_avoiding_joined_monotone;
  if(!strcmp(name,"grid-family-vertex-union"))return grid_family_vertex_union;
  if(!strcmp(name,"grid-two-connected-union"))return grid_two_connected_union;
  if(!strcmp(name,"grid-avoiding-joined-first"))return grid_avoiding_joined_first;
  if(!strcmp(name,"grid-two-connected-no-leaves"))return grid_two_connected_no_leaves;
  if(!strcmp(name,"grid-two-connected-cycle"))return grid_two_connected_cycle;
  if(!strcmp(name,"grid-edge-barrier-sides"))return grid_edge_barrier_sides;
  if(!strcmp(name,"grid-prune-geometry"))return grid_prune_geometry;
  if(!strcmp(name,"grid-polygon-two-connected"))return grid_polygon_two_connected;
  if(!strcmp(name,"grid-avoiding-joined-symmetric"))return grid_avoiding_joined_symmetric;
  if(!strcmp(name,"grid-walk-first-contact-exterior"))return grid_walk_first_contact_exterior;
  if(!strcmp(name,"grid-prune-access"))return grid_prune_access;
  if(!strcmp(name,"grid-interior-pruning"))return grid_interior_pruning;
  if(!strcmp(name,"grid-theta-trapped-cycle"))return grid_theta_trapped_cycle;
  if(!strcmp(name,"grid-two-connected-cycle-reduction"))return grid_two_connected_cycle_reduction;
  if(!strcmp(name,"grid-two-connected-surrounding"))return grid_two_connected_surrounding;
  if(!strcmp(name,"simple-grid-walk-geometry"))return simple_grid_walk_geometry;
  if(!strcmp(name,"grid-prune-edge"))return grid_prune_edge;
  if(!strcmp(name,"grid-edge-core"))return grid_edge_core;
  if(!strcmp(name,"walk-first-hit-index"))return walk_first_hit_index;
  if(!strcmp(name,"grid-edge-external-contact"))return grid_edge_external_contact;
  if(!strcmp(name,"grid-walk-first-contact"))return grid_walk_first_contact;
  if(!strcmp(name,"grid-two-connected-ear"))return grid_two_connected_ear;
  return NULL;
}
