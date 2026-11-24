#include "prover/topology/internal.h"
#include "definitions/jordan/embeddings.h"
#include "definitions/jordan/crosscuts.h"
#include "definitions/lists.h"
#include <stdlib.h>

/* The fixed graph selects checked incidence proofs, never geometric facts.
 * Composite paths retain their trace equations so all intersection reasoning
 * reduces to the same cached nine-edge incidence table. */
typedef struct EmbeddingPath EmbeddingPath;
struct EmbeddingPath {
  Symbol w,trace,count; unsigned first,last,edge; int kind;
  Theorem simple,valid,natural,edges,start,end,trace_eq,nonzero;
  EmbeddingPath *left,*right;
};
typedef struct {
  Symbol g,grid,family,index[3],point[6],edge_body;
  Theorem bounds[3],index_apart[3][3],apart[6][6],typed[6],all_edges,contacts,contact[9][9];
  EmbeddingPath paths[18]; unsigned used;
} Embedding;
static Theorem em_match(Theorem t,Symbol p){return fol_align_conclusion_bounded(t,p,NULL);}
static Theorem em_not_congruence(Theorem eq){return fol_predicate_congruence(eq,unary(boolean.Not,context.Bvar0));}
static Theorem em_unequal(Embedding *v,unsigned i,unsigned j) {
  if(v->apart[i][j])return v->apart[i][j];
  return v->apart[i][j]=fol_rewrite(v->apart[j][i],proof_diagonal_congruence(boolean.Not,eq_symmetric_values(v->point[j],v->point[i])));
}
static Theorem em_index_unequal(Embedding *v,unsigned i,unsigned j) {
  if(v->index_apart[i][j])return v->index_apart[i][j];
  if(i>j)return v->index_apart[i][j]=fol_rewrite(em_index_unequal(v,j,i),proof_diagonal_congruence(boolean.Not,eq_symmetric_values(v->index[j],v->index[i])));
  Symbol a=v->index[i],b=v->index[j],h=term(boolean.And,v->g,eq_value(a,b));
  Theorem member;
  if(j==1)member=fol_rewrite(logic_from_truth(h,proof_equation(proof_symm(set_singleton_contains(a)))),proof_congruence(sets.In,proof_refl(a),proof_symm(set_truth())));
  else {
    Theorem hit=logic_from_truth(h,proof_equation(eq_reflexive(a)));
    hit=logic_or_intro(hit,eq_value(a,v->index[1-i]),i==1);
    member=fol_rewrite_reverse(hit,set_upair_membership(a,v->index[0],v->index[1]));
    member=fol_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(a),topology_opened(sets.Two,X,Y)));
  }
  Theorem self=fol_eq_rewrite_bounded(member,topology_guarded_argument(sets.In,logic_and_right(logic_assume(h)),b,false),NULL);
  Theorem no=logic_from_truth(h,topology_walk_set_truth("membership-irreflexive",b,b));
  return v->index_apart[i][j]=topology_negate_after_contradiction(logic_contradiction(self,no,boolean.False));
}
static void em_finish(EmbeddingPath *p) {
  p->trace=unary(require_walk_trace(topology_state),p->w);p->count=topology_walk_count(p->w);
  p->valid=logic_and_left(fol_rewrite(p->simple,topology_opened(require_vertex_simple_walk(topology_state),p->w,p->w)));
  p->natural=logic_and_left(fol_rewrite(p->valid,topology_walk_structure(p->w)));
}
static EmbeddingPath *em_new(Embedding *v,unsigned first,unsigned last,int kind) {
  if(v->used==18){fputs("K33 path table exhausted\n",stderr);exit(1);}
  EmbeddingPath *p=&v->paths[v->used++];p->first=first;p->last=last;p->kind=kind;return p;
}
static Theorem em_nonzero(Embedding *v,EmbeddingPath *p) {
  if(p->nonzero)return p->nonzero;
  Theorem eq=topology_equal_chain(topology_guarded_argument(equality_axioms.Eq,p->start,unary(require_walk_end(topology_state),p->w),false),topology_guarded_argument(equality_axioms.Eq,p->end,v->point[p->first],true));
  Theorem different=fol_eq_rewrite_bounded(em_unequal(v,p->first,p->last),em_not_congruence(logic_eq_symmetry(eq)),NULL);
  return p->nonzero=topology_implication("walk-distinct-endpoints-nonzero",p->w,p->w,different);
}
static void em_indices(Embedding *v) {
  Symbol g=v->g,three=unary(require_successor(topology_state),sets.Two);
  for(unsigned i=0;i<3;++i) {
    Theorem hit;
    if(i==2)hit=logic_or_intro(logic_from_truth(g,proof_equation(eq_reflexive(sets.Two))),set_in(sets.Two,sets.Two),true);
    else {
      hit=logic_or_intro(logic_from_truth(g,proof_equation(eq_reflexive(v->index[i]))),eq_value(v->index[i],v->index[1-i]),i==1);
      hit=fol_rewrite_reverse(hit,set_upair_membership(v->index[i],boolean.False,boolean.True));
      hit=fol_rewrite_reverse(hit,proof_congruence(sets.In,proof_refl(v->index[i]),topology_opened(sets.Two,X,Y)));
      hit=logic_or_intro(hit,eq_value(v->index[i],sets.Two),false);
    }
    v->bounds[i]=fol_rewrite_reverse(hit,topology_exact_truth(topology_walk_set_truth("successor-membership",sets.Two,v->index[i])));
    v->bounds[i]=em_match(v->bounds[i],set_in(v->index[i],three));
  }
}
static void em_prepare(Embedding *v,Symbol g,bool grid) {
  memset(v,0,sizeof(*v));v->g=g;v->grid=unary(boolean.P0,Y);v->family=grid?unary(boolean.P1,Y):Y;
  v->index[0]=boolean.False;v->index[1]=boolean.True;v->index[2]=sets.Two;
  Symbol at=require_graph_apply(topology_state);
  v->edge_body=term(require_grid_edge(topology_state),context.Bvar0,ctx_lift(v->grid));
  Theorem input=fol_rewrite(logic_assume(g),topology_opened(grid?require_grid_k33(topology_state):require_k33_embedding(topology_state),X,Y));
  Theorem vertices=fol_rewrite(logic_and_left(input),topology_opened(require_k33_vertices(topology_state),X,X));
  for(unsigned i=0;i<6;++i)v->point[i]=term(at,i<3?boolean.P0:boolean.P1,v->index[i%3]);
  for(unsigned i=0;i<6;++i){
    v->typed[i]=logic_extract(get_thm(vertices)->y,set_in(v->point[i],require_complex_set(topology_state)));
    v->typed[i]=bool_implication_transitive(vertices,v->typed[i]);
    for(unsigned j=0;j<i;++j)v->apart[j][i]=bool_implication_transitive(vertices,logic_extract(get_thm(vertices)->y,unary(boolean.Not,eq_value(v->point[j],v->point[i]))));
  }
  Theorem tail=logic_and_right(logic_and_right(input));v->all_edges=logic_and_left(tail);v->contacts=logic_and_right(tail);
  em_indices(v);
  for(unsigned i=0;i<3;++i)for(unsigned j=0;j<3;++j) {
    EmbeddingPath *p=em_new(v,i,3+j,0);p->edge=3*i+j;p->w=term(at,v->family,term(boolean.Pair,v->index[i],v->index[j]));
    Theorem facts=fol_apply_bounded(fol_all_eliminate(v->all_edges,term(boolean.Pair,v->index[i],v->index[j])),bool_implications_conjoin(v->bounds[i],v->bounds[j]),NULL);
    if(grid){p->edges=logic_and_right(facts);facts=logic_and_left(facts);}
    p->simple=logic_and_left(facts);facts=logic_and_right(facts);p->start=logic_and_left(facts);p->end=logic_and_right(facts);
    if(grid)em_finish(p);else p->trace=unary(require_curve_image(topology_state),p->w);
  }
}
static Theorem em_contact_law(Embedding *v,unsigned e,unsigned d) {
  if(v->contact[e][d])return v->contact[e][d];
  unsigned i=e/3,j=e%3,k=d/3,l=d%3;
  Theorem bounds=bool_implications_conjoin(bool_implications_conjoin(v->bounds[i],v->bounds[j]),bool_implications_conjoin(v->bounds[k],v->bounds[l]));
  Symbol same=term(boolean.And,eq_value(v->index[i],v->index[k]),eq_value(v->index[j],v->index[l])),h=term(boolean.And,v->g,same);
  Theorem equal=i!=k?logic_and_left(logic_and_right(logic_assume(h))):logic_and_right(logic_and_right(logic_assume(h)));
  Theorem no=logic_weaken(h,i!=k?em_index_unequal(v,i,k):em_index_unequal(v,j,l));
  Theorem different=topology_negate_after_contradiction(logic_contradiction(equal,no,boolean.False));
  Symbol pair=term(boolean.Pair,term(boolean.Pair,v->index[i],v->index[j]),term(boolean.Pair,v->index[k],v->index[l]));
  return v->contact[e][d]=fol_apply_bounded(fol_all_eliminate(v->contacts,pair),bool_implications_conjoin(bounds,different),NULL);
}
static Symbol em_target(Embedding *v,const unsigned *ids,unsigned n) {
  return n==0?boolean.False:(n==1?set_singleton(v->point[ids[0]]):set_upair(v->point[ids[0]],v->point[ids[1]]));
}
static Theorem em_allowed(Embedding *v,Symbol x,unsigned id,Theorem eq,const unsigned *ids,unsigned n) {
  if(n==1&&id==ids[0])return fol_rewrite_reverse(eq,set_singleton_membership(x,v->point[id]));
  if(n==2&&(id==ids[0]||id==ids[1]))return fol_rewrite_reverse(logic_or_intro(eq,eq_value(x,v->point[ids[id==ids[0]?1:0]]),id==ids[1]),set_upair_membership(x,v->point[ids[0]],v->point[ids[1]]));
  fputs("K33 incidence: requested target omits a shared endpoint\n",stderr);exit(1);
}
static Theorem em_contact(Embedding *v,EmbeddingPath *a,EmbeddingPath *b,Symbol x,Theorem am,Theorem bm,const unsigned *ids,unsigned n) {
  Symbol h=get_thm(am)->x;
  if(a->kind==1){am=fol_eq_rewrite_bounded(am,topology_guarded_argument(sets.In,logic_weaken(h,a->trace_eq),x,true),NULL);return em_contact(v,a->left,b,x,am,bm,ids,n);}
  if(b->kind==1){bm=fol_eq_rewrite_bounded(bm,topology_guarded_argument(sets.In,logic_weaken(h,b->trace_eq),x,true),NULL);return em_contact(v,a,b->left,x,am,bm,ids,n);}
  if(a->kind==2) {
    Theorem hit=fol_eq_rewrite_bounded(am,topology_guarded_argument(sets.In,logic_weaken(h,a->trace_eq),x,true),NULL);
    Theorem cases=fol_rewrite(hit,set_union2_membership(x,a->left->trace,a->right->trace)),out[2];EmbeddingPath *child[]={a->left,a->right};
    for(unsigned i=0;i<2;++i){Symbol local=term(boolean.And,h,set_in(x,child[i]->trace));out[i]=em_contact(v,child[i],b,x,logic_and_right(logic_assume(local)),logic_weaken(local,bm),ids,n);}
    return logic_or_cases(cases,out[0],out[1]);
  }
  if(b->kind==2)return em_contact(v,b,a,x,bm,am,ids,n);
  if(a->edge==b->edge){fputs("K33 incidence: self contact\n",stderr);exit(1);}
  Symbol meet=term(require_intersection(topology_state),a->trace,b->trace),endsA=set_upair(v->point[a->first],v->point[a->last]),endsB=set_upair(v->point[b->first],v->point[b->last]),ends=term(require_intersection(topology_state),endsA,endsB);
  Theorem both=fol_rewrite_reverse(bool_implications_conjoin(am,bm),set_intersection_membership(x,a->trace,b->trace));
  Theorem at=topology_subset_member(x,meet,ends,logic_weaken(h,em_contact_law(v,a->edge,b->edge)),em_match(both,set_in(x,meet)));
  both=fol_rewrite(at,set_intersection_membership(x,endsA,endsB));
  Theorem ac=fol_rewrite(logic_and_left(both),set_upair_membership(x,v->point[a->first],v->point[a->last])),bc=fol_rewrite(logic_and_right(both),set_upair_membership(x,v->point[b->first],v->point[b->last]));
  unsigned ai[]={a->first,a->last},bi[]={b->first,b->last};Theorem branches[2];
  for(unsigned i=0;i<2;++i){
    Symbol local=term(boolean.And,h,eq_value(x,v->point[ai[i]]));Theorem ea=logic_and_right(logic_assume(local));
    Theorem answers[2];
    for(unsigned j=0;j<2;++j){Symbol inner=term(boolean.And,local,eq_value(x,v->point[bi[j]]));Theorem eb=logic_and_right(logic_assume(inner));
      if(ai[i]==bi[j])answers[j]=em_allowed(v,x,ai[i],logic_weaken(inner,ea),ids,n);
      else {Theorem clash=topology_equal_chain(logic_eq_symmetry(logic_weaken(inner,ea)),eb);answers[j]=logic_contradiction(clash,logic_weaken(inner,em_unequal(v,ai[i],bi[j])),set_in(x,em_target(v,ids,n)));}
    }
    branches[i]=logic_or_cases(logic_weaken(local,bc),answers[0],answers[1]);
  }
  return logic_or_cases(ac,branches[0],branches[1]);
}
static Theorem em_intersection(Embedding *v,EmbeddingPath *a,EmbeddingPath *b,const unsigned *ids,unsigned n) {
  Symbol meet=term(require_intersection(topology_state),a->trace,b->trace),target=em_target(v,ids,n),x=set_subset_witness(meet,target),h=term(boolean.And,v->g,set_in(x,meet));
  Theorem both=fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(x,a->trace,b->trace));
  return set_subset_intro(meet,target,logic_curry(em_contact(v,a,b,x,logic_and_left(both),logic_and_right(both),ids,n)));
}
static EmbeddingPath *em_reverse(Embedding *v,EmbeddingPath *a) {
  EmbeddingPath *p=em_new(v,a->last,a->first,1);p->left=a;p->w=unary(require_reverse_walk(topology_state),a->w);
  p->simple=topology_implication("reverse-walk-simple",a->w,a->w,a->simple);
  p->edges=topology_implication("reverse-grid-walk-edges",a->w,v->grid,bool_implications_conjoin(a->natural,a->edges));
  Theorem ends=topology_implication("reverse-walk-endpoints",a->w,a->w,a->natural);
  p->start=topology_equal_chain(logic_and_left(ends),a->end);p->end=topology_equal_chain(logic_and_right(ends),a->start);
  p->trace_eq=topology_implication("reverse-walk-trace",a->w,a->w,a->valid);em_finish(p);return p;
}
static EmbeddingPath *em_concat(Embedding *v,EmbeddingPath *a,EmbeddingPath *b) {
  EmbeddingPath *p=em_new(v,a->first,b->last,2);p->left=a;p->right=b;p->w=term(require_concat_walk(topology_state),a->w,b->w);
  Theorem same=topology_equal_chain(a->end,logic_eq_symmetry(b->start)),only=em_intersection(v,a,b,&a->last,1);
  only=fol_eq_rewrite_bounded(only,fol_predicate_congruence(logic_eq_symmetry(a->end),term(sets.Subset,ctx_lift(term(require_intersection(topology_state),a->trace,b->trace)),unary(sets.Singleton,context.Bvar0))),NULL);
  p->simple=topology_implication("concat-walk-simple",a->w,b->w,bool_implications_conjoin(bool_implications_conjoin(a->simple,b->simple),bool_implications_conjoin(same,only)));
  p->edges=topology_implication("concat-walk-edges",term(boolean.Pair,a->w,b->w),v->edge_body,bool_implications_conjoin(bool_implications_conjoin(a->natural,b->natural),bool_implications_conjoin(same,bool_implications_conjoin(a->edges,b->edges))));
  p->start=topology_equal_chain(topology_implication("concat-walk-start",a->w,b->w,same),a->start);
  p->end=topology_equal_chain(logic_from_truth(v->g,topology_truth("concat-walk-end",a->w,b->w)),b->end);
  p->trace_eq=topology_implication("concat-walk-trace",a->w,b->w,bool_implications_conjoin(bool_implications_conjoin(a->valid,b->valid),same));em_finish(p);return p;
}
static Theorem em_endpoint(Embedding *v,EmbeddingPath *p,bool last) {
  Theorem hit=last?topology_implication("walk-end-in-trace",p->w,p->w,p->valid):logic_from_truth(v->g,topology_truth("walk-start-in-trace",p->w,p->w));
  return fol_eq_rewrite_bounded(hit,topology_guarded_argument(sets.In,last?p->end:p->start,p->trace,false),NULL);
}
static Theorem em_connected(Embedding *v,EmbeddingPath *p) {
  Theorem ex=topology_implication("simple-grid-walk-arc",p->w,v->grid,bool_implications_conjoin(p->simple,bool_implications_conjoin(p->edges,em_nonzero(v,p))));
  Symbol f=fol_witness(get_thm(ex)->y,true);Theorem arc=fol_exists_eliminate(ex),parts=fol_rewrite(arc,topology_opened(require_walk_arc(topology_state),f,p->w));
  Theorem ar=logic_and_left(parts),image=logic_and_right(logic_and_right(parts));
  Theorem continuous=logic_and_left(fol_rewrite(ar,topology_opened(require_plane_arc(topology_state),f,f)));
  Symbol im=unary(require_curve_image(topology_state),f),path=require_path_in(topology_state);
  Theorem in=fol_rewrite_reverse(bool_implications_conjoin(continuous,logic_from_truth(v->g,set_subset_reflexive(im))),topology_opened(path,f,im));
  Theorem connected=topology_implication("path-image-connected",f,im,in);
  return fol_eq_rewrite_bounded(connected,fol_predicate_congruence(image,unary(require_plane_connected(topology_state),context.Bvar0)),NULL);
}
static Theorem em_interior_member(Symbol x,Symbol w) {
  Symbol trace=unary(require_walk_trace(topology_state),w),ends=set_upair(unary(require_walk_start(topology_state),w),unary(require_walk_end(topology_state),w));
  Theorem def=topology_opened(require_walk_interior(topology_state),w,w);
  Theorem explicit=fol_equal(get_thm(def)->f,set_difference(trace,ends));
  return topology_chain(proof_congruence(sets.In,proof_refl(x),topology_chain(def,explicit)),set_difference_membership(x,trace,ends));
}
static Theorem em_marked(Embedding *v,EmbeddingPath *p,unsigned idx,Theorem hit) {
  Symbol x=v->point[idx],a=unary(require_walk_start(topology_state),p->w),b=unary(require_walk_end(topology_state),p->w);
  Theorem first=fol_eq_rewrite_bounded(em_unequal(v,idx,p->first),em_not_congruence(topology_guarded_argument(equality_axioms.Eq,logic_eq_symmetry(p->start),x,true)),NULL);
  Theorem last=fol_eq_rewrite_bounded(em_unequal(v,idx,p->last),em_not_congruence(topology_guarded_argument(equality_axioms.Eq,logic_eq_symmetry(p->end),x,true)),NULL);
  Theorem away=fol_rewrite_reverse(bool_implications_conjoin(first,last),bool_not_or(eq_value(x,a),eq_value(x,b)));
  away=fol_rewrite_reverse(away,proof_diagonal_congruence(boolean.Not,set_upair_membership(x,a,b)));
  return fol_rewrite_reverse(bool_implications_conjoin(hit,away),em_interior_member(x,p->w));
}
static Theorem em_apart(Embedding *v,EmbeddingPath *p,EmbeddingPath *a,EmbeddingPath *b) {
  Symbol target=set_union2(a->trace,b->trace);Theorem def=set_disjoint_definition(p->trace,target);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,v->g,at.x),k=term(boolean.And,h,set_in(x,target));
  Theorem cases=fol_rewrite(logic_and_right(logic_assume(k)),set_union2_membership(x,a->trace,b->trace)),branches[2];EmbeddingPath *others[]={a,b};
  for(unsigned j=0;j<2;++j){Symbol local=term(boolean.And,k,set_in(x,others[j]->trace));
    Theorem result=em_contact(v,p,others[j],x,em_match(logic_weaken(local,logic_and_right(logic_assume(h))),set_in(x,p->trace)),logic_and_right(logic_assume(local)),NULL,0);
    branches[j]=fol_rewrite(result,set_empty(x));
  }
  Theorem no=topology_negate_after_contradiction(logic_or_cases(cases,branches[0],branches[1]));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(em_match(no,at.y))),def);
}
static Theorem em_not_union(Symbol x,Symbol a,Symbol b,Theorem na,Theorem nb) {
  Theorem both=fol_rewrite_reverse(bool_implications_conjoin(na,nb),bool_not_or(set_in(x,a),set_in(x,b)));
  return fol_rewrite_reverse(both,proof_diagonal_congruence(boolean.Not,set_union2_membership(x,a,b)));
}
static Theorem em_align(Theorem fact,Symbol target) {
  TheoryNode node=theory_node(target);
  if(node.definition){ThmBody def=*get_thm(node.definition);if(def.f==boolean.And){
    Theorem a=em_align(logic_and_left(fact),def.x),b=em_align(logic_and_right(fact),def.y);return bool_implications_conjoin(a,b);
  }}return em_match(fact,target);
}
PROFILE_STATIC_PROOF(grid_k33_family_obstruction,(void),()) {
  const char *deps[]={"nonempty-three-arcs-grid-connected-obstruction","walk-start-in-trace","walk-end-in-trace","walk-distinct-endpoints-nonzero","reverse-walk-simple","reverse-grid-walk-edges","reverse-walk-endpoints","reverse-walk-trace","concat-walk-simple","concat-walk-edges","concat-walk-start","concat-walk-end","concat-walk-trace","simple-grid-walk-arc","path-image-connected"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *sd[]={"successor-membership","membership-irreflexive"};for(unsigned i=0;i<2;++i)require_set_theory_theorem(topology_state,set_theory_challenge(sd[i]));
  FolFold base[12];topology_uniform_scopes(base);
  FolOperator ops[]={
    {require_grid_k33(topology_state),0,-1},{require_k33_vertices(topology_state),0,1},
    {require_graph_apply(topology_state),0,-1},{require_concat_walk(topology_state),0,-1},
    {require_reverse_walk(topology_state),0,1},{require_vertex_simple_walk(topology_state),0,1},
    {require_rectilinear_walk(topology_state),0,1},{require_walk_trace(topology_state),0,1},
    {require_walk_start(topology_state),0,1},{require_walk_end(topology_state),0,1},
    {require_walk_count(topology_state),0,1},{require_walk_edges(topology_state),2,-1},
    {require_grid_edge(topology_state),0,-1},{require_walk_interior(topology_state),0,1},
    {require_plane_connected(topology_state),0,1},{require_walk_arc(topology_state),0,-1},
    {require_plane_arc(topology_state),0,1},{require_curve_image(topology_state),0,1},
    {require_path_in(topology_state),0,-1},{require_plane_complement(topology_state),0,1},
    {require_is_list(topology_state),0,1},{require_function_domain(topology_state),0,1},
    {require_function(topology_state),0,1},{require_successor(topology_state),0,1},
    {require_intersection(topology_state),0,-1},{sets.Disjoint,0,-1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Symbol g=term(require_grid_k33(topology_state),X,Y);Embedding v;
  proof_profile_enter("K33 labelled incidence");em_prepare(&v,g,true);proof_profile_leave();
  EmbeddingPath *arms[3];Theorem marked[3],shape[3],outside[3];
  proof_profile_enter("K33 family arms");
  for(unsigned j=0;j<3;++j){
    EmbeddingPath *reverse=em_reverse(&v,&v.paths[3+j]),*joined=em_concat(&v,&v.paths[j],reverse);
    Theorem hit=fol_rewrite_reverse(logic_or_intro(em_endpoint(&v,&v.paths[j],true),set_in(v.point[3+j],reverse->trace),false),set_union2_membership(v.point[3+j],v.paths[j].trace,reverse->trace));
    hit=fol_eq_rewrite_bounded(hit,topology_guarded_argument(sets.In,logic_eq_symmetry(joined->trace_eq),v.point[3+j],true),NULL);
    arms[j]=j?em_reverse(&v,joined):joined;
    if(j)hit=fol_eq_rewrite_bounded(hit,topology_guarded_argument(sets.In,logic_eq_symmetry(arms[j]->trace_eq),v.point[3+j],true),NULL);
    marked[j]=em_marked(&v,arms[j],3+j,hit);
    shape[j]=bool_implications_conjoin(arms[j]->simple,bool_implications_conjoin(arms[j]->edges,em_nonzero(&v,arms[j])));
    EmbeddingPath *other=&v.paths[6+(j+1)%3];Symbol h=term(boolean.And,g,set_in(v.point[2],arms[j]->trace));
    Theorem impossible=em_contact(&v,arms[j],other,v.point[2],logic_and_right(logic_assume(h)),logic_weaken(h,em_endpoint(&v,other,false)),NULL,0);
    outside[j]=topology_negate_after_contradiction(fol_rewrite(impossible,set_empty(v.point[2])));
  }
  proof_profile_leave();
  proof_profile_enter("K33 family contacts");
  Theorem joins[2],only[3],links[3];unsigned left[]={0,0,1},right[]={1,2,2},hubs[]={0,1};
  for(unsigned j=0;j<2;++j)joins[j]=bool_implications_conjoin(topology_equal_chain(arms[0]->end,logic_eq_symmetry(arms[j+1]->start)),topology_equal_chain(arms[j+1]->end,logic_eq_symmetry(arms[0]->start)));
  Theorem ends=topology_equal_chain(fol_object_congruence(arms[0]->start,term(sets.Upair,context.Bvar0,ctx_lift(unary(require_walk_end(topology_state),arms[0]->w)))),fol_object_congruence(arms[0]->end,term(sets.Upair,ctx_lift(v.point[0]),context.Bvar0)));
  for(unsigned j=0;j<3;++j){
    only[j]=em_intersection(&v,arms[left[j]],arms[right[j]],hubs,2);
    only[j]=fol_eq_rewrite_bounded(only[j],topology_guarded_argument(sets.Subset,logic_eq_symmetry(ends),term(require_intersection(topology_state),arms[left[j]]->trace,arms[right[j]]->trace),true),NULL);
    unsigned a=j==0?1:0,b=j==2?1:2;EmbeddingPath *p=&v.paths[6+j];
    Theorem connected=em_connected(&v,p),members=bool_implications_conjoin(em_endpoint(&v,p,false),em_endpoint(&v,p,true)),apart=em_apart(&v,p,arms[a],arms[b]);
    links[j]=bool_implications_conjoin(connected,bool_implications_conjoin(members,apart));
  }
  Theorem no=em_not_union(v.point[2],arms[1]->trace,arms[2]->trace,outside[1],outside[2]);
  no=em_not_union(v.point[2],arms[0]->trace,set_union2(arms[1]->trace,arms[2]->trace),outside[0],no);
  Theorem external=fol_rewrite_reverse(bool_implications_conjoin(v.typed[2],no),topology_complement_member(v.point[2],set_union2(arms[0]->trace,set_union2(arms[1]->trace,arms[2]->trace))));
  Theorem geometry=bool_implications_conjoin(bool_implications_conjoin(shape[0],bool_implications_conjoin(shape[1],shape[2])),bool_implications_conjoin(bool_implications_conjoin(joins[0],joins[1]),bool_implications_conjoin(only[0],bool_implications_conjoin(only[1],only[2]))));
  Theorem premise=bool_implications_conjoin(bool_implications_conjoin(geometry,bool_implications_conjoin(bool_implications_conjoin(marked[0],bool_implications_conjoin(marked[1],marked[2])),external)),bool_implications_conjoin(links[0],bool_implications_conjoin(links[1],links[2])));
  Symbol ws=term(boolean.Pair,arms[0]->w,term(boolean.Pair,arms[1]->w,arms[2]->w)),marks=term(boolean.Pair,v.point[3],term(boolean.Pair,v.point[4],v.point[5])),sets=term(boolean.Pair,v.paths[6].trace,term(boolean.Pair,v.paths[7].trace,v.paths[8].trace));
  Symbol data=term(boolean.Pair,v.grid,term(boolean.Pair,v.point[2],term(boolean.Pair,marks,sets)));
  Theorem law=topology_truth("nonempty-three-arcs-grid-connected-obstruction",ws,data);ThmBody imp=topology_application(get_thm(law)->f,boolean.Impl);
  Theorem result=bool_implication_transitive(em_align(premise,imp.x),proof_as_application(law,boolean.Impl,imp.x,imp.y));
  proof_profile_leave();fol_operators_end(folds,sizeof(ops)/sizeof(*ops));topology_uniform_end(base);return result;
}
#include "embedding-collars.inc"
#include "embedding-trimming.inc"
#include "network-assignment.inc"
#include "network-sets.inc"
#include "network-geometry.inc"
#include "network-assembly.inc"
#include "network-corridors.inc"
#include "rectilinear-realization.inc"
#include "grid-realization.inc"
#include "six-stars.inc"
#include "embedding-assembly.inc"
/* The realization witness has exactly the checked grid consumer's contract. */
static Theorem continuous_k33_obstruction(void) {
  require_topology_theorem(topology_state,jordan_challenge("k33-grid-realization"));
  require_topology_theorem(topology_state,jordan_challenge("grid-k33-family-obstruction"));
  FolFold base[12],folds[2];topology_uniform_scopes(base);
  FolOperator ops[]={{require_k33_embedding(topology_state),0,2},
                     {require_grid_k33(topology_state),0,2}};
  fol_operators_begin(folds,2,ops);
  ThmBody goal=cc_law("continuous-k33-obstruction");
  Theorem existence=topology_implication("k33-grid-realization",X,Y,logic_assume(goal.x));
  Symbol witness=fol_witness(get_thm(existence)->y,true);
  Theorem realized=fol_exists_eliminate(existence);
  Theorem result=topology_implication("grid-k33-family-obstruction",X,witness,realized);
  fol_operators_end(folds,2);topology_uniform_end(base);
  return result;
}
TopologyDerivation topology_embeddings_derivation(const char *name) {
  if(!strcmp(name,"six-stars-k33-embedding"))return six_stars_k33_embedding;
  if(!strcmp(name,"continuous-k33-obstruction"))return continuous_k33_obstruction;
  if(!strcmp(name,"k33-grid-realization"))return k33_grid_realization;
  if(!strcmp(name,"k33-rectilinear-realization"))return k33_rectilinear_realization;
  if(!strcmp(name,"k33-disjoint-corridors"))return k33_disjoint_corridors;
  if(!strcmp(name,"k33-straight-ended-network"))return k33_straight_ended_network;
  if(!strcmp(name,"k33-fan-assignment"))return k33_fan_assignment;
  if(!strcmp(name,"k33-trimmed-middles"))return k33_trimmed_middles_exist;
  if(!strcmp(name,"arc-remote-halves"))return arc_remote_halves;
  if(!strcmp(name,"k33-vertex-avoidance"))return k33_vertex_avoidance;
  if(!strcmp(name,"k33-vertex-collars"))return k33_vertex_collars;
  if(!strcmp(name,"grid-k33-family-obstruction"))return grid_k33_family_obstruction;
  return NULL;
}
