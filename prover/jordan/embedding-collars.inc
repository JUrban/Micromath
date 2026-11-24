/* Analytic continuation of the labelled embedding interface. The incidence
 * table above is shared with the grid proof; only the edge representation
 * (continuous curve versus vertex list) changes. */
#include "definitions/jordan/collars.h"
#include "definitions/jordan/metric-family.h"
#include "subarc-internal.h"
typedef struct {FolFold base[12],extra[20];} CollarScopes;
static void cc_begin(CollarScopes *s) {
  fol_prove_constant(require_real_unit_interval(topology_state));
  topology_uniform_scopes(s->base);
  FolOperator ops[]={
    {require_k33_embedding(topology_state),0,2},{require_k33_vertices(topology_state),0,1},
    {require_k33_vertex_obstacles(topology_state),0,2},{require_k33_vertex_collars(topology_state),0,2},
    {require_plane_arc(topology_state),0,1},{require_curve_image(topology_state),0,1},
    {require_curve_image_on(topology_state),0,2},{require_graph_apply(topology_state),0,2},
    {require_graph_injective_on(topology_state),0,2},{require_real_interval(topology_state),0,2},
    {require_plane_compact(topology_state),0,1},{require_plane_closed(topology_state),0,1},
    {require_plane_complement(topology_state),0,1},{require_closed_square(topology_state),0,2},
    {require_real_min(topology_state),0,2},{require_intersection(topology_state),0,2},
    {require_is_list(topology_state),0,1},{require_function_domain(topology_state),0,1},
    {require_function(topology_state),0,1},{require_successor(topology_state),0,1}};
  fol_operators_begin(s->extra,20,ops);
}
static void cc_end(CollarScopes *s){fol_operators_end(s->extra,20);topology_uniform_end(s->base);}
static ThmBody cc_law(const char *name) {
  Symbol c=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
}
static Theorem cc_combine(Theorem *ts,unsigned n) {
  if(n==1)return ts[0];
  Theorem a=cc_combine(ts,n/2),b=cc_combine(ts+n/2,n-n/2);return bool_implications_conjoin(a,b);
}
static Theorem cc_conjunct(Theorem t,unsigned index,unsigned n) {
  if(n==1)return t;
  return index<n/2?cc_conjunct(logic_and_left(t),index,n/2):cc_conjunct(logic_and_right(t),index-n/2,n-n/2);
}
static Symbol cc_union_nodes(Symbol *xs,unsigned n) {
  if(n==1)return xs[0];
  Symbol a=cc_union_nodes(xs,n/2),b=cc_union_nodes(xs+n/2,n-n/2);return set_union2(a,b);
}
static Theorem cc_image_alias(Symbol f) {
  return topology_chain(topology_opened(require_curve_image(topology_state),f,f),proof_symm(topology_opened(require_curve_image_on(topology_state),f,require_real_unit_interval(topology_state))));
}
PROFILE_STATIC_PROOF(arc_remote_halves,(void),()) {
  const char *deps[]={"unit-midpoint","continuous-image-compact","interval-compact"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  CollarScopes s;cc_begin(&s);ThmBody law=cc_law("arc-remote-halves");Symbol g=law.x;
  Theorem mid=logic_from_truth(g,topology_truth("unit-midpoint",X,Y));
  Theorem hr=logic_and_left(mid),rest=logic_and_right(mid),hp=logic_and_left(rest),h1=logic_and_left(logic_and_right(rest));
  Symbol half=topology_application(get_thm(hr)->y,require_real(topology_state)).x,unit=require_real_unit_interval(topology_state),at=require_graph_apply(topology_state),on=require_curve_image_on(topology_state);
  Theorem hm=subarc_unit_intro(half,hr,topology_strict_to_weak(boolean.False,half,hp),topology_strict_to_weak(half,boolean.True,h1));
  Theorem parts=fol_rewrite(logic_assume(g),topology_opened(require_plane_arc(topology_state),X,X)),continuous=logic_and_left(parts),inj=logic_and_right(parts),out[2];
  for(unsigned i=0;i<2;++i){Symbol a=i?boolean.False:half,b=i?half:boolean.True,t=i?boolean.True:boolean.False,p=term(at,X,t),interval=term(require_real_interval(topology_state),a,b),image=term(on,X,interval);
    Theorem am=i?subarc_unit_endpoint(a,g):hm,bm=i?hm:subarc_unit_endpoint(b,g),sub=subarc_interval_unit_subset(a,b,am,bm);
    Theorem cmp=topology_implication("continuous-image-compact",X,interval,bool_implications_conjoin(continuous,bool_implications_conjoin(logic_from_truth(g,interval_subset_reals(a,b)),logic_from_truth(g,topology_truth("interval-compact",a,b)))));
    Symbol guard=term(boolean.And,g,set_in(p,image));Theorem ex=fol_rewrite(logic_and_right(logic_assume(guard)),curve_image_member(p,X,interval));Symbol u=fol_witness(get_thm(ex)->y,true);Theorem chosen=fol_exists_eliminate(ex),member=logic_and_left(chosen),value=logic_and_right(chosen);
    Theorem um=topology_subset_member(u,interval,unit,logic_weaken(guard,sub),member);
    Theorem same=subarc_inject(X,unit,t,u,logic_weaken(guard,inj),subarc_unit_endpoint(t,guard),um,value);
    Theorem bounds=logic_and_right(fol_rewrite(member,topology_interval_member(u,a,b)));
    Theorem weak=fol_eq_rewrite_bounded(i?logic_and_right(bounds):logic_and_left(bounds),topology_guarded_argument(require_real_le(topology_state),logic_eq_symmetry(same),half,i==0),NULL);
    Theorem strict=fol_rewrite(logic_weaken(guard,i?h1:hp),topology_opened(require_real_less(topology_state),i?half:boolean.False,i?boolean.True:half));
    Theorem no=topology_negate_after_contradiction(logic_contradiction(weak,strict,boolean.False));out[i]=bool_implications_conjoin(cmp,no);
  }
  Theorem result=em_align(bool_implications_conjoin(out[0],out[1]),law.y);cc_end(&s);return result;
}
/* Add a point to a constituent and then through a balanced union without
 * unfolding any curve or singleton definition. */
static Theorem cc_union_member(Symbol x,Symbol tree,Symbol leaf,Theorem member) {
  if(tree==leaf)return member;
  ThmBody d=topology_application(tree,sets.Union2);
  /* Host-side traversal only selects an inclusion; its result is proved. */
  Symbol stack[32];unsigned used=0;stack[used++]=d.x;bool left=false;
  while(used){Symbol node=stack[--used];if(node==leaf){left=true;break;}TheoryNode n=theory_node(node);if(n.definition){ThmBody t=*get_thm(n.definition);if(t.f==sets.Union2){stack[used++]=t.x;stack[used++]=t.y;}}}
  Theorem child=cc_union_member(x,left?d.x:d.y,leaf,member);
  return fol_rewrite_reverse(logic_or_intro(child,set_in(x,left?d.y:d.x),!left),set_union2_membership(x,d.x,d.y));
}
static Theorem cc_curve_endpoint(Embedding *v,EmbeddingPath *p,bool last) {
  Symbol t=last?boolean.True:boolean.False,point=v->point[last?p->last:p->first],unit=require_real_unit_interval(topology_state);
  Theorem form=curve_image_member(point,p->w,unit),value=logic_eq_symmetry(last?p->end:p->start);
  Theorem hit=fol_rewrite_reverse(fol_exists_intro(get_thm(form)->f,t,bool_implications_conjoin(subarc_unit_endpoint(t,v->g),value)),form);
  return fol_rewrite_reverse(hit,proof_congruence(sets.In,proof_refl(point),cc_image_alias(p->w)));
}
static Theorem cc_complex_fixed(Symbol x,Theorem typed) {
  Symbol g=get_thm(typed)->x;
  Theorem valid=fol_rewrite(typed,complex_equation(topology_state,"cpx-set-membership",x,x));
  return fol_apply_bounded(logic_from_truth(g,complex_truth(topology_state,"cpx-normalize",x,x)),valid,NULL);
}
static void cc_union_facts(Symbol x,Symbol tree,Symbol *leaves,Theorem *compact,Theorem *absent,unsigned n,Theorem *cmp,Theorem *no) {
  for(unsigned i=0;i<n;++i)if(tree==leaves[i]){*cmp=compact[i];*no=absent[i];return;}
  ThmBody d=topology_application(tree,sets.Union2);Theorem ca,cb,na,nb;
  cc_union_facts(x,d.x,leaves,compact,absent,n,&ca,&na);cc_union_facts(x,d.y,leaves,compact,absent,n,&cb,&nb);
  *cmp=topology_implication("compact-union",d.x,d.y,bool_implications_conjoin(ca,cb));*no=em_not_union(x,d.x,d.y,na,nb);
}
PROFILE_STATIC_PROOF(k33_vertex_avoidance,(void),()) {
  const char *deps[]={"arc-remote-halves","arc-compact","compact-union","compact-singleton"};for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *sd[]={"successor-membership","membership-irreflexive"};for(unsigned i=0;i<2;++i)require_set_theory_theorem(topology_state,set_theory_challenge(sd[i]));
  CollarScopes scopes;cc_begin(&scopes);ThmBody law=cc_law("k33-vertex-avoidance");Embedding v;em_prepare(&v,law.x,false);
  Symbol obs=require_k33_vertex_obstacles(topology_state),named=obs;Theorem def=topology_opened(obs,X,Y);Symbol raw=get_thm(def)->f;
  Theorem halves[9],compact[9],endpoint[9][2],pointCompact[6],out[6];
  for(unsigned i=0;i<9;++i){halves[i]=topology_implication("arc-remote-halves",v.paths[i].w,v.paths[i].w,v.paths[i].simple);compact[i]=topology_implication("arc-compact",v.paths[i].w,v.paths[i].w,v.paths[i].simple);for(unsigned j=0;j<2;++j)endpoint[i][j]=cc_curve_endpoint(&v,&v.paths[i],j);}
  for(unsigned i=0;i<6;++i){Theorem c=logic_from_truth(v.g,topology_truth("compact-singleton",v.point[i],v.point[i]));pointCompact[i]=fol_eq_rewrite_bounded(c,fol_predicate_congruence(cc_complex_fixed(v.point[i],v.typed[i]),unary(require_plane_compact(topology_state),unary(sets.Singleton,context.Bvar0))),NULL);}
  for(unsigned i=0;i<6;++i){
    Symbol set=i==5?named:unary(boolean.P0,named),body=i==5?raw:unary(boolean.P0,raw);Theorem alias=i==5?def:proof_diagonal_congruence(boolean.P0,def);
    if(i!=5){named=unary(boolean.P1,named);raw=unary(boolean.P1,raw);def=proof_diagonal_congruence(boolean.P1,def);}
    Symbol leaves[14];Theorem cmps[14],nos[14];unsigned n=0;
    for(unsigned e=0;e<9;++e){EmbeddingPath *p=&v.paths[e];
      if(i==p->first||i==p->last){Theorem facts=i==p->first?logic_and_left(halves[e]):logic_and_right(halves[e]);cmps[n]=logic_and_left(facts);leaves[n]=topology_application(get_thm(cmps[n])->y,require_plane_compact(topology_state)).x;nos[n]=fol_eq_rewrite_bounded(logic_and_right(facts),em_not_congruence(topology_guarded_argument(sets.In,i==p->first?p->start:p->end,leaves[n],false)),NULL);}
      else {
        leaves[n]=p->trace;cmps[n]=compact[e];unsigned other=i<3?3*i+(p->last-3+1)%3:3*((p->first+1)%3)+(i-3);
        Symbol h=term(boolean.And,v.g,set_in(v.point[i],p->trace));Theorem impossible=em_contact(&v,p,&v.paths[other],v.point[i],logic_and_right(logic_assume(h)),logic_weaken(h,endpoint[other][i>=3]),NULL,0);
        nos[n]=topology_negate_after_contradiction(fol_rewrite(impossible,set_empty(v.point[i])));
      }++n;
    }
    for(unsigned j=0;j<6;++j)if(i!=j){leaves[n]=set_singleton(v.point[j]);cmps[n]=pointCompact[j];nos[n]=fol_rewrite_reverse(em_unequal(&v,i,j),proof_diagonal_congruence(boolean.Not,set_singleton_membership(v.point[i],v.point[j])));++n;}
    Symbol canonical=cc_union_nodes(leaves,n);alias=topology_chain(alias,fol_equal(body,canonical));body=canonical;
    Theorem c,no;cc_union_facts(v.point[i],body,leaves,cmps,nos,n,&c,&no);
    c=fol_rewrite_reverse(c,proof_diagonal_congruence(require_plane_compact(topology_state),alias));no=fol_rewrite_reverse(no,proof_diagonal_congruence(boolean.Not,proof_congruence(sets.In,proof_refl(v.point[i]),alias)));
    Theorem others[5];n=0;for(unsigned j=0;j<6;++j)if(i!=j){Theorem hit=logic_from_truth(v.g,proof_equation(proof_symm(set_singleton_contains(v.point[j]))));hit=cc_union_member(v.point[j],body,set_singleton(v.point[j]),hit);others[n++]=fol_rewrite_reverse(hit,proof_congruence(sets.In,proof_refl(v.point[j]),alias));}
    out[i]=bool_implications_conjoin(c,bool_implications_conjoin(no,cc_combine(others,5)));(void)set;
  }
  Theorem result=em_align(cc_combine(out,6),law.y);cc_end(&scopes);return result;
}
static Theorem cc_double_order(Symbol a,Symbol b,Theorem ab) {
  Symbol add=require_real_add(topology_state),le=require_real_le(topology_state);
  Theorem first=real_order_add(topology_state,a,b,a,ab),second=real_order_add(topology_state,a,b,b,ab);
  first=fol_rewrite(first,proof_congruence(le,proof_refl(term(add,a,a)),real_equation(topology_state,"real-add-comm",b,a)));
  return topology_transitive(term(add,a,a),term(add,a,b),term(add,b,b),first,second);
}
static Theorem cc_square_disjoint(Symbol g,Symbol p,Symbol q,Symbol r,Symbol delta,Symbol obstacle,Theorem smallP,Theorem smallQ,Theorem gap,Theorem qm,Theorem twice) {
  Symbol square=require_closed_square(topology_state),ball=require_plane_ball(topology_state),add=require_real_add(topology_state),distance=require_plane_distance(topology_state),a=term(square,p,r),b=term(square,q,r),doubled=term(add,r,r);
  Theorem def=set_disjoint_definition(a,b);Symbol all=get_thm(def)->f,x=fol_witness(all,false);ThmBody clause=topology_application(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,clause.x),k=term(boolean.And,h,set_in(x,b));
  Theorem xm=em_match(logic_weaken(k,logic_and_right(logic_assume(h))),set_in(x,a)),ym=logic_and_right(logic_assume(k));
  Theorem inP=topology_subset_member(x,a,term(ball,p,delta),logic_weaken(k,smallP),xm);
  Theorem lower=fol_apply_bounded(fol_all_eliminate(logic_weaken(k,gap),term(boolean.Pair,x,q)),bool_implications_conjoin(inP,logic_weaken(k,qm)),NULL);
  Theorem inQ=topology_subset_member(x,b,term(ball,q,doubled),logic_weaken(k,smallQ),ym);
  Theorem strict=logic_and_right(fol_rewrite(inQ,topology_ball_membership(x,q,doubled)));
  strict=topology_strict_weak(term(distance,x,q),doubled,delta,strict,logic_weaken(k,twice));
  strict=topology_weak_strict(delta,term(distance,x,q),delta,lower,strict);
  Theorem no=fol_rewrite(strict,topology_opened(require_real_less(topology_state),delta,delta));
  Theorem contradiction=logic_contradiction(logic_from_truth(k,le_reflexive(delta)),no,boolean.False);
  Theorem absent=topology_negate_after_contradiction(contradiction);
  Theorem result=fol_rewrite_reverse(fol_all_intro(all,logic_curry(em_match(absent,clause.y))),def);(void)obstacle;return result;
}
PROFILE_STATIC_PROOF(k33_vertex_collars,(void),()) {
  const char *deps[]={"k33-vertex-avoidance","compact-closed","closed-point-ball","positive-radius-split","ball-square-sandwich","ball-complement-gap"};
  for(unsigned i=0;i<6;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *rd[]={"real-min-valid","real-le-linear","real-le-min","real-min-comm"};for(unsigned i=0;i<4;++i)require_real_theorem(topology_state,real_challenge(rd[i]));
  CollarScopes scopes;cc_begin(&scopes);ThmBody law=cc_law("k33-vertex-collars");Symbol g=law.x,at=require_graph_apply(topology_state),compact=require_plane_compact(topology_state),real=require_real(topology_state),lt=require_real_less(topology_state),add=require_real_add(topology_state),min=require_real_min(topology_state),ball=require_plane_ball(topology_state),square=require_closed_square(topology_state),comp=require_plane_complement(topology_state);
  Symbol points[6],obstacles[6],radii[6],ids[]={boolean.False,boolean.True,sets.Two},rest=require_k33_vertex_obstacles(topology_state);
  Theorem positive[6],avoiding[6],typed[6],lower[6],other[6][6],others[6];
  Theorem facts=topology_implication("k33-vertex-avoidance",X,Y,logic_assume(g)),vertices=fol_rewrite(logic_assume(g),topology_opened(require_k33_embedding(topology_state),X,Y));
  vertices=fol_rewrite(logic_and_left(vertices),topology_opened(require_k33_vertices(topology_state),X,X));
  for(unsigned i=0;i<6;++i){points[i]=term(at,i<3?boolean.P0:boolean.P1,ids[i%3]);obstacles[i]=i==5?rest:unary(boolean.P0,rest);if(i!=5)rest=unary(boolean.P1,rest);
    Theorem group=cc_conjunct(facts,i,6),cmp=logic_and_left(group);
    obstacles[i]=topology_application(get_thm(cmp)->y,compact).x;others[i]=logic_and_right(logic_and_right(group));
    typed[i]=logic_and_left(fol_rewrite(cmp,topology_opened(compact,obstacles[i],obstacles[i])));
    Theorem no=em_match(logic_and_left(logic_and_right(group)),unary(boolean.Not,set_in(points[i],obstacles[i])));
    Theorem point=bool_implication_transitive(vertices,logic_extract(get_thm(vertices)->y,set_in(points[i],require_complex_set(topology_state))));
    Theorem outside=fol_rewrite_reverse(bool_implications_conjoin(point,no),topology_complement_member(points[i],obstacles[i]));
    Theorem closed=topology_implication("compact-closed",obstacles[i],obstacles[i],cmp);
    Theorem ex=topology_implication("closed-point-ball",points[i],obstacles[i],bool_implications_conjoin(closed,outside));radii[i]=fol_witness(get_thm(ex)->y,true);Theorem chosen=fol_exists_eliminate(ex);
    positive[i]=logic_and_left(chosen);avoiding[i]=logic_and_right(chosen);
  }
  for(unsigned i=0;i<6;++i)for(unsigned j=0;j<6;++j)if(i!=j)other[i][j]=em_match(cc_conjunct(others[i],j<i?j:j-1,5),set_in(points[j],obstacles[i]));
  Symbol delta=radii[0];Theorem pos=positive[0];lower[0]=logic_from_truth(g,le_reflexive(delta));
  for(unsigned i=1;i<6;++i){Symbol next=term(min,delta,radii[i]);
    Theorem left=logic_from_truth(g,topology_minimum_bound(delta,radii[i],false)),right=logic_from_truth(g,topology_minimum_bound(delta,radii[i],true));
    for(unsigned j=0;j<i;++j)lower[j]=topology_transitive(next,delta,radii[j],left,lower[j]);
    lower[i]=right;
    Theorem strict=topology_minimum_positive(delta,radii[i],logic_and_right(pos),logic_and_right(positive[i]));pos=bool_implications_conjoin(logic_from_truth(g,real_truth(topology_state,"real-min-valid",delta,radii[i])),strict);delta=next;
  }
  Theorem ex=topology_implication("positive-radius-split",delta,delta,logic_and_right(pos));Symbol r=fol_witness(get_thm(ex)->y,true);Theorem chosen=fol_exists_eliminate(ex),rp=logic_and_left(chosen),twice=logic_and_right(chosen);
  Symbol doubleR=term(add,r,r),doubleD=term(add,delta,delta);Theorem out[22],small[6],sandwich[6],gap[6];unsigned n=0;out[n++]=rp;
  Theorem grow=topology_strict_to_weak(delta,doubleD,topology_add_positive_above(delta,delta,logic_and_right(pos)));
  for(unsigned i=0;i<6;++i){
    Symbol doubled=term(add,radii[i],radii[i]),big=term(ball,points[i],doubleD),original=term(ball,points[i],doubled),outside=unary(comp,obstacles[i]);
    Theorem smaller=topology_ball_radius_monotone(points[i],doubleD,doubled,cc_double_order(delta,radii[i],lower[i]));
    Theorem avoid=topology_subset_chain(big,original,outside,smaller,avoiding[i]);
    gap[i]=topology_implication("ball-complement-gap",term(boolean.Pair,points[i],delta),obstacles[i],bool_implications_conjoin(typed[i],avoid));
    sandwich[i]=logic_and_right(topology_implication("ball-square-sandwich",points[i],r,logic_and_right(rp)));
    small[i]=topology_subset_chain(term(square,points[i],r),term(ball,points[i],doubleR),term(ball,points[i],delta),sandwich[i],topology_ball_radius_monotone(points[i],doubleR,delta,twice));
    Theorem smallBig=topology_ball_radius_monotone(points[i],delta,doubleD,grow);
    Theorem inc=topology_subset_chain(term(ball,points[i],delta),big,outside,smallBig,avoid);
    out[n++]=topology_subset_chain(term(square,points[i],r),term(ball,points[i],delta),outside,small[i],inc);
  }
  for(unsigned i=0;i<6;++i)for(unsigned j=0;j<i;++j)out[n++]=cc_square_disjoint(g,points[j],points[i],r,delta,obstacles[j],small[j],sandwich[i],gap[j],other[j][i],twice);
  Symbol op=require_k33_vertex_collars(topology_state),data=term(boolean.Pair,Y,r);Theorem def=topology_opened(op,X,data);
  Theorem payload=fol_rewrite_reverse(em_align(cc_combine(out,n),get_thm(def)->f),def);
  Theorem result=fol_exists_intro(law.y,r,payload);(void)real;(void)lt;cc_end(&scopes);return result;
}
