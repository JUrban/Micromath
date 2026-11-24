#include "embedding-assembly.h"
#include "subarc-internal.h"
#include "definitions/jordan/five-arcs.h"
#include "definitions/jordan/two-crosscuts.h"
#include "definitions/jordan/outer-crosscut.h"
#include "definitions/jordan/complementary-arcs.h"
#include "definitions/jordan/arc-surgery.h"
#include "definitions/jordan/subarcs.h"
#include "definitions/jordan/embeddings.h"
#include "definitions/lists.h"
#include <stdlib.h>

static Symbol fk_pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol fk_image(Symbol f){return unary(require_curve_image(topology_state),f);}
static Symbol fk_at(Symbol f,Symbol t){return term(require_graph_apply(topology_state),f,t);}
static Theorem fk_and(Theorem a,Theorem b){return bool_implications_conjoin(a,b);}
static Theorem fk_rw(Theorem t,Theorem eq){return fol_eq_rewrite_bounded(t,eq,NULL);}
static Theorem fk_point(Theorem t,Theorem eq,Symbol set){return fk_rw(t,topology_guarded_argument(sets.In,eq,set,false));}
static Theorem fk_set(Theorem t,Theorem eq,Symbol p){return fk_rw(t,topology_guarded_argument(sets.In,eq,p,true));}
static Theorem fk_end_member(Symbol f,bool last,Symbol g) {
  Theorem t=logic_from_truth(g,topology_truth("curve-endpoints",f,f));
  return topology_matched(last?logic_and_right(t):logic_and_left(t),set_in(fk_at(f,last?boolean.True:boolean.False),fk_image(f)));
}
static ThmBody fk_law(const char *name) {
  Symbol c=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
}
/* Parent order: A,B,J,D,K. Vertex order is the bipartition
 * (top,bottom,x1) | (w1,w2,x2). Host indices select checked facts only. */
static const unsigned fk_end_ids[5][2]={{0,1},{1,0},{0,1},{3,4},{2,5}};
static const unsigned fk_centers[4]={3,4,5,2};
typedef struct {
  K33Assembly a;
  Symbol q,f[5],im[5],half[4][2];
  Theorem arc[5],ends[5][2],cover,abContact,jqContact,dqContact,daContact,dbContact,kdContact,kjContact,djDisjoint,kOutside;
  Theorem inQ[6],offQ[6],endAvoid[2],splitOn[4],halfArc[4][2],halfStart[4][2],halfEnd[4][2],halfSub[4][2],halfAvoid[4][2],splitContact[4];
  Theorem parentBound[5][5];unsigned candidate[5][5][2],count[5][5];
  unsigned parent[9],side[9];Theorem sub[9],halfImage[9],omit[9][6];
} FiveK33;
static Theorem fk_apart(FiveK33 *v,unsigned i,unsigned j) {
  if(v->a.apart[i][j])return v->a.apart[i][j];
  return v->a.apart[i][j]=fol_rewrite(v->a.apart[j][i],proof_diagonal_congruence(boolean.Not,eq_symmetric_values(v->a.points[j],v->a.points[i])));
}
static Theorem fk_pair_eq(Theorem a,Theorem b) {
  return fol_object_congruence(logic_eq_congruence(boolean.Pair,a,b),set_upair(unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)));
}
static Theorem fk_parent_q(FiveK33 *v,unsigned i,Symbol p,Theorem member) {
  Theorem joined=fol_rewrite_reverse(logic_or_intro(member,set_in(p,v->im[1-i]),i),set_union2_membership(p,v->im[0],v->im[1]));
  return fk_set(joined,logic_weaken(get_thm(member)->x,v->cover),p);
}
static void fk_read(FiveK33 *v) {
  Symbol g=v->a.g,data=unary(boolean.P0,Y),ab=unary(boolean.P0,data),jd=unary(boolean.P1,data);
  v->q=unary(boolean.P0,X);v->f[0]=unary(boolean.P0,ab);v->f[1]=unary(boolean.P1,ab);v->f[2]=unary(boolean.P0,jd);v->f[3]=unary(boolean.P1,jd);v->f[4]=unary(boolean.P1,Y);
  for(unsigned i=0;i<5;++i)v->im[i]=fk_image(v->f[i]);
  v->a.points[0]=fk_at(v->f[2],boolean.False);v->a.points[1]=fk_at(v->f[2],boolean.True);
  v->a.points[2]=fk_at(v->f[4],boolean.False);v->a.points[5]=fk_at(v->f[4],boolean.True);
  v->a.points[3]=fk_at(v->f[3],boolean.False);v->a.points[4]=fk_at(v->f[3],boolean.True);
  Theorem five=fol_rewrite(logic_assume(g),topology_opened(require_five_arcs(topology_state),X,Y));
  Theorem two=fol_rewrite(logic_and_left(five),topology_opened(require_two_crosscuts(topology_state),X,data));
  Theorem outer=fol_rewrite(logic_and_left(two),topology_opened(require_outer_crosscut(topology_state),X,v->f[2]));
  v->arc[2]=logic_and_left(outer);Theorem ot=logic_and_right(outer),oe=logic_and_left(ot);
  v->inQ[0]=logic_and_left(logic_and_left(oe));v->inQ[1]=logic_and_right(logic_and_left(oe));v->jqContact=logic_and_left(logic_and_right(ot));
  Theorem rest=logic_and_right(two),decomp=fol_rewrite(logic_and_left(rest),topology_opened(require_arc_decomposition(topology_state),v->q,ab));
  v->arc[0]=logic_and_left(logic_and_left(decomp));v->arc[1]=logic_and_right(logic_and_left(decomp));
  Theorem dt=logic_and_right(decomp),reverse=logic_and_left(dt);v->cover=logic_and_left(logic_and_right(dt));v->abContact=logic_and_right(logic_and_right(dt));
  rest=logic_and_right(rest);Theorem orientation=logic_and_left(rest);v->ends[0][0]=logic_and_left(orientation);v->ends[0][1]=logic_and_right(orientation);
  v->ends[1][0]=topology_equal_chain(logic_and_left(reverse),v->ends[0][1]);v->ends[1][1]=topology_equal_chain(logic_and_right(reverse),v->ends[0][0]);
  for(unsigned i=2;i<5;++i)for(unsigned j=0;j<2;++j)v->ends[i][j]=topology_exact_under(g,proof_refl(v->a.points[fk_end_ids[i][j]]));
  v->abContact=topology_equal_chain(v->abContact,fk_pair_eq(v->ends[0][0],v->ends[0][1]));
  rest=logic_and_right(rest);Theorem dc=fol_rewrite(logic_and_left(rest),topology_opened(require_arc_target_contacts(topology_state),v->f[3],fk_pair(v->im[0],v->im[1])));
  v->arc[3]=logic_and_left(dc);Theorem dct=logic_and_right(dc);v->splitOn[0]=logic_and_left(logic_and_left(dct));v->splitOn[1]=logic_and_right(logic_and_left(dct));v->daContact=logic_and_left(logic_and_right(dct));v->dbContact=logic_and_right(logic_and_right(dct));
  rest=logic_and_right(rest);v->dqContact=logic_and_left(rest);rest=logic_and_right(rest);
  v->endAvoid[0]=logic_and_left(logic_and_left(rest));v->endAvoid[1]=logic_and_right(logic_and_left(rest));v->djDisjoint=logic_and_right(logic_and_right(rest));
  Theorem join=fol_rewrite(logic_and_right(five),topology_opened(require_crosscut_join(topology_state),fk_pair(v->q,fk_pair(v->f[3],v->f[2])),v->f[4]));
  Theorem kc=fol_rewrite(logic_and_left(join),topology_opened(require_arc_target_contacts(topology_state),v->f[4],fk_pair(v->im[3],v->im[2])));
  v->arc[4]=logic_and_left(kc);Theorem kct=logic_and_right(kc);v->splitOn[3]=logic_and_left(logic_and_left(kct));v->splitOn[2]=logic_and_right(logic_and_left(kct));v->kdContact=logic_and_left(logic_and_right(kct));v->kjContact=logic_and_right(logic_and_right(kct));v->kOutside=logic_and_left(logic_and_right(join));
}
static void fk_vertices(FiveK33 *v) {
  Symbol g=v->a.g;unsigned parents[]={2,2,4,3,3,4};bool lasts[]={false,true,false,false,true,true};
  for(unsigned i=0;i<6;++i) {
    unsigned f=parents[i];Theorem cont=logic_and_left(fol_rewrite(v->arc[f],topology_opened(require_plane_arc(topology_state),v->f[f],v->f[f])));
    Symbol t=lasts[i]?boolean.True:boolean.False;
    Theorem real=fol_rewrite_reverse(subarc_real_constant(t,g),real_equation(topology_state,"real-set-membership",t,t));
    v->a.typed[i]=topology_curve_map_output(v->f[f],t,cont,real);
  }
  v->inQ[3]=fk_parent_q(v,0,v->a.points[3],v->splitOn[0]);v->inQ[4]=fk_parent_q(v,1,v->a.points[4],v->splitOn[1]);
  for(unsigned i=2;i<6;i+=3) {
    Symbol p=v->a.points[i],out=unary(require_plane_complement(topology_state),v->q);
    Theorem in=topology_subset_member(p,v->im[4],out,v->kOutside,fk_end_member(v->f[4],i==5,g));
    v->offQ[i]=logic_and_right(fol_rewrite(in,topology_complement_member(p,v->q)));
  }
  v->a.apart[0][1]=topology_implication("arc-endpoints-distinct",v->f[2],v->f[2],v->arc[2]);
  v->a.apart[3][4]=topology_implication("arc-endpoints-distinct",v->f[3],v->f[3],v->arc[3]);
  v->a.apart[2][5]=topology_implication("arc-endpoints-distinct",v->f[4],v->f[4],v->arc[4]);
  for(unsigned i=3;i<5;++i) {
    Theorem both=fol_rewrite(v->endAvoid[i-3],proof_diagonal_congruence(boolean.Not,set_upair_membership(v->a.points[i],v->a.points[0],v->a.points[1])));
    both=fol_rewrite(both,bool_not_or(eq_value(v->a.points[i],v->a.points[0]),eq_value(v->a.points[i],v->a.points[1])));
    v->a.apart[i][0]=logic_and_left(both);v->a.apart[i][1]=logic_and_right(both);fk_apart(v,0,i);fk_apart(v,1,i);
  }
  unsigned boundary[]={0,1,3,4};
  for(unsigned k=2;k<6;k+=3)for(unsigned i=0;i<4;++i) {
    unsigned j=boundary[i];Symbol h=term(boolean.And,g,eq_value(v->a.points[j],v->a.points[k]));
    Theorem hit=fk_point(logic_weaken(h,v->inQ[j]),logic_and_right(logic_assume(h)),v->q);
    v->a.apart[j][k]=topology_negate_after_contradiction(logic_contradiction(hit,logic_weaken(h,v->offQ[k]),boolean.False));
    if(j>k)fk_apart(v,k,j);
  }
}
/* Extract one interior parameter. The value equation is retained and reused
 * for both halves instead of separately rewriting each occurrence of p. */
static void fk_split(FiveK33 *v,unsigned i) {
  Symbol g=v->a.g,f=v->f[i],p=v->a.points[fk_centers[i]],unit=require_real_unit_interval(topology_state);
  Theorem imageEq=topology_chain(topology_opened(require_curve_image(topology_state),f,f),proof_symm(topology_opened(require_curve_image_on(topology_state),f,unit)));
  Theorem member=fol_rewrite(v->splitOn[i],proof_congruence(sets.In,proof_refl(p),imageEq));
  Theorem ex=fol_rewrite(member,curve_image_member(p,f,unit));Symbol t=fol_witness(get_thm(ex)->y,true);Theorem data=fol_exists_eliminate(ex),tm=logic_and_left(data),value=logic_and_right(data);
  value=topology_matched(logic_eq_symmetry(value),eq_value(fk_at(f,t),p));
  Theorem ne[2];
  for(unsigned j=0;j<2;++j) {
    Symbol end=j?boolean.True:boolean.False,h=term(boolean.And,g,eq_value(t,end));
    Theorem at=topology_guarded_argument(require_graph_apply(topology_state),logic_and_right(logic_assume(h)),f,true);
    Theorem same=topology_equal_chain(logic_eq_symmetry(logic_weaken(h,value)),topology_equal_chain(at,logic_weaken(h,v->ends[i][j])));
    ne[j]=topology_negate_after_contradiction(logic_contradiction(same,logic_weaken(h,fk_apart(v,fk_centers[i],fk_end_ids[i][j])),boolean.False));
  }
  Theorem split=topology_implication("arc-split-interior",f,t,fk_and(v->arc[i],fk_and(tm,fk_and(ne[0],ne[1]))));
  Theorem arcs=logic_and_left(split),tail=logic_and_right(split),ends=logic_and_left(tail);tail=logic_and_right(tail);Theorem subs=logic_and_left(tail),rest=logic_and_right(tail),away=logic_and_left(rest);
  v->splitContact[i]=topology_equal_chain(logic_and_right(rest),fol_object_congruence(value,set_singleton(context.Bvar0)));
  for(unsigned j=0;j<2;++j) {
    v->half[i][j]=term(require_subarc(topology_state),f,fk_pair(t,j?boolean.True:boolean.False));
    v->halfArc[i][j]=j?logic_and_right(arcs):logic_and_left(arcs);Theorem ep=j?logic_and_right(ends):logic_and_left(ends);
    v->halfStart[i][j]=topology_equal_chain(logic_and_left(ep),value);
    v->halfEnd[i][j]=topology_equal_chain(logic_and_right(ep),v->ends[i][j]);
    v->halfSub[i][j]=j?logic_and_right(subs):logic_and_left(subs);
    Theorem omitted=j?logic_and_right(away):logic_and_left(away);
    v->halfAvoid[i][j]=fk_rw(omitted,fol_predicate_congruence(v->ends[i][1-j],unary(boolean.Not,set_in(context.Bvar0,ctx_lift(fk_image(v->half[i][j]))))));
  }
}
static void fk_edges(FiveK33 *v) {
  unsigned parents[]={0,1,2,0,1,2,3,3,4},sides[]={0,1,0,1,0,1,0,1,0};Symbol rev=require_reversed_curve(topology_state);
  for(unsigned e=0;e<9;++e) {
    unsigned i=parents[e],j=sides[e];v->parent[e]=i;v->side[e]=j;
    if(e==8) {v->a.curves[e]=v->f[4];v->a.arc[e]=v->arc[4];v->a.start[e]=v->ends[4][0];v->a.end[e]=v->ends[4][1];v->sub[e]=logic_from_truth(v->a.g,set_subset_reflexive(v->im[4]));continue;}
    Symbol half=v->half[i][j];Theorem image;
    if(e<6) {
      v->a.curves[e]=unary(rev,half);v->a.arc[e]=topology_implication("arc-reversed",half,half,v->halfArc[i][j]);
      Theorem ends=logic_from_truth(v->a.g,topology_truth("reversed-endpoints",half,half));
      v->a.start[e]=topology_equal_chain(logic_and_left(ends),v->halfEnd[i][j]);v->a.end[e]=topology_equal_chain(logic_and_right(ends),v->halfStart[i][j]);
      image=logic_from_truth(v->a.g,topology_truth("reversed-image",half,half));
    } else {v->a.curves[e]=half;v->a.arc[e]=v->halfArc[i][j];v->a.start[e]=v->halfStart[i][j];v->a.end[e]=v->halfEnd[i][j];image=topology_exact_under(v->a.g,proof_refl(fk_image(half)));}
    v->halfImage[e]=image;
    v->sub[e]=fk_rw(v->halfSub[i][j],topology_guarded_argument(sets.Subset,logic_eq_symmetry(image),v->im[i],false));
    v->omit[e][fk_end_ids[i][1-j]]=fk_rw(v->halfAvoid[i][j],fol_predicate_congruence(logic_eq_symmetry(image),unary(boolean.Not,set_in(ctx_lift(v->a.points[fk_end_ids[i][1-j]]),context.Bvar0))));
  }
}
static Symbol fk_candidates(FiveK33 *v,unsigned i,unsigned j) {
  unsigned n=v->count[i][j];return n==0?boolean.False:n==1?set_singleton(v->a.points[v->candidate[i][j][0]]):set_upair(v->a.points[v->candidate[i][j][0]],v->a.points[v->candidate[i][j][1]]);
}
/* Ten parent intersections, proved once. Restrictions of the nine edges
 * subsequently use these bounds without reopening the five-arc contract. */
static void fk_parent_bounds(FiveK33 *v) {
  Symbol g=v->a.g;
  for(unsigned i=0;i<5;++i)for(unsigned j=i+1;j<5;++j) {
    bool empty=(i==2&&j==3)||(i<2&&j==4);
    v->count[i][j]=empty?0:((i<2&&j<3)?2:1);
    v->candidate[i][j][0]=(i<2&&j<3)?0:(j==3?3+i:(i==2?5:2));
    v->candidate[i][j][1]=1;
    Symbol meet=set_intersect2(v->im[i],v->im[j]),target=fk_candidates(v,i,j),w=set_subset_witness(meet,target),h=term(boolean.And,g,set_in(w,meet));
    Theorem parts=fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(w,v->im[i],v->im[j])),left=logic_and_left(parts),right=logic_and_right(parts),hit;
    if(i==0&&j==1)hit=fk_set(logic_and_right(logic_assume(h)),logic_weaken(h,v->abContact),w);
    else if(i<2&&j==2) {
      Theorem inQ=fk_parent_q(v,i,w,left),both=fol_rewrite_reverse(fk_and(right,inQ),set_intersection_membership(w,v->im[2],v->q));
      hit=fk_set(both,logic_weaken(h,v->jqContact),w);
    } else if(i<2&&j==3) {
      Theorem both=fol_rewrite_reverse(fk_and(right,left),set_intersection_membership(w,v->im[3],v->im[i]));
      hit=fk_set(both,logic_weaken(h,i?v->dbContact:v->daContact),w);
    } else if(i==2&&j==3) {
      Theorem absent=set_disjoint_member(v->im[3],v->im[2],w,logic_weaken(h,v->djDisjoint),right);
      hit=fol_rewrite_reverse(logic_contradiction(left,absent,boolean.False),set_empty(w));
    } else if(i<2&&j==4) {
      Symbol out=unary(require_plane_complement(topology_state),v->q);
      Theorem in=topology_subset_member(w,v->im[4],out,logic_weaken(h,v->kOutside),right),absent=logic_and_right(fol_rewrite(in,topology_complement_member(w,v->q)));
      hit=fol_rewrite_reverse(logic_contradiction(fk_parent_q(v,i,w,left),absent,boolean.False),set_empty(w));
    } else {
      Theorem both=fol_rewrite_reverse(fk_and(right,left),set_intersection_membership(w,v->im[4],v->im[i]));
      hit=fk_set(both,logic_weaken(h,i==2?v->kjContact:v->kdContact),w);
    }
    v->parentBound[i][j]=set_subset_intro(meet,target,logic_curry(topology_matched(hit,set_in(w,target))));
  }
}
static Theorem fk_allowed(FiveK33 *v,unsigned e,unsigned d,unsigned id,Symbol w,Theorem eq) {
  Symbol ends[2];unsigned edges[]={e,d};Theorem hit[2];
  for(unsigned k=0;k<2;++k) {
    unsigned edge=edges[k],a=edge/3,b=3+edge%3;ends[k]=set_upair(v->a.points[a],v->a.points[b]);
    if(id!=a&&id!=b){fputs("five arcs: incidence target missing proved contact\n",stderr);exit(1);}
    hit[k]=fol_rewrite_reverse(logic_or_intro(eq,eq_value(w,v->a.points[id==a?b:a]),id==b),set_upair_membership(w,v->a.points[a],v->a.points[b]));
  }
  return fol_rewrite_reverse(fk_and(hit[0],hit[1]),set_intersection_membership(w,ends[0],ends[1]));
}
static Theorem fk_candidate_case(FiveK33 *v,unsigned e,unsigned d,unsigned id,Symbol w,Theorem eq,Theorem em,Theorem dm,Symbol target) {
  if((id==e/3||id==3+e%3)&&(id==d/3||id==3+d%3))return fk_allowed(v,e,d,id,w,eq);
  unsigned edge=v->omit[e][id]?e:d;
  if(!v->omit[edge][id]){fputs("five arcs: missing endpoint exclusion\n",stderr);exit(1);}
  Symbol h=get_thm(eq)->x;
  Theorem hit=fk_point(logic_weaken(h,edge==e?em:dm),eq,fk_image(v->a.curves[edge]));
  return logic_contradiction(hit,logic_weaken(h,v->omit[edge][id]),set_in(w,target));
}
static void fk_edge_contacts(FiveK33 *v) {
  for(unsigned e=0;e<9;++e)for(unsigned d=e+1;d<9;++d) {
    Symbol ei=fk_image(v->a.curves[e]),di=fk_image(v->a.curves[d]),meet=set_intersect2(ei,di),target=set_intersect2(set_upair(v->a.points[e/3],v->a.points[3+e%3]),set_upair(v->a.points[d/3],v->a.points[3+d%3])),w=set_subset_witness(meet,target),h=term(boolean.And,v->a.g,set_in(w,meet));
    Theorem both=fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(w,ei,di)),em=logic_and_left(both),dm=logic_and_right(both),answer;
    unsigned i=v->parent[e],j=v->parent[d];
    if(i==j) {
      Theorem a=fk_set(em,logic_weaken(h,v->halfImage[e]),w),b=fk_set(dm,logic_weaken(h,v->halfImage[d]),w);
      Theorem at=fol_rewrite_reverse(v->side[e]?fk_and(b,a):fk_and(a,b),set_intersection_membership(w,fk_image(v->half[i][0]),fk_image(v->half[i][1])));
      at=fk_set(at,logic_weaken(h,v->splitContact[i]),w);
      Theorem eq=fol_rewrite(at,set_singleton_membership(w,v->a.points[fk_centers[i]]));
      answer=fk_allowed(v,e,d,fk_centers[i],w,eq);
    } else {
      Theorem ep=topology_subset_member(w,ei,v->im[i],logic_weaken(h,v->sub[e]),em),dp=topology_subset_member(w,di,v->im[j],logic_weaken(h,v->sub[d]),dm);
      if(i>j){unsigned swap=i;i=j;j=swap;Theorem t=ep;ep=dp;dp=t;}
      Symbol parentMeet=set_intersect2(v->im[i],v->im[j]),candidates=fk_candidates(v,i,j);
      Theorem in=fol_rewrite_reverse(fk_and(ep,dp),set_intersection_membership(w,v->im[i],v->im[j]));
      in=topology_subset_member(w,parentMeet,candidates,logic_weaken(h,v->parentBound[i][j]),in);
      unsigned n=v->count[i][j];
      if(!n)answer=logic_contradiction(logic_from_truth(h,proof_refl(boolean.True)),fol_rewrite_reverse(fol_rewrite(in,set_empty(w)),bool_evaluate(unary(boolean.Not,boolean.True))),set_in(w,target));
      else if(n==1) {
        unsigned id=v->candidate[i][j][0];Theorem eq=fol_rewrite(in,set_singleton_membership(w,v->a.points[id]));
        answer=fk_candidate_case(v,e,d,id,w,eq,em,dm,target);
      } else {
        unsigned a=v->candidate[i][j][0],b=v->candidate[i][j][1];Theorem cases=fol_rewrite(in,set_upair_membership(w,v->a.points[a],v->a.points[b])),branches[2];
        for(unsigned k=0;k<2;++k) {unsigned id=k?b:a;Symbol branch=term(boolean.And,h,eq_value(w,v->a.points[id]));branches[k]=fk_candidate_case(v,e,d,id,w,logic_and_right(logic_assume(branch)),em,dm,target);}
        answer=logic_or_cases(cases,branches[0],branches[1]);
      }
    }
    v->a.contacts[e][d]=set_subset_intro(meet,target,logic_curry(answer));
  }
}
static Theorem five_arcs_k33_embedding(void) {
  const char *deps[]={"arc-endpoints-distinct","curve-endpoints","arc-split-interior","arc-reversed","reversed-endpoints","reversed-image"};
  for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_real_theorem(topology_state,real_challenge("real-set-membership"));
  FolFold base[12],folds[27];topology_uniform_scopes(base);
  FolOperator ops[]={
    {require_five_arcs(topology_state),0,2},{require_two_crosscuts(topology_state),0,2},{require_crosscut_join(topology_state),0,2},{require_outer_crosscut(topology_state),0,2},
    {require_arc_decomposition(topology_state),0,2},{require_arc_target_contacts(topology_state),0,2},
    {require_plane_arc(topology_state),0,1},{require_curve_image(topology_state),0,1},{require_curve_image_on(topology_state),0,2},
    {require_subarc(topology_state),0,2},{require_reversed_curve(topology_state),0,1},{require_graph_injective_on(topology_state),0,2},
    {require_intersection(topology_state),0,2},{sets.Disjoint,0,2},{sets.Union2,0,2},
    {require_plane_complement(topology_state),0,1},{require_real_unit_interval(topology_state),0,0},{require_real_interval(topology_state),0,2},
    {require_k33_embedding(topology_state),0,2},{require_k33_vertices(topology_state),0,1},
    {require_function_graph(topology_state),2,2},{require_function(topology_state),0,1},{require_function_domain(topology_state),0,1},
    {require_is_list(topology_state),0,1},{require_natural(topology_state),0,1},{require_successor(topology_state),0,1},{require_coordinate_extrema(topology_state),0,2}};
  fol_operators_begin(folds,27,ops);ThmBody law=fk_law("five-arcs-k33-embedding");FiveK33 v={0};v.a.g=law.x;
  proof_profile_enter("five arcs K33: vertices and parent contacts");fk_read(&v);fk_vertices(&v);fk_parent_bounds(&v);proof_profile_leave();
  proof_profile_enter("five arcs K33: four splits and nine edges");for(unsigned i=0;i<4;++i)fk_split(&v,i);fk_edges(&v);proof_profile_leave();
  proof_profile_enter("five arcs K33: 36 edge contacts");fk_edge_contacts(&v);proof_profile_leave();
  proof_profile_enter("five arcs K33: finite family assembly");Symbol vertices,family;Theorem embedding=topology_k33_assemble(&v.a,&vertices,&family);
  Theorem result=fol_exists_intro(law.y,fk_pair(vertices,family),embedding);proof_profile_leave();
  fol_operators_end(folds,27);topology_uniform_end(base);return result;
}
static Theorem jordan_complement_disconnected(void) {
  const char *deps[]={"connected-complement-five-arcs","five-arcs-k33-embedding","continuous-k33-obstruction"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold base[12],folds[7];topology_uniform_scopes(base);
  FolOperator ops[]={{require_five_arcs(topology_state),0,2},{require_k33_embedding(topology_state),0,2},{require_simple_closed_curve(topology_state),0,1},{require_plane_connected(topology_state),0,1},{require_curve_image(topology_state),0,1},{require_plane_complement(topology_state),0,1},{require_coordinate_extrema(topology_state),0,2}};
  fol_operators_begin(folds,7,ops);ThmBody law=fk_law("jordan-complement-disconnected");Symbol conn=unary(require_plane_connected(topology_state),unary(require_plane_complement(topology_state),fk_image(X))),h=term(boolean.And,law.x,conn);
  Theorem ex=topology_implication("connected-complement-five-arcs",X,X,logic_assume(h));Symbol w=fol_witness(get_thm(ex)->y,true);Theorem data=fol_exists_eliminate(ex);
  Theorem five=logic_and_right(data);ex=topology_implication("five-arcs-k33-embedding",fk_pair(fk_image(X),unary(boolean.P0,w)),unary(boolean.P1,w),five);
  Symbol embedding=fol_witness(get_thm(ex)->y,true);Theorem proved=fol_exists_eliminate(ex);
  Theorem absurd=topology_implication("continuous-k33-obstruction",unary(boolean.P0,embedding),unary(boolean.P1,embedding),proved);
  Theorem result=topology_negate_after_contradiction(absurd);fol_operators_end(folds,7);topology_uniform_end(base);return result;
}
TopologyDerivation topology_five_arcs_k33_derivation(const char *name) {
  if(!strcmp(name,"five-arcs-k33-embedding"))return five_arcs_k33_embedding;
  if(!strcmp(name,"jordan-complement-disconnected"))return jordan_complement_disconnected;
  return NULL;
}
