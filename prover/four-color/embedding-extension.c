#include "internal.h"
#include "definitions/auxiliary.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/snip.h"
#include "definitions/functions.h"
#include "definitions/graphs.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/sets/algebra.h"

#include <string.h>

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}
static Symbol neg(Symbol x){return unary(boolean.Not,x);}
static Theorem truth(Symbol g,Theorem th){return logic_from_truth(g,proof_equation(th));}
static Theorem exact(Symbol g,Theorem th){return truth(g,eq_introduce(th));}
static Theorem fact(DefinitionState *s,const char *name,Symbol a,Symbol b,Symbol g){return truth(g,four_color_finitary_fact(s,name,a,b));}
static Theorem apply(Theorem law,Theorem arg){return logic_apply(law,fol_align_conclusion(arg,view(get_thm(law)->y,boolean.Impl).x));}
static Theorem chain(Theorem a,Theorem b){
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(x.y,y.y)));
}
static Theorem rewrite(Theorem proof,Theorem equal){
  return logic_eq_rewrite(fol_align_conclusion(proof,view(get_thm(equal)->y,equality_axioms.Eq).x),equal);
}
static Theorem refute(Symbol test,Theorem falsehood){
  return fol_rewrite(logic_curry(falsehood),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}
static Theorem decide(Symbol g,Symbol test){return truth(g,boolean_tautology(term(boolean.Or,test,neg(test)),1,&test));}

static Theorem subset_member(Symbol a,Symbol b,Symbol x,Theorem subset,Theorem member){
  Symbol g=get_thm(member)->x;
  return apply(apply(truth(g,set_subset_eliminate(x,a,b)),logic_weaken(g,subset)),member);
}
static Theorem move_member(Symbol a,Theorem member,Theorem equal){return rewrite(member,logic_eq_argument(sets.In,equal,a,false));}
static Theorem select_member(Symbol select,Symbol x,Theorem definition){
  ThmBody d=view(get_thm(definition)->f,select);
  Theorem display=proof_congruence(sets.In,proof_refl(x),definition);
  Theorem selectLaw=set_select_membership(x,d.x,d.y);
  Theorem test=proof_congruence(boolean.And,proof_refl(set_in(x,d.x)),fol_evaluate(x,d.y));
  return proof_trans(proof_trans(display,selectLaw),test);
}

typedef struct {
  DefinitionState *s;
  Symbol m,r,a,h,K,B,H,at,D[2],edge[2],node[2],face[2];
  Theorem base,occurs,minimal,patch,valid[2],plain[2];
} Extension;

static Symbol image(const Extension *p,Symbol x){return term(p->at,p->h,x);}
static Symbol extended(const Extension *p,Symbol x){return term(p->H,X,x);}
static Symbol step(const Extension *p,Symbol graph,Symbol x){return term(p->at,graph,x);}
static Symbol edge(const Extension *p,unsigned side,Symbol x){return step(p,p->edge[side],x);}
static Symbol node(const Extension *p,unsigned side,Symbol x){return step(p,p->node[side],x);}
static Symbol advance(const Extension *p,Symbol graph){return term(p->at,ctx_lift(graph),context.Bvar0);}

static Extension extension(DefinitionState *s,Theorem base){
  Symbol g=get_thm(base)->x,m=p0(p0(X)),r=p1(p0(X)),a=p0(p1(X)),h=p1(p1(X));
  Symbol e=require_map_edge(s),n=require_map_node(s),f=require_map_face(s),D=require_map_darts(s);
  Theorem occurs=logic_and_left(base),minimal=logic_and_right(base);
  Theorem patch=apply(fact(s,"embedding-occurs-patch",p0(X),p1(X),g),occurs);
  Theorem valid=apply(fact(s,"embedding-patch-valid",m,r,g),patch);
  Theorem ambient=apply(fact(s,"embedding-occurs-ambient-valid",p0(X),p1(X),g),occurs);
  Theorem shape=apply(fact(s,"embedding-patch-geometry",m,r,g),patch);
  Theorem geom=fol_rewrite(shape,opened(require_map_patch_geometry(s),m,r));
  Theorem sourcePlain=logic_and_left(logic_and_right(logic_and_right(geom)));
  Theorem eligible=apply(fact(s,"minimal-map-eligible",a,Y,g),minimal);
  Theorem details=fol_rewrite(eligible,opened(require_map_eligible(s),a,a));
  Theorem ambientPlain=logic_and_left(logic_and_right(logic_and_right(details)));
  Symbol plain=require_map_plain(s);
  return (Extension){.s=s,.m=m,.r=r,.a=a,.h=h,.K=term(require_map_ring_kernel(s),m,r),
    .B=term(require_map_embedding_disk_carrier(s),m,r),.H=require_map_embedding_extension(s),.at=require_graph_apply(s),
    .D={unary(D,m),unary(D,a)},.edge={unary(e,m),unary(e,a)},.node={unary(n,m),unary(n,a)},.face={unary(f,m),unary(f,a)},
    .base=base,.occurs=occurs,.minimal=minimal,.patch=patch,.valid={valid,ambient},
    .plain={fol_rewrite(sourcePlain,opened(plain,m,m)),fol_rewrite(ambientPlain,opened(plain,a,a))}};
}

static Theorem extension_source_live(const Extension *p,Symbol x,Theorem in){
  DefinitionState *s=p->s;
  Theorem def=opened(require_map_embedding_disk_carrier(s),p->m,p->r);
  return logic_and_left(fol_rewrite(in,select_member(require_select(s),x,def)));
}

static Theorem extension_field_live(const Extension *p,unsigned s,unsigned f,Symbol x,Theorem live){
  DefinitionState *d=p->s;Symbol g=get_thm(live)->x,m=s?p->a:p->m,op=require_map_closed(d);
  Theorem fields=fol_rewrite(fact(d,"map-closed-carrier",m,Y,g),opened(op,m,p->D[s]));
  Theorem each=f==0?logic_and_left(fields):f==1?logic_and_left(logic_and_right(fields)):logic_and_right(logic_and_right(fields));
  Symbol field=f==0?p->edge[s]:f==1?p->node[s]:p->face[s];
  Theorem rows=fol_rewrite(each,opened(require_closed_under(d),p->D[s],field));
  return apply(fol_all_eliminate(rows,x),live);
}

static Theorem extension_edge_twice(const Extension *p,unsigned s,Symbol x,Theorem live){
  Symbol g=get_thm(live)->x;
  return logic_and_left(apply(fol_all_eliminate(logic_weaken(g,p->plain[s]),x),live));
}

static Theorem extension_image_data(const Extension *p,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x;
  Theorem input=bool_implications_conjoin(logic_weaken(g,p->occurs),in);
  return apply(fact(p->s,"embedding-occurs-kernel-face-step",X,x,g),input);
}

static Theorem extension_original_edge(const Extension *p,Symbol x,Theorem in,Theorem mate){
  Symbol g=get_thm(in)->x;
  Theorem data=bool_implications_conjoin(logic_weaken(g,p->occurs),bool_implications_conjoin(logic_weaken(g,p->minimal),bool_implications_conjoin(in,mate)));
  return apply(fact(p->s,"embedding-occurs-kernel-edge-preserving",X,x,g),data);
}

static Theorem extension_boundary_cases(const Extension *p,Symbol x,Theorem off,Theorem noX,Theorem noE){
  Symbol g=get_thm(off)->x;
  Theorem data=bool_implications_conjoin(logic_weaken(g,p->patch),bool_implications_conjoin(off,bool_implications_conjoin(noX,noE)));
  return apply(fact(p->s,"embedding-patch-off-perimeter-kernel-cases",pair(p->m,p->r),x,g),data);
}

static Theorem extension_value(const Extension *p,Symbol x,Theorem off){
  Symbol g=get_thm(off)->x;
  Theorem guard=bool_implications_conjoin(logic_weaken(g,p->base),off);
  return apply(fact(p->s,"embedding-occurs-extension-values",X,x,g),guard);
}

static Theorem extension_disk_node(const Extension *p,Symbol x,Theorem off){
  Symbol g=get_thm(off)->x;
  Theorem input=bool_implications_conjoin(logic_weaken(g,p->patch),off);
  return apply(fact(p->s,"embedding-patch-off-perimeter-node",pair(p->m,p->r),x,g),input);
}

static Theorem extension_kernel_disk(const Extension *p,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x;
  Theorem subset=apply(fact(p->s,"embedding-patch-kernel-off-perimeter",pair(p->m,p->r),Y,g),logic_weaken(g,p->patch));
  return subset_member(p->K,p->B,x,subset,in);
}

static Theorem extension_select_ite(Symbol q,Theorem known,bool yes){
  Symbol g=get_thm(known)->x;
  ThmBody row=view(q,conditional.Ite),values=view(row.y,boolean.Pair);
  Symbol test=row.x,x=values.x,y=values.y,condition=yes?test:neg(test);
  Theorem chosen;
  if(yes)chosen=proof_trans(ite_same_then(test,x,y,x),ite_diagonal(test,x));
  else{
    Theorem swap=ite_rewrite(proof_refl(condition),proof_symm(ite_swap(test,y,x)),proof_refl(y));
    chosen=proof_trans(proof_trans(swap,ite_same_then(condition,y,x,y)),ite_diagonal(condition,y));
  }
  ConditionalEquation folded=conditional_selection(condition,q,yes?x:y,chosen);
  Theorem branch=conditional_predicate_with_round(folded,logic_proposition(condition));
  return apply(truth(g,branch),known);
}

static Theorem extension_compute(const Extension *p,Symbol x,Theorem a,Theorem e,Theorem n,unsigned side){
  Symbol g=get_thm(a)->x;
  Theorem d=opened(p->H,X,x);Symbol fields=get_thm(d)->f;
  Theorem first=chain(exact(g,d),extension_select_ite(fields,a,side==0));
  if(side==0)return first;
  Symbol second=view(get_thm(first)->y,equality_axioms.Eq).y;
  Theorem other=chain(first,extension_select_ite(second,e,side==1));
  if(side==1)return other;
  Symbol third=view(get_thm(other)->y,equality_axioms.Eq).y;
  return chain(other,extension_select_ite(third,n,true));
}

static Theorem extension_by_edge_value(const Extension *p,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x,ex=edge(p,0,x),test=set_in(x,p->K),h=both(g,test),j=both(g,neg(test));
  Theorem cases=decide(g,test),xIn=logic_and_right(logic_assume(h));
  Theorem first=extension_compute(p,x,xIn,0,0,0);
  Theorem link=extension_original_edge(p,x,xIn,logic_weaken(h,in));
  Theorem live=logic_and_left(extension_image_data(p,x,xIn));
  Theorem returnEdge=extension_edge_twice(p,1,image(p,x),live);
  Theorem change=chain(fol_object_congruence(link,advance(p,p->edge[1])),returnEdge);
  Theorem head=chain(first,logic_eq_symmetry(change));
  Theorem no=extension_compute(p,x,logic_and_right(logic_assume(j)),logic_weaken(j,in),0,1);
  Symbol goal=eq_value(extended(p,x),edge(p,1,image(p,ex)));
  return logic_or_cases(cases,fol_align_conclusion(head,goal),fol_align_conclusion(no,goal));
}

static Theorem extension_value_liveness(const Extension *p,Symbol x,Theorem off,Theorem h0,Theorem he,Theorem hn){
  Symbol g=get_thm(off)->x,ex=edge(p,0,x),nx=node(p,0,x),A=set_in(x,p->K),B=set_in(ex,p->K),U=extended(p,x);
  Symbol a=both(g,A),rest=both(g,neg(A)),b=both(rest,B),n=both(rest,neg(B)),goal=set_in(U,p->D[1]);
  Theorem cases=decide(g,A),xIn=logic_and_right(logic_assume(a));
  Theorem xLive=logic_and_left(extension_image_data(p,x,xIn));
  Theorem xValue=apply(logic_weaken(a,h0),xIn);
  Theorem first=move_member(p->D[1],xLive,logic_eq_symmetry(xValue));
  Theorem edgeCase=decide(rest,B),exIn=logic_and_right(logic_assume(b));
  Theorem exLive=logic_and_left(extension_image_data(p,ex,exIn));
  Theorem eLive=extension_field_live(p,1,0,image(p,ex),exLive);
  Theorem second=move_member(p->D[1],eLive,logic_eq_symmetry(apply(logic_weaken(b,he),exIn)));
  Theorem noX=logic_weaken(n,logic_and_right(logic_assume(rest))),noE=logic_and_right(logic_assume(n));
  Theorem allowed=logic_and_right(extension_boundary_cases(p,x,logic_weaken(n,off),noX,noE));
  Theorem nxLive=logic_and_left(extension_image_data(p,nx,allowed));
  Theorem eNxLive=extension_field_live(p,1,0,image(p,nx),nxLive);
  Theorem fNxLive=extension_field_live(p,1,2,edge(p,1,image(p,nx)),eNxLive);
  Theorem nValue=apply(logic_weaken(n,hn),bool_implications_conjoin(noX,noE));
  Theorem third=move_member(p->D[1],fNxLive,logic_eq_symmetry(nValue));
  Theorem latter=logic_or_cases(edgeCase,fol_align_conclusion(second,goal),fol_align_conclusion(third,goal));
  return logic_or_cases(cases,fol_align_conclusion(first,goal),latter);
}

static Theorem extension_values(const Extension *p,Symbol x,Theorem off){
  Symbol g=get_thm(off)->x,ex=edge(p,0,x),a=set_in(x,p->K),e=set_in(ex,p->K);
  Symbol h=both(g,a),j=both(g,e),k=both(g,both(neg(a),neg(e)));
  Theorem xValue=logic_curry(extension_compute(p,x,logic_and_right(logic_assume(h)),0,0,0));
  Theorem eValue=logic_curry(extension_by_edge_value(p,x,logic_and_right(logic_assume(j))));
  Theorem no=logic_and_right(logic_assume(k)),noX=logic_and_left(no),noE=logic_and_right(no);
  Theorem row=extension_boundary_cases(p,x,logic_weaken(k,off),noX,noE);
  Theorem nValue=logic_curry(extension_compute(p,x,noX,noE,logic_and_right(row),2));
  Theorem live=extension_value_liveness(p,x,off,xValue,eValue,nValue);
  return bool_implications_conjoin(live,bool_implications_conjoin(xValue,bool_implications_conjoin(eValue,nValue)));
}

static Theorem extension_h0(const Extension *p,Symbol x,Theorem off,Theorem in){
  return apply(logic_and_left(logic_and_right(extension_value(p,x,off))),in);
}
static Theorem extension_he(const Extension *p,Symbol x,Theorem off,Theorem in){
  return apply(logic_and_left(logic_and_right(logic_and_right(extension_value(p,x,off)))),in);
}
static Theorem extension_hn(const Extension *p,Symbol x,Theorem off,Theorem noX,Theorem noE){
  Theorem law=logic_and_right(logic_and_right(logic_and_right(extension_value(p,x,off))));
  return apply(law,bool_implications_conjoin(noX,noE));
}

static Theorem extension_chord_cases(const Extension *p,Symbol x,Theorem off,Theorem mate){
  DefinitionState *s=p->s;Symbol g=get_thm(off)->x,ex=edge(p,0,x);
  Theorem def=opened(require_map_embedding_disk_carrier(s),p->m,p->r);
  Theorem a=fol_rewrite(off,proof_congruence(sets.In,proof_refl(x),def));
  Theorem b=fol_rewrite(mate,proof_congruence(sets.In,proof_refl(ex),def));
  return apply(fact(s,"embedding-patch-source-chordless",pair(p->m,p->r),x,g),bool_implications_conjoin(logic_weaken(g,p->patch),bool_implications_conjoin(a,b)));
}

static Theorem extension_edge_law(const Extension *p,Symbol x,Theorem off,Theorem mate){
  Symbol g=get_thm(off)->x,b=context.Bvar0,ex=edge(p,0,x),here=extended(p,x),there=extended(p,ex),goal=eq_value(there,edge(p,1,here));
  Theorem cases=extension_chord_cases(p,x,off,mate);
  ThmBody options=view(get_thm(cases)->y,boolean.Or);
  Symbol first=both(g,options.x),second=both(g,options.y);
  Theorem firstK=logic_and_right(logic_assume(first)),firstOff=logic_weaken(first,off),firstMate=logic_weaken(first,mate);
  Theorem twice=extension_edge_twice(p,0,x,extension_source_live(p,x,firstOff));
  Theorem inner=rewrite(firstK,logic_eq_argument(sets.In,logic_eq_symmetry(twice),p->K,false));
  Theorem eValue=extension_he(p,ex,firstMate,inner),xValue=extension_h0(p,x,firstOff,firstK);
  Symbol target=term(p->at,ctx_lift(p->edge[1]),term(p->at,ctx_lift(p->h),b));
  Theorem clean=chain(eValue,fol_object_congruence(twice,target));
  Theorem a=chain(clean,fol_object_congruence(logic_eq_symmetry(xValue),advance(p,p->edge[1])));
  Theorem secondK=logic_and_right(logic_assume(second));
  Theorem start=extension_he(p,x,logic_weaken(second,off),secondK);
  Theorem new=extension_h0(p,ex,logic_weaken(second,mate),secondK);
  Theorem live=logic_and_left(extension_image_data(p,ex,secondK));
  Theorem cycle=extension_edge_twice(p,1,image(p,ex),live);
  Theorem result=chain(new,logic_eq_symmetry(chain(fol_object_congruence(start,advance(p,p->edge[1])),cycle)));
  return logic_or_cases(cases,fol_align_conclusion(a,goal),fol_align_conclusion(result,goal));
}

static Theorem extension_rotation(const Extension *p,unsigned side,Symbol x,Theorem live){
  Symbol g=get_thm(live)->x,m=side?p->a:p->m;
  return apply(fact(p->s,"map-rotation-products",m,x,g),bool_implications_conjoin(logic_weaken(g,p->valid[side]),live));
}

static Theorem extension_node_from_kernel(const Extension *p,Symbol x,Theorem off,Theorem in){
  DefinitionState *s=p->s;Symbol g=get_thm(in)->x,nx=node(p,0,x),hx=image(p,x),nhx=node(p,1,hx);
  Theorem law=apply(fact(s,"embedding-occurs-kernel-face-predecessor",X,x,g),bool_implications_conjoin(logic_weaken(g,p->occurs),in));
  Theorem nxOff=logic_and_left(extension_disk_node(p,x,off)),xValue=extension_h0(p,x,off,in);
  Theorem nxValue=extension_he(p,nx,nxOff,logic_and_left(law));
  Theorem value=fol_object_congruence(logic_and_right(logic_and_right(law)),advance(p,p->edge[1]));
  Theorem xLive=logic_and_left(extension_image_data(p,x,in));
  Theorem nLive=extension_field_live(p,1,1,hx,xLive),done=extension_edge_twice(p,1,nhx,nLive);
  Theorem display=fol_object_congruence(logic_eq_symmetry(xValue),advance(p,p->node[1]));
  return chain(chain(chain(nxValue,value),done),display);
}

static Theorem extension_second_kernel(const Extension *p,Symbol x,Theorem eIn,Theorem nodeInfo){
  DefinitionState *s=p->s;Symbol g=get_thm(eIn)->x,b=context.Bvar0,ex=edge(p,0,x),nx=node(p,0,x),nnx=node(p,0,nx);
  Theorem area=fact(s,"map-ring-kernel-face-closed",p->m,p->r,g),closed=logic_and_right(area);
  Theorem read=fol_rewrite(closed,opened(require_closed_under(s),p->K,p->face[0]));
  Theorem fs=apply(fol_all_eliminate(read,ex),eIn);
  Theorem nxOff=logic_and_left(nodeInfo),nxLive=extension_source_live(p,nx,nxOff);
  Theorem nnLive=extension_field_live(p,0,1,nx,nxLive);
  Theorem move=fol_object_congruence(logic_eq_symmetry(logic_and_right(nodeInfo)),term(p->at,ctx_lift(p->face[0]),term(p->at,ctx_lift(p->edge[0]),b)));
  Theorem products=extension_rotation(p,0,nnx,nnLive);
  Theorem equality=chain(move,logic_and_left(logic_and_right(products)));
  return move_member(p->K,fs,equality);
}

static Theorem extension_close_node_cycle(const Extension *p,Symbol x,Theorem a,Theorem b,Theorem cube,Theorem nextLive){
  DefinitionState *s=p->s;Symbol g=get_thm(a)->x,nx=node(p,0,x),next=extended(p,nx),v=context.Bvar0;
  Theorem out=chain(b,fol_object_congruence(a,advance(p,p->node[1])));
  Theorem from=fol_object_congruence(logic_eq_symmetry(cube),term(p->H,ctx_lift(X),v));
  Theorem cycle=chain(from,out);
  Theorem data=bool_implications_conjoin(logic_weaken(g,p->minimal),nextLive);
  Theorem cubed=logic_and_left(logic_and_right(apply(fact(s,"map-minimal-cubic",p->a,next,g),data)));
  return logic_eq_symmetry(chain(fol_object_congruence(cycle,advance(p,p->node[1])),cubed));
}

static Theorem extension_node_to_kernel(const Extension *p,Symbol x,Theorem off,Theorem noX,Theorem nxIn){
  Symbol g=get_thm(off)->x,ex=edge(p,0,x),nx=node(p,0,x),nnx=node(p,0,nx),test=set_in(ex,p->K);
  Symbol yes=both(g,test),no=both(g,neg(test)),goal=eq_value(extended(p,nx),node(p,1,extended(p,x)));
  Theorem cases=decide(g,test),aOff=logic_weaken(yes,off),aIn=logic_weaken(yes,nxIn);
  Theorem rows=extension_disk_node(p,x,aOff),nxOff=logic_and_left(rows);
  Theorem nnxIn=extension_second_kernel(p,x,logic_and_right(logic_assume(yes)),rows);
  Theorem nnxOff=logic_and_left(extension_disk_node(p,nx,nxOff));
  Theorem s1=extension_node_from_kernel(p,nx,nxOff,aIn),s2=extension_node_from_kernel(p,nnx,nnxOff,nnxIn);
  Theorem nextLive=logic_and_left(extension_value(p,nx,nxOff));
  Theorem first=extension_close_node_cycle(p,x,s1,s2,logic_and_right(rows),nextLive);
  Theorem secondOff=logic_weaken(no,off),secondIn=logic_weaken(no,nxIn);
  Theorem exact=extension_hn(p,x,secondOff,logic_weaken(no,noX),logic_and_right(logic_assume(no)));
  Theorem original=extension_h0(p,nx,logic_and_left(extension_disk_node(p,x,secondOff)),secondIn);
  Theorem live=logic_and_left(extension_image_data(p,nx,secondIn));
  Theorem last=logic_and_left(extension_rotation(p,1,image(p,nx),live));
  Theorem computed=chain(fol_object_congruence(exact,advance(p,p->node[1])),last);
  return logic_or_cases(cases,fol_align_conclusion(first,goal),fol_align_conclusion(chain(original,logic_eq_symmetry(computed)),goal));
}

static Theorem extension_edge_when_both_out(const Extension *p,Symbol x,Theorem off,Theorem noX,Theorem noN){
  Symbol g=get_thm(off)->x,ex=edge(p,0,x),test=set_in(ex,p->K),h=both(g,neg(test));
  Theorem field=extension_boundary_cases(p,x,logic_weaken(h,off),logic_weaken(h,noX),logic_and_right(logic_assume(h)));
  Theorem in=logic_and_right(field),deny=fol_align_conclusion(logic_weaken(h,noN),neg(get_thm(in)->y));
  Theorem impossible=logic_contradiction(in,deny,boolean.False),doubled=refute(neg(test),impossible);
  return fol_rewrite(doubled,boolean_equation(neg(neg(test)),test,1,&test));
}

static Theorem extension_node_law(const Extension *p,Symbol x,Theorem off){
  Symbol g=get_thm(off)->x,nx=node(p,0,x),nnx=node(p,0,nx),A=set_in(x,p->K),B=set_in(nx,p->K);
  Symbol a=both(g,A),rest=both(g,neg(A)),b=both(rest,B),c=both(rest,neg(B));
  Symbol goal=eq_value(extended(p,nx),node(p,1,extended(p,x)));
  Theorem cases=decide(g,A),first=extension_node_from_kernel(p,x,logic_weaken(a,off),logic_and_right(logic_assume(a)));
  Theorem next=decide(rest,B),noX=logic_and_right(logic_assume(rest));
  Theorem second=extension_node_to_kernel(p,x,logic_weaken(b,off),logic_weaken(b,noX),logic_and_right(logic_assume(b)));
  Theorem offC=logic_weaken(c,off),noN=logic_and_right(logic_assume(c));
  Theorem eIn=extension_edge_when_both_out(p,x,offC,logic_weaken(c,noX),noN);
  Theorem rows=extension_disk_node(p,x,offC),nxOff=logic_and_left(rows);
  Theorem nnIn=extension_second_kernel(p,x,eIn,rows);
  Theorem nnOff=logic_and_left(extension_disk_node(p,nx,nxOff));
  Theorem s1=extension_node_to_kernel(p,nx,nxOff,noN,nnIn),s2=extension_node_from_kernel(p,nnx,nnOff,nnIn);
  Theorem live=logic_and_left(extension_value(p,nx,nxOff));
  Theorem third=extension_close_node_cycle(p,x,s1,s2,logic_and_right(rows),live);
  Theorem restCases=logic_or_cases(next,fol_align_conclusion(second,goal),fol_align_conclusion(third,goal));
  return logic_or_cases(cases,fol_align_conclusion(first,goal),restCases);
}

static Theorem extension_full_pair(const Extension *p,Symbol x,Symbol y,Theorem xIn,Theorem yIn,Theorem equal){
  Symbol g=get_thm(equal)->x;
  Theorem points=bool_implications_conjoin(xIn,bool_implications_conjoin(yIn,equal));
  Theorem given=bool_implications_conjoin(logic_weaken(g,p->occurs),bool_implications_conjoin(logic_weaken(g,p->minimal),points));
  return apply(fact(p->s,"embedding-occurs-kernel-full",X,pair(x,y),g),given);
}

static Theorem extension_original_injective(const Extension *p,Symbol x,Symbol y,Theorem xIn,Theorem yIn,Theorem equal){
  Symbol g=get_thm(equal)->x;
  Theorem points=bool_implications_conjoin(xIn,bool_implications_conjoin(yIn,equal));
  Theorem given=bool_implications_conjoin(logic_weaken(g,p->occurs),bool_implications_conjoin(logic_weaken(g,p->minimal),points));
  return apply(fact(p->s,"embedding-occurs-kernel-injective",X,pair(x,y),g),given);
}

static Theorem extension_preserves_node(const Extension *p,Symbol x,Theorem off){
  Symbol g=get_thm(off)->x;
  return apply(fact(p->s,"embedding-occurs-extension-node",X,x,g),bool_implications_conjoin(logic_weaken(g,p->base),off));
}

static Theorem extension_preserves_edge(const Extension *p,Symbol x,Theorem off,Theorem offMate){
  Symbol g=get_thm(off)->x;
  Theorem fields=bool_implications_conjoin(off,offMate);
  return apply(fact(p->s,"embedding-occurs-extension-edge",X,x,g),bool_implications_conjoin(logic_weaken(g,p->base),fields));
}

static Theorem extension_node_inj(const Extension *p,Symbol x,Symbol y,Theorem xOff,Theorem yOff,Theorem equal){
  Symbol b=context.Bvar0;
  Theorem a=logic_and_right(extension_disk_node(p,x,xOff)),c=logic_and_right(extension_disk_node(p,y,yOff));
  Symbol twice=term(p->at,ctx_lift(p->node[0]),term(p->at,ctx_lift(p->node[0]),b));
  Theorem points=fol_object_congruence(equal,twice);
  return chain(chain(logic_eq_symmetry(a),points),c);
}

static Theorem extension_equal_derivative(const Extension *p,Theorem equal,Theorem xStep,Theorem yStep,unsigned f){
  Symbol graph=f==0?p->edge[1]:p->node[1];
  return chain(chain(xStep,fol_object_congruence(equal,advance(p,graph))),logic_eq_symmetry(yStep));
}

static Theorem extension_compare_to_kernel(const Extension *p,Symbol x,Symbol y,Theorem xOff,Theorem yOff,
                                           Theorem xIn,Theorem equal){
  DefinitionState *s=p->s;Symbol g=get_thm(xIn)->x,ey=edge(p,0,y),ny=node(p,0,y),nx=node(p,0,x),enx=edge(p,0,nx);
  Symbol test=set_in(y,p->K),eTest=set_in(ey,p->K),a=both(g,test),rest=both(g,neg(test)),k=both(rest,eTest),n=both(rest,neg(eTest));
  Theorem xValue=extension_h0(p,x,xOff,xIn),cases=decide(g,test),yIn=logic_and_right(logic_assume(a));
  Theorem yValue=extension_h0(p,y,logic_weaken(a,yOff),yIn);
  Theorem readers=chain(chain(logic_eq_symmetry(logic_weaken(a,xValue)),logic_weaken(a,equal)),yValue);
  Theorem first=extension_original_injective(p,x,y,logic_weaken(a,xIn),yIn,readers);
  Theorem next=decide(rest,eTest),eyIn=logic_and_right(logic_assume(k));
  Theorem eValue=extension_he(p,y,logic_weaken(k,yOff),eyIn);
  Theorem from=chain(chain(logic_eq_symmetry(eValue),logic_eq_symmetry(logic_weaken(k,equal))),logic_weaken(k,xValue));
  Theorem full=extension_full_pair(p,ey,x,eyIn,logic_weaken(k,xIn),from);
  Theorem inv=extension_edge_twice(p,0,y,extension_source_live(p,y,logic_weaken(k,yOff)));
  Theorem second=chain(logic_eq_symmetry(full),inv);

  Theorem noY=logic_weaken(n,logic_and_right(logic_assume(rest))),noE=logic_and_right(logic_assume(n));
  Theorem left=logic_weaken(n,xOff),right=logic_weaken(n,yOff),nxOff=logic_and_left(extension_disk_node(p,x,left));
  Theorem nyOff=logic_and_left(extension_disk_node(p,y,right));
  Theorem nyIn=logic_and_right(extension_boundary_cases(p,y,right,noY,noE));
  Theorem pred=apply(fact(s,"embedding-occurs-kernel-face-predecessor",X,x,n),bool_implications_conjoin(logic_weaken(n,p->occurs),logic_weaken(n,xIn)));
  Theorem exIn=logic_and_left(pred);
  Theorem before=extension_he(p,nx,nxOff,exIn),after=extension_h0(p,ny,nyOff,nyIn);
  Theorem nxRelation=extension_preserves_node(p,x,left),nyRelation=extension_preserves_node(p,y,right);
  Theorem value=extension_equal_derivative(p,logic_weaken(n,equal),nxRelation,nyRelation,1);
  Theorem lifted=chain(chain(logic_eq_symmetry(before),value),after);
  Theorem hinge=extension_full_pair(p,enx,ny,exIn,nyIn,lifted);
  Theorem twice=extension_edge_twice(p,0,nx,extension_source_live(p,nx,nxOff));
  Theorem same=chain(logic_eq_symmetry(twice),hinge);
  Theorem third=extension_node_inj(p,x,y,left,right,same);
  Symbol goal=eq_value(x,y);
  Theorem further=logic_or_cases(next,fol_align_conclusion(second,goal),fol_align_conclusion(third,goal));
  return logic_or_cases(cases,fol_align_conclusion(first,goal),further);
}

static Theorem extension_compare_node_kernel(const Extension *p,Symbol x,Symbol y,Theorem xOff,Theorem yOff,
                                                Theorem nxIn,Theorem equal){
  Symbol nx=node(p,0,x),ny=node(p,0,y);
  Theorem a=extension_preserves_node(p,x,xOff),b=extension_preserves_node(p,y,yOff);
  Theorem evidence=extension_equal_derivative(p,equal,a,b,1);
  Theorem first=logic_and_left(extension_disk_node(p,x,xOff)),second=logic_and_left(extension_disk_node(p,y,yOff));
  Theorem points=extension_compare_to_kernel(p,nx,ny,first,second,nxIn,evidence);
  return extension_node_inj(p,x,y,xOff,yOff,points);
}

static Theorem extension_compare_outside(const Extension *p,Symbol x,Symbol y,Theorem xOff,Theorem yOff,
                                         Theorem noX,Theorem noY,Theorem equal){
  Symbol g=get_thm(equal)->x,nx=node(p,0,x),ny=node(p,0,y),ex=edge(p,0,x),ey=edge(p,0,y),b=context.Bvar0;
  Symbol A=set_in(nx,p->K),B=set_in(ny,p->K),a=both(g,A),rest=both(g,neg(A)),d=both(rest,B),e=both(rest,neg(B)),goal=eq_value(x,y);
  Theorem cases=decide(g,A),nxIn=logic_and_right(logic_assume(a));
  Theorem first=extension_compare_node_kernel(p,x,y,logic_weaken(a,xOff),logic_weaken(a,yOff),nxIn,logic_weaken(a,equal));
  Theorem next=decide(rest,B),nyIn=logic_and_right(logic_assume(d));
  Theorem second=extension_compare_node_kernel(p,y,x,logic_weaken(d,yOff),logic_weaken(d,xOff),nyIn,logic_eq_symmetry(logic_weaken(d,equal)));
  Theorem noNx=logic_weaken(e,logic_and_right(logic_assume(rest))),noNy=logic_and_right(logic_assume(e));
  Theorem L=logic_weaken(e,xOff),R=logic_weaken(e,yOff);
  Theorem lK=extension_edge_when_both_out(p,x,L,logic_weaken(e,noX),noNx),rK=extension_edge_when_both_out(p,y,R,logic_weaken(e,noY),noNy);
  Theorem lOff=extension_kernel_disk(p,ex,lK),rOff=extension_kernel_disk(p,ey,rK);
  Theorem lEdge=extension_preserves_edge(p,x,L,lOff),rEdge=extension_preserves_edge(p,y,R,rOff);
  Theorem congr=extension_equal_derivative(p,logic_weaken(e,equal),lEdge,rEdge,0);
  Theorem lVal=extension_h0(p,ex,lOff,lK),rVal=extension_h0(p,ey,rOff,rK);
  Theorem same=chain(chain(logic_eq_symmetry(lVal),congr),rVal);
  Theorem edges=extension_original_injective(p,ex,ey,lK,rK,same);
  Theorem z=fol_object_congruence(edges,term(p->at,ctx_lift(p->edge[0]),b));
  Theorem lx=extension_edge_twice(p,0,x,extension_source_live(p,x,L)),ry=extension_edge_twice(p,0,y,extension_source_live(p,y,R));
  Theorem third=chain(chain(logic_eq_symmetry(lx),z),ry);
  Theorem continuing=logic_or_cases(next,fol_align_conclusion(logic_eq_symmetry(second),goal),fol_align_conclusion(third,goal));
  return logic_or_cases(cases,fol_align_conclusion(first,goal),continuing);
}

static Theorem extension_injective(const Extension *p,Symbol x,Symbol y,Theorem xOff,Theorem yOff,Theorem equal){
  Symbol g=get_thm(equal)->x,A=set_in(x,p->K),B=set_in(y,p->K),a=both(g,A),rest=both(g,neg(A)),b=both(rest,B),c=both(rest,neg(B));
  Symbol goal=eq_value(x,y);
  Theorem caseX=decide(g,A),xIn=logic_and_right(logic_assume(a));
  Theorem first=extension_compare_to_kernel(p,x,y,logic_weaken(a,xOff),logic_weaken(a,yOff),xIn,logic_weaken(a,equal));
  Theorem caseY=decide(rest,B),yIn=logic_and_right(logic_assume(b));
  Theorem other=extension_compare_to_kernel(p,y,x,logic_weaken(b,yOff),logic_weaken(b,xOff),yIn,logic_eq_symmetry(logic_weaken(b,equal)));
  Theorem noX=logic_weaken(c,logic_and_right(logic_assume(rest))),noY=logic_and_right(logic_assume(c));
  Theorem neither=extension_compare_outside(p,x,y,logic_weaken(c,xOff),logic_weaken(c,yOff),noX,noY,logic_weaken(c,equal));
  Theorem sides=logic_or_cases(caseY,fol_align_conclusion(logic_eq_symmetry(other),goal),fol_align_conclusion(neither,goal));
  return logic_or_cases(caseX,fol_align_conclusion(first,goal),sides);
}

Theorem four_color_embedding_extension(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool values=!strcmp(name,"embedding-occurs-extension-values"),edges=!strcmp(name,"embedding-occurs-extension-edge");
  bool nodes=!strcmp(name,"embedding-occurs-extension-node");
  const char *const common[]={"embedding-occurs-patch","embedding-patch-valid","embedding-occurs-ambient-valid","embedding-patch-geometry",
    "minimal-map-eligible","map-closed-carrier","embedding-occurs-kernel-face-step","embedding-patch-off-perimeter-kernel-cases"};
  for(unsigned i=0;i<sizeof(common)/sizeof(*common);++i)(void)four_color_finitary_fact(s,common[i],X,Y);
  if(values)(void)four_color_finitary_fact(s,"embedding-occurs-kernel-edge-preserving",X,Y);
  else{
    (void)four_color_finitary_fact(s,"embedding-occurs-extension-values",X,Y);
    if(edges)(void)four_color_finitary_fact(s,"embedding-patch-source-chordless",X,Y);
    else{
      (void)four_color_finitary_fact(s,"embedding-patch-off-perimeter-node",X,Y);
      if(nodes){
        const char *const facts[]={"embedding-occurs-kernel-face-predecessor","map-ring-kernel-face-closed","map-rotation-products","map-minimal-cubic"};
        for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
      }else{
        const char *const facts[]={"embedding-occurs-extension-edge","embedding-occurs-extension-node","embedding-occurs-kernel-full",
          "embedding-occurs-kernel-injective","embedding-patch-kernel-off-perimeter","embedding-occurs-kernel-face-predecessor"};
        for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
      }
    }
  }
  FolOperator ops[]={{require_map_configuration_occurs(s),0,2},{require_map_minimal_counterexample(s),0,1},
    {require_map_embeddable(s),0,2},{require_map_patch_geometry(s),0,2},{require_is_finite_map(s),0,1},{require_map_eligible(s),0,1},
    {require_map_plain(s),0,1},{require_map_darts(s),0,1},{require_map_ring_kernel(s),0,2},{require_map_embedding_disk_carrier(s),0,2},
    {require_map_embedding_extension(s),0,2},{require_graph_apply(s),0,2},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_select(s),2,2},{require_to_list(s),0,1},{require_function_image(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem given=logic_assume(rule.x),fields=logic_and_right(given);
  Extension p=extension(s,logic_and_left(given));
  Theorem proof;
  if(values)proof=extension_values(&p,Y,fields);
  else if(edges)proof=extension_edge_law(&p,Y,logic_and_left(fields),logic_and_right(fields));
  else if(nodes)proof=extension_node_law(&p,Y,fields);
  else{
    Theorem second=logic_and_right(fields);
    proof=extension_injective(&p,p0(Y),p1(Y),logic_and_left(fields),logic_and_left(second),logic_and_right(second));
  }
  Theorem result=fol_align_conclusion(proof,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
