#include "internal.h"
#include "patch-proof.h"
#include "walkup-proof.h"
#include "definitions/auxiliary.h"
#include "definitions/arithmetic.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/patch.h"
#include "definitions/four-color/snip.h"
#include "definitions/four-color/spoke.h"
#include "definitions/four-color/walkup.h"
#include "definitions/functions.h"
#include "definitions/graphs.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"

#include <string.h>

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}
static Symbol neg(Symbol x){return unary(boolean.Not,x);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}
static Theorem exact(Symbol g,Theorem law){return truth(g,eq_introduce(law));}
static Theorem fact(DefinitionState *s,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,four_color_finitary_fact(s,name,a,b));
}
static Theorem list(DefinitionState *s,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,list_truth(s,name,a,b));
}
static Theorem apply(Theorem rule,Theorem premise){
  return logic_apply(rule,fol_align_conclusion(premise,view(get_thm(rule)->y,boolean.Impl).x));
}
static Theorem chain(Theorem first,Theorem second){
  ThmBody a=view(get_thm(first)->y,equality_axioms.Eq),b=view(get_thm(second)->y,equality_axioms.Eq);
  return logic_eq_transitive(first,fol_align_conclusion(second,eq_value(a.y,b.y)));
}
static Theorem rewrite(Theorem proof,Theorem equal){
  return logic_eq_rewrite(fol_align_conclusion(proof,view(get_thm(equal)->y,equality_axioms.Eq).x),equal);
}
static Theorem move_set(Symbol x,Theorem in,Theorem equal){return rewrite(in,logic_eq_argument(sets.In,equal,x,true));}
static Theorem move_point(Symbol a,Theorem in,Theorem equal){return rewrite(in,logic_eq_argument(sets.In,equal,a,false));}
static Theorem subset_point(Symbol a,Symbol b,Symbol x,Theorem subset,Theorem in){
  Symbol g=get_thm(in)->x;
  return apply(apply(truth(g,set_subset_eliminate(x,a,b)),logic_weaken(g,subset)),in);
}
static Theorem rows_at(Theorem rows,Symbol x,Theorem in){
  return apply(fol_all_eliminate(logic_weaken(get_thm(in)->x,rows),x),in);
}
static Theorem row_intro(Symbol all,Symbol result,Theorem body){
  return fol_all_intro(all,logic_curry(fol_align_conclusion(body,result)));
}
static ThmBody row_at(Symbol all,Symbol point){
  return view(get_thm(fol_evaluate(point,fol_body(all,false)))->f,boolean.Impl);
}

typedef struct {
  DefinitionState *s;
  Symbol g,m,r,a,d,q,B,D,Da,Q,G,beta,W,S,A,body,at,normal,image,domain,graph,inj,len,closed;
  Symbol source[2],disk[2],ambient[2]; /* edge, node */
  Theorem base,validA,validD,carrier,edgeCycle,connectedD,diskRows,typedQ,lengthQ,coverQ,wordInjection;
  Theorem graphDef,graphDomain,graphFunction,graphInjection,rangeBound;
  Theorem wordTyped,wordLength,wordNormal,seamImage,rangeEval;
} OccurrencePatch;

static OccurrencePatch occurrence_patch(DefinitionState *s,Theorem base){
  Symbol g=get_thm(base)->x,m=p0(p0(X)),r=p1(p0(X)),a=p0(p1(X));
  Symbol dart=require_map_darts(s),at=require_graph_apply(s),image=require_function_image(s),norm=require_to_list(s),b=context.Bvar0;
  Symbol d=term(require_map_embedding_disk_map(s),m,r),q=term(require_map_embedding_disk_rim(s),m,r);
  Symbol G=unary(require_map_occurrence_disk_injection(s),X),body=term(at,ctx_lift(G),b);
  Symbol W=term(require_list_map(s),q,body),Q=unary(image,unary(norm,q));
  Theorem occurred=logic_and_left(base);
  Theorem permitted=apply(fact(s,"embedding-occurs-patch",p0(X),p1(X),g),occurred);
  Theorem source=apply(fact(s,"embedding-patch-disk-data",pair(m,r),Y,g),permitted);
  Theorem sourceFacts=logic_and_right(source),disk=logic_and_right(sourceFacts);
  Theorem rest=logic_and_right(disk),seam=logic_and_right(rest),edgeCycle=logic_and_left(seam);
  Theorem validD=logic_and_left(disk),carrier=logic_and_left(rest);
  Symbol boundary=require_map_simple_edge_cycle(s);
  Theorem cover=logic_and_left(fol_rewrite(edgeCycle,opened(boundary,d,q)));
  Theorem boundaryData=apply(fact(s,"map-sew-disk-boundary",d,q,g),bool_implications_conjoin(validD,edgeCycle));
  Symbol edge=require_map_edge(s),node=require_map_node(s);
  return (OccurrencePatch){.s=s,.g=g,.m=m,.r=r,.a=a,.d=d,.q=q,.B=term(require_map_embedding_disk_carrier(s),m,r),
    .D=unary(dart,d),.Da=unary(dart,a),.Q=Q,.G=G,.beta=term(require_map_embedding_extension(s),ctx_lift(X),b),
    .W=W,.S=unary(image,unary(norm,W)),.A=unary(image,G),.body=body,.at=at,.normal=norm,.image=image,
    .domain=require_function_domain(s),.graph=require_function_graph(s),.inj=require_injective_function(s),
    .len=require_list_length(s),.closed=require_closed_under(s),
    .source={unary(edge,m),unary(node,m)},.disk={unary(edge,d),unary(node,d)},.ambient={unary(edge,a),unary(node,a)},
    .base=base,.validA=apply(fact(s,"embedding-occurs-ambient-valid",p0(X),p1(X),g),occurred),.validD=validD,
    .carrier=carrier,.edgeCycle=edgeCycle,.connectedD=logic_and_left(logic_and_right(seam)),
    .diskRows=logic_and_right(logic_and_right(seam)),.typedQ=logic_and_left(source),
    .lengthQ=logic_and_left(sourceFacts),.coverQ=cover,.wordInjection=logic_and_left(boundaryData)};
}

static Theorem occurrence_extension(const OccurrencePatch *p,const char *name,Symbol x,Theorem extra){
  Symbol g=get_thm(extra)->x;
  return apply(fact(p->s,name,X,x,g),bool_implications_conjoin(logic_weaken(g,p->base),extra));
}

static Theorem graph_injection(const OccurrencePatch *p,Symbol D,Symbol body,Theorem rows){
  DefinitionState *s=p->s;Symbol rawOps[]={p->inj,require_function(s),require_relation(s),require_inverse(s),p->graph};
  FolFold raw[sizeof(rawOps)/sizeof(*rawOps)];
  for(unsigned i=0;i<sizeof(rawOps)/sizeof(*rawOps);++i)fol_unfold_begin(&raw[i],rawOps[i]);
  Theorem rule=truth(get_thm(rows)->x,fun_graph_injective(s,D,body));
  Theorem result=fol_align_conclusion(apply(rule,rows),unary(p->inj,term(p->graph,D,body)));
  for(unsigned i=sizeof(rawOps)/sizeof(*rawOps);i-->0;)fol_fold_end(&raw[i]);
  return result;
}

static Theorem graph_domain(const OccurrencePatch *p,Symbol graph,Symbol D,Symbol body){
  FolFold raw;fol_unfold_begin(&raw,p->domain);
  Theorem result=fol_align_conclusion(truth(p->g,fun_graph_domain(p->s,D,body)),eq_value(unary(p->domain,graph),D));
  fol_fold_end(&raw);
  return result;
}

static Theorem graph_read(const OccurrencePatch *p,Symbol graph,Symbol D,Symbol body,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x;
  Theorem raw=apply(truth(g,fun_graph_value(p->s,D,body,x)),in);
  Theorem evaluate=exact(g,fol_value(x,body));
  return chain(chain(exact(g,opened(p->at,graph,x)),raw),evaluate);
}

static Theorem occurrence_graph_function(const OccurrencePatch *p,Symbol g){
  DefinitionState *s=p->s;Symbol functional=require_function(s),G0=term(p->graph,p->B,p->beta);
  Theorem def=opened(require_map_occurrence_disk_injection(s),X,X);
  Theorem valid=fol_rewrite_reverse(truth(g,fun_graph_function(s,p->B,p->beta)),opened(functional,G0,G0));
  return fol_rewrite(valid,proof_diagonal_congruence(functional,proof_symm(def)));
}

static void occurrence_disk_graph(OccurrencePatch *p){
  DefinitionState *s=p->s;Symbol g=p->g,b=context.Bvar0,D=p->B,G0=term(p->graph,D,p->beta);
  Theorem definition=opened(require_map_occurrence_disk_injection(s),X,X);
  Theorem def=exact(g,definition);
  p->graphDef=def;
  Theorem domain=graph_domain(p,G0,D,p->beta);
  p->graphDomain=chain(fol_object_congruence(def,unary(p->domain,b)),domain);
  Symbol all=fun_graph_injectivity_predicate(D,p->beta),point=fol_witness(all,false);
  ThmBody row=row_at(all,point),test=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,test.x);
  Theorem typed=logic_extract(k,row.x),equal=logic_and_right(logic_assume(k));
  Theorem argument=bool_implications_conjoin(logic_and_left(typed),bool_implications_conjoin(logic_and_right(typed),equal));
  Theorem cancel=occurrence_extension(p,"embedding-occurs-extension-injective",point,argument);
  Theorem rows=row_intro(all,row.y,logic_curry(fol_align_conclusion(cancel,test.y)));
  Theorem inj=graph_injection(p,D,p->beta,rows);
  p->graphInjection=rewrite(inj,fol_object_congruence(logic_eq_symmetry(def),unary(p->inj,b)));
  p->graphFunction=occurrence_graph_function(p,g);
  Theorem boundRule=truth(g,fun_graph_range_subset(s,D,p->beta,p->Da));
  Symbol visits=view(get_thm(boundRule)->y,boolean.Impl).x,z=fol_witness(visits,false);
  ThmBody visit=row_at(visits,z);Symbol j=both(g,visit.x);
  Theorem live=logic_and_left(occurrence_extension(p,"embedding-occurs-extension-values",z,logic_and_right(logic_assume(j))));
  FolFold image;fol_unfold_begin(&image,p->image);
  Theorem raw=apply(boundRule,row_intro(visits,visit.y,live));
  Theorem below=fol_align_conclusion(raw,set_subset(unary(p->image,G0),p->Da));
  fol_fold_end(&image);
  Theorem display=fol_object_congruence(logic_eq_symmetry(def),set_subset(unary(p->image,b),ctx_lift(p->Da)));
  p->rangeBound=rewrite(below,display);
}

static Theorem extension_read(const OccurrencePatch *p,Symbol x,Theorem in){
  Symbol b=context.Bvar0,g=get_thm(in)->x,G0=term(p->graph,p->B,p->beta);
  Theorem shape=fol_object_congruence(logic_weaken(g,p->graphDef),term(p->at,b,ctx_lift(x)));
  return chain(shape,graph_read(p,G0,p->B,p->beta,x,in));
}

static Theorem disk_source_bound(const OccurrencePatch *p,Symbol x,Theorem in,bool toSource){
  Symbol g=get_thm(in)->x;Theorem equal=logic_weaken(g,p->carrier);
  return move_set(x,in,toSource?equal:logic_eq_symmetry(equal));
}

static Theorem map_field_bound(const OccurrencePatch *p,Symbol map,Symbol carrier,Symbol field,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x,op=require_map_closed(p->s);
  Theorem all=fol_rewrite(fact(p->s,"map-closed-carrier",map,Y,g),opened(op,map,carrier));
  Theorem next=logic_and_right(all);
  Theorem closed=field==unary(require_map_edge(p->s),map)?logic_and_left(all):logic_and_left(next);
  return rows_at(fol_rewrite(closed,opened(p->closed,carrier,field)),x,in);
}

static Theorem disk_morphisms(const OccurrencePatch *p,Symbol all,unsigned field){
  Symbol x=fol_witness(all,false),b=context.Bvar0;
  ThmBody row=row_at(all,x);Symbol h=both(p->g,row.x);
  Theorem data=logic_and_right(logic_assume(h)),in=field?data:logic_and_left(data);
  Symbol dx=term(p->at,p->disk[field],x);
  Theorem source=disk_source_bound(p,x,in,true);
  Theorem diskValues=rows_at(p->diskRows,x,source);
  Theorem same=field?logic_and_left(diskValues):apply(logic_and_right(diskValues),logic_and_right(data));
  Theorem diskNext=map_field_bound(p,p->d,p->D,p->disk[field],x,in);
  Theorem next=disk_source_bound(p,dx,diskNext,true);
  Theorem sourceNext=move_point(p->B,next,same);
  Theorem morph=occurrence_extension(p,field?"embedding-occurs-extension-node":"embedding-occurs-extension-edge",x,
    field?source:bool_implications_conjoin(source,sourceNext));
  Theorem read=extension_read(p,x,source),atNext=extension_read(p,dx,next);
  Theorem moved=fol_object_congruence(same,term(require_map_embedding_extension(p->s),ctx_lift(X),b));
  Theorem back=fol_object_congruence(logic_eq_symmetry(read),term(p->at,ctx_lift(p->ambient[field]),b));
  Theorem output=chain(chain(chain(atNext,moved),morph),back);
  return row_intro(all,row.y,output);
}

static Theorem graph_cancel(const OccurrencePatch *p,Symbol f,Symbol x,Symbol y,Theorem inj,Theorem supports,Theorem equal){
  DefinitionState *s=p->s;Symbol g=get_thm(equal)->x;
  Symbol ops[]={p->inj,p->domain,p->at,require_function(s),require_relation(s),require_inverse(s)};
  FolFold raw[sizeof(ops)/sizeof(*ops)];
  for(unsigned i=0;i<sizeof(ops)/sizeof(*ops);++i)fol_unfold_begin(&raw[i],ops[i]);
  Theorem args=bool_implications_conjoin(logic_weaken(g,inj),bool_implications_conjoin(supports,equal));
  Theorem result=apply(truth(g,fun_injective_values(f,x,y)),args);
  for(unsigned i=sizeof(ops)/sizeof(*ops);i-->0;)fol_fold_end(&raw[i]);
  return result;
}

static Theorem word_index_range(const OccurrencePatch *p,Symbol word,Symbol i,Theorem typed,Theorem bound){
  FolFold raw;fol_unfold_begin(&raw,p->domain);
  Theorem result=list_index_range(p->s,word,i,typed,bound);
  fol_fold_end(&raw);
  return result;
}

static Theorem disk_index_domain(const OccurrencePatch *p,Symbol w,Symbol k,Theorem typed,Theorem in){
  Symbol g=get_thm(in)->x;
  Theorem range=word_index_range(p,w,k,logic_weaken(g,typed),in);
  Theorem covered=subset_point(p->Q,p->D,term(p->at,w,k),p->coverQ,range);
  Symbol x=term(p->at,w,k);
  Theorem from=chain(logic_weaken(g,p->graphDomain),logic_eq_symmetry(logic_weaken(g,p->carrier)));
  return move_set(x,covered,logic_eq_symmetry(from));
}

static Theorem mapped_word_injection(const OccurrencePatch *p){
  DefinitionState *s=p->s;Symbol g=p->g,b=context.Bvar0,q=p->q,w=unary(p->normal,q);
  Theorem map=opened(require_list_map(s),q,p->body);
  ThmBody build=view(get_thm(map)->f,p->graph);
  Symbol all=fun_graph_injectivity_predicate(build.x,build.y),point=fol_witness(all,false),i=p0(point),j=p1(point);
  ThmBody row=row_at(all,point),test=view(row.y,boolean.Impl);Symbol h=both(g,row.x),k=both(h,test.x);
  Theorem given=logic_extract(k,row.x),equal=logic_and_right(logic_assume(k));
  Theorem length=list(s,"list-length-normalized",q,Y,k);
  Theorem iBound=move_set(i,logic_and_left(given),logic_eq_symmetry(length));
  Theorem jBound=move_set(j,logic_and_right(given),logic_eq_symmetry(length));
  Theorem typed=list(s,"to-list-valid",q,Y,k);
  Theorem domain=apply(list(s,"list-length-valid",w,Y,k),typed);
  Theorem iLive=disk_index_domain(p,w,i,typed,iBound),jLive=disk_index_domain(p,w,j,typed,jBound);
  Theorem same=graph_cancel(p,p->G,term(p->at,w,i),term(p->at,w,j),p->graphInjection,bool_implications_conjoin(iLive,jLive),equal);
  Theorem iDom=move_set(i,iBound,domain),jDom=move_set(j,jBound,domain);
  Theorem indices=graph_cancel(p,w,i,j,p->wordInjection,bool_implications_conjoin(iDom,jDom),same);
  Theorem rows=row_intro(all,row.y,logic_curry(fol_align_conclusion(indices,test.y)));
  Theorem injective=graph_injection(p,build.x,build.y,rows);
  Theorem converted=rewrite(injective,fol_object_congruence(exact(g,proof_symm(map)),unary(p->inj,b)));
  return rewrite(converted,fol_object_congruence(logic_eq_symmetry(p->wordNormal),unary(p->inj,b)));
}

static Theorem disk_rim_domain(const OccurrencePatch *p,Symbol g){
  Symbol b=context.Bvar0;
  Theorem toD=chain(logic_weaken(g,p->graphDomain),logic_eq_symmetry(logic_weaken(g,p->carrier)));
  return rewrite(logic_weaken(g,p->coverQ),fol_object_congruence(logic_eq_symmetry(toD),set_subset(ctx_lift(p->Q),b)));
}

static Theorem image_seam_member(const OccurrencePatch *p,Symbol x,Theorem in){
  DefinitionState *s=p->s;Symbol b=context.Bvar0,g=get_thm(in)->x,hx=term(p->at,p->G,x);
  Symbol ops[]={p->inj,p->domain,p->at,require_function(s),require_relation(s),require_inverse(s)};
  FolFold raw[sizeof(ops)/sizeof(*ops)];
  for(unsigned i=0;i<sizeof(ops)/sizeof(*ops);++i)fol_unfold_begin(&raw[i],ops[i]);
  Theorem support=bool_implications_conjoin(disk_rim_domain(p,g),in);
  Theorem guard=bool_implications_conjoin(logic_weaken(g,p->graphInjection),support);
  Theorem formula=apply(truth(g,fun_injective_image_membership(p->G,p->Q,x)),guard);
  formula=fol_align_conclusion(formula,eq_value(set_in(hx,set_image(p->Q,p->body)),set_in(x,p->Q)));
  for(unsigned i=sizeof(ops)/sizeof(*ops);i-->0;)fol_fold_end(&raw[i]);
  Theorem move=fol_object_congruence(logic_weaken(g,p->seamImage),set_in(ctx_lift(hx),b));
  return chain(move,formula);
}

static Theorem area_read(const OccurrencePatch *p,Symbol y,Theorem in,Symbol *x){
  DefinitionState *s=p->s;Symbol g=get_thm(in)->x;
  Symbol ops[]={p->image,p->domain,p->at,require_function(s)};FolFold raw[sizeof(ops)/sizeof(*ops)];
  for(unsigned i=0;i<sizeof(ops)/sizeof(*ops);++i)fol_unfold_begin(&raw[i],ops[i]);
  Theorem members=fun_range_witness(p->G,y,logic_weaken(g,p->graphFunction),in,x);
  Theorem result=fol_align_conclusion(members,both(set_in(*x,unary(p->domain,p->G)),eq_value(y,term(p->at,p->G,*x))));
  for(unsigned i=sizeof(ops)/sizeof(*ops);i-->0;)fol_fold_end(&raw[i]);
  return result;
}

static Theorem area_member(const OccurrencePatch *p,Symbol x,Theorem in,Theorem function){
  DefinitionState *s=p->s;Symbol g=get_thm(in)->x;
  Symbol ops[]={p->image,p->domain,p->at,require_function(s)};FolFold raw[sizeof(ops)/sizeof(*ops)];
  for(unsigned i=0;i<sizeof(ops)/sizeof(*ops);++i)fol_unfold_begin(&raw[i],ops[i]);
  Theorem rule=truth(g,fun_apply_range(p->G,x));
  Theorem live=apply(rule,bool_implications_conjoin(logic_weaken(g,function),in));
  Theorem result=fol_align_conclusion(live,set_in(term(p->at,p->G,x),p->A));
  for(unsigned i=sizeof(ops)/sizeof(*ops);i-->0;)fol_fold_end(&raw[i]);
  return result;
}

static Theorem area_closed_row(const OccurrencePatch *p,Symbol x,Theorem in,Theorem off,Theorem edgeClosed,Theorem morph){
  unsigned field=off?0:1;Symbol b=context.Bvar0,g=get_thm(in)->x,z;
  Theorem source=area_read(p,x,in,&z);
  Symbol after=term(p->at,p->ambient[field],x);
  Theorem zDom=logic_and_left(source),value=logic_and_right(source);
  Theorem domain=chain(logic_weaken(g,p->graphDomain),logic_eq_symmetry(logic_weaken(g,p->carrier)));
  Theorem zLive=move_set(z,zDom,domain),argument=zLive,away=0;
  if(off){
    Theorem rel=fol_object_congruence(value,neg(set_in(b,ctx_lift(p->S))));
    Theorem reject=rewrite(off,rel),iff=image_seam_member(p,z,zDom);
    away=rewrite(reject,fol_object_congruence(iff,neg(b)));
    argument=bool_implications_conjoin(zLive,away);
  }
  Theorem row=rows_at(morph,z,argument);
  Symbol next=term(p->at,p->disk[field],z),out=term(p->at,p->G,next);
  Theorem change=fol_object_congruence(value,term(p->at,ctx_lift(p->ambient[field]),b));
  Theorem equality=chain(change,logic_eq_symmetry(row));
  Theorem live=map_field_bound(p,p->d,p->D,p->disk[field],z,zLive);
  Theorem nextDom=move_set(next,live,logic_eq_symmetry(domain));
  Theorem included=area_member(p,next,nextDom,p->graphFunction);
  Theorem area=move_point(p->A,included,logic_eq_symmetry(equality));
  if(!off)return area;
  Symbol core=set_difference(p->D,p->Q);
  Theorem strict=fol_rewrite_reverse(argument,set_difference_membership(z,p->D,p->Q));
  Theorem rows=fol_rewrite(logic_weaken(g,edgeClosed),opened(p->closed,core,p->disk[0]));
  Theorem stays=fol_rewrite(rows_at(rows,z,strict),set_difference_membership(next,p->D,p->Q));
  Theorem outAway=rewrite(logic_and_right(stays),fol_object_congruence(logic_eq_symmetry(image_seam_member(p,next,nextDom)),neg(b)));
  Theorem move=fol_object_congruence(logic_eq_symmetry(equality),neg(set_in(b,ctx_lift(p->S))));
  Theorem outside=rewrite(fol_align_conclusion(outAway,neg(set_in(out,p->S))),move);
  return fol_rewrite_reverse(bool_implications_conjoin(area,outside),set_difference_membership(after,p->A,p->S));
}

static Theorem area_closed(const OccurrencePatch *p,Theorem morph,bool edge){
  DefinitionState *s=p->s;Symbol g=p->g,area=edge?set_difference(p->A,p->S):p->A;
  Theorem def=opened(p->closed,area,p->ambient[edge?0:1]);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false);ThmBody row=row_at(all,x);
  Symbol h=both(g,row.x);Theorem in=logic_and_right(logic_assume(h)),off=0,edgeClosed=0;
  if(edge){
    Theorem boundary=apply(fact(s,"map-sew-disk-boundary",p->d,p->q,g),bool_implications_conjoin(p->validD,p->edgeCycle));
    Theorem fields=fact(s,"map-permutations",p->d,Y,g);
    Theorem guard=bool_implications_conjoin(logic_and_left(fields),bool_implications_conjoin(logic_and_left(logic_and_right(fields)),
      bool_implications_conjoin(p->coverQ,logic_and_right(boundary))));
    edgeClosed=apply(fact(s,"permutation-closed-complement",pair(p->D,p->disk[0]),p->Q,g),guard);
    Theorem args=fol_rewrite(in,set_difference_membership(x,p->A,p->S));
    in=logic_and_left(args);off=logic_and_right(args);
  }
  Theorem result=area_closed_row(p,x,in,off,edgeClosed,morph);
  return fol_rewrite_reverse(row_intro(all,row.y,result),def);
}

static Theorem occurrence_patch_footprint(OccurrencePatch *p,Symbol goal){
  DefinitionState *s=p->s;Symbol g=p->g,b=context.Bvar0;
  occurrence_disk_graph(p);
  p->wordTyped=list(s,"list-map-valid",p->q,p->body,g);
  p->wordLength=chain(list(s,"list-map-length",p->q,p->body,g),p->lengthQ);
  p->wordNormal=apply(list(s,"to-list-identity",p->W,Y,g),p->wordTyped);
  p->seamImage=chain(fol_object_congruence(p->wordNormal,unary(p->image,b)),list(s,"list-map-image",p->q,p->body,g));
  Symbol ops[]={p->image,p->domain,p->at,require_function(s)};FolFold raw[sizeof(ops)/sizeof(*ops)];
  for(unsigned i=0;i<sizeof(ops)/sizeof(*ops);++i)fol_unfold_begin(&raw[i],ops[i]);
  Theorem range=apply(truth(g,fun_range_evaluation(p->G)),p->graphFunction);
  p->rangeEval=fol_align_conclusion(range,eq_value(p->A,set_image(unary(p->domain,p->G),p->body)));
  for(unsigned i=sizeof(ops)/sizeof(*ops);i-->0;)fol_fold_end(&raw[i]);
  Theorem injection=mapped_word_injection(p);
  Theorem word=bool_implications_conjoin(p->wordTyped,bool_implications_conjoin(p->wordLength,injection));
  Theorem toD=chain(p->graphDomain,logic_eq_symmetry(p->carrier));
  Theorem graph=bool_implications_conjoin(p->graphInjection,bool_implications_conjoin(toD,p->rangeBound));
  Symbol imageQ=set_image(p->Q,p->body),imageD=set_image(unary(p->domain,p->G),p->body);
  Theorem below=apply(truth(g,set_image_monotone(p->Q,unary(p->domain,p->G),p->body)),disk_rim_domain(p,g));
  Theorem left=fol_object_congruence(logic_eq_symmetry(p->seamImage),set_subset(b,ctx_lift(imageD)));
  Theorem right=fol_object_congruence(logic_eq_symmetry(p->rangeEval),set_subset(ctx_lift(p->S),b));
  Theorem seam=rewrite(rewrite(fol_align_conclusion(below,set_subset(imageQ,imageD)),left),right);
  Symbol post=view(view(view(goal,boolean.And).y,boolean.And).y,boolean.And).y;
  ThmBody laws=view(post,boolean.And);
  Theorem ed=disk_morphisms(p,laws.x,0),nd=disk_morphisms(p,laws.y,1);
  Theorem closedN=area_closed(p,nd,false),closedE=area_closed(p,ed,true);
  Theorem bounds=bool_implications_conjoin(seam,bool_implications_conjoin(closedN,closedE));
  return bool_implications_conjoin(word,bool_implications_conjoin(graph,bool_implications_conjoin(bounds,bool_implications_conjoin(ed,nd))));
}

#include "embedding-actual-patch.inc"
#include "embedding-remainder-geometry.inc"
#include "embedding-contract-nodes.inc"
#include "embedding-contract-basic.inc"
#include "embedding-contract-faces.inc"
#include "embedding-contract-triad.inc"
#include "embedding-contract-coloring.inc"

Theorem four_color_embedding_patch(DefinitionState *s,const char *name,Symbol target){
  if(!strcmp(name,"embedding-occurs-contract-remainder-coloring")||!strcmp(name,"embedding-occurs-contract-source-coloring")||
     !strcmp(name,"embedding-occurs-contract-patch-trace"))
    return build_occurrence_contract_coloring(s,target,name);
  if(!strcmp(name,"embedding-occurs-contract-node-relation"))return build_occurrence_contract_nodes(s,target);
  if(!strcmp(name,"embedding-occurs-contract-basic"))return build_occurrence_contract_basic(s,target);
  if(!strcmp(name,"embedding-occurs-contract-face-forward")||!strcmp(name,"embedding-occurs-contract-kernel-face"))
    return build_occurrence_contract_face(s,target,!strcmp(name,"embedding-occurs-contract-kernel-face"));
  if(!strcmp(name,"embedding-occurs-contract-triad")||!strcmp(name,"embedding-occurs-ambient-valid-contract"))
    return build_occurrence_contract_triad(s,target,!strcmp(name,"embedding-occurs-ambient-valid-contract"));
  ScratchMark mark=theory_scratch_mark();
  bool footprint=!strcmp(name,"embedding-occurs-patch-footprint");
  bool geometry=!strcmp(name,"embedding-occurs-remainder-geometry");
  const char *const common[]={"embedding-occurs-patch","embedding-patch-disk-data","map-sew-disk-boundary","embedding-occurs-ambient-valid","map-closed-carrier"};
  for(unsigned i=0;i<sizeof(common)/sizeof(*common);++i)(void)four_color_finitary_fact(s,common[i],X,Y);
  const char *const deps[]={
    "embedding-occurs-extension-values","embedding-occurs-extension-injective","embedding-occurs-extension-node","embedding-occurs-extension-edge",
    "map-permutations","permutation-closed-complement"};
  const char *const patchDeps[]={"embedding-occurs-patch-footprint","map-perimeter-complement-valid","map-perimeter-complement-rim",
    "map-perimeter-complement-carrier","patch-reverse-shape","patch-reverse-range"};
  if(footprint){
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  }else{
    for(unsigned i=0;i<sizeof(patchDeps)/sizeof(*patchDeps);++i)(void)four_color_finitary_fact(s,patchDeps[i],X,Y);
    (void)fun_graph_identity_range(s,X);
  }
  if(geometry){
    const char *const laws[]={"embedding-occurs-actual-patch","map-perimeter-complement-component","patch-planar-sides",
      "minimal-map-eligible","map-minimal-connected","map-euler-empty","map-planarity-euler","embedding-patch-kernel-off-perimeter",
      "component-least","map-connected-component","map-closed-edge-node","map-connected-from-singleton","map-permutations",
      "permutation-closed-complement","map-minimal-cubic","orbit-closed-agreement"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    const char *const lists[]={"list-length-natural","list-empty","list-length-empty"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    (void)list_empty_from_length(s,X,logic_assume(eq_value(unary(require_list_length(s),X),boolean.False)));
    (void)require_set_theory_theorem(s,set_theory_challenge("ordinal-zero-order"));
    (void)fun_empty_properties();
  }
  const char *const lists[]={"to-list-valid","to-list-identity","list-map-valid","list-map-length","list-map-image","list-map-value","list-length-normalized","list-length-valid"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_graph_domain(s,X,Y);(void)fun_graph_range_subset(s,X,Y,X);(void)fun_graph_injective(s,X,Y);
  (void)fun_graph_function(s,X,Y);(void)fun_graph_value(s,X,Y,X);(void)fun_range_evaluation(X);
  (void)fun_injective_values(X,X,Y);(void)fun_injective_image_membership(X,Y,X);(void)fun_apply_range(X,Y);
  FolOperator ops[]={{require_map_configuration_occurs(s),0,2},{require_map_minimal_counterexample(s),0,1},
    {require_map_embeddable(s),0,2},{require_is_finite_map(s),0,1},{require_map_simple_edge_cycle(s),0,2},
    {require_map_embedding_disk_map(s),0,2},{require_map_embedding_disk_rim(s),0,2},{require_map_embedding_disk_carrier(s),0,2},
    {require_map_occurrence_disk_injection(s),0,1},{require_map_embedding_extension(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_finite(s),0,1},{require_permutation_on(s),0,2},
    {require_graph_apply(s),0,2},{require_function_image(s),0,1},{require_function_domain(s),0,1},
    {require_injective_function(s),0,1},{require_function_graph(s),2,2},
    {require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_length(s),0,1},{require_list_map(s),2,2},
    {sets.Image,2,2},{require_select(s),2,2},{sets.Union2,0,2},
    {require_map_perimeter_complement(s),0,2},{require_map_node_perimeter(s),0,2},
    {four_color_patch_require(s,PATCH_VALID),0,1},{four_color_patch_require(s,PATCH_REVERSE_LIST),0,1}};
  FolOperator geometryOps[]={
    {require_map_connected(s),0,1},{require_map_planar(s),0,1},{require_map_plain(s),0,1},{require_map_quasicubic(s),0,2},
    {require_map_eligible(s),0,1},{require_map_components(s),0,1},{require_map_component(s),0,2},
    {require_map_radius_two(s),0,2},{require_map_ring_kernel(s),0,2},{require_map_region(s),0,2},
    {require_finite_orbit(s),0,2},{require_map_node_orbit(s),0,2},{require_nat_cardinality(s),0,1},{require_natural(s),0,1},
    {require_map_euler_left(s),0,1},{require_map_euler_right(s),0,1},
    {unary(require_successor(s),definition_symbol(s,"set.Two")),0,0}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  FolFold geomFolds[sizeof(geometryOps)/sizeof(*geometryOps)];
  if(geometry)fol_operators_begin(geomFolds,sizeof(geometryOps)/sizeof(*geometryOps),geometryOps);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  OccurrencePatch p=occurrence_patch(s,logic_assume(rule.x));
  Theorem result=geometry?occurrence_remainder_geometry(&p,rule.y):
    footprint?occurrence_patch_footprint(&p,rule.y):occurrence_actual_patch(&p);
  result=fol_align_conclusion(result,rule.y);
  if(geometry)fol_operators_end(geomFolds,sizeof(geometryOps)/sizeof(*geometryOps));
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
