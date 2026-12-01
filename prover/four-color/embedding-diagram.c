#include "internal.h"
#include "definitions/auxiliary.h"
#include "definitions/arithmetic.h"
#include "definitions/four-color/color-constraints.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/decoded.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/encoding.h"
#include "definitions/four-color/occurrence-input.h"
#include "definitions/four-color/semantic-input.h"
#include "definitions/four-color/patch.h"
#include "definitions/four-color/structure.h"
#include "definitions/functions.h"
#include "definitions/graphs.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include "prover/sets/basic.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"

#include <string.h>

static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}
static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol neg(Symbol x){return unary(boolean.Not,x);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}
static Theorem exact(Symbol g,Theorem law){return truth(g,eq_introduce(law));}
static Theorem fact(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){return truth(g,four_color_finitary_fact(s,name,x,y));}
static Theorem list(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){return truth(g,list_truth(s,name,x,y));}
static Theorem apply(Theorem implication,Theorem premise){
  return logic_apply(implication,fol_align_conclusion(premise,view(get_thm(implication)->y,boolean.Impl).x));
}
static Theorem chain(Theorem a,Theorem b){
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(x.y,y.y)));
}
static Theorem rewrite(Theorem evidence,Theorem equation){
  return logic_eq_rewrite(fol_align_conclusion(evidence,view(get_thm(equation)->y,equality_axioms.Eq).x),equation);
}
static Theorem move_set(Symbol x,Theorem in,Theorem equality){return rewrite(in,logic_eq_argument(sets.In,equality,x,true));}
static Theorem move_point(Symbol s,Theorem in,Theorem equality){return rewrite(in,logic_eq_argument(sets.In,equality,s,false));}
static Theorem rows_at(Theorem all,Symbol x,Theorem in){
  return apply(fol_all_eliminate(logic_weaken(get_thm(in)->x,all),x),in);
}
static Theorem subset_point(Symbol a,Symbol b,Symbol x,Theorem subset,Theorem in){
  Symbol g=get_thm(in)->x;
  return apply(apply(truth(g,set_subset_eliminate(x,a,b)),logic_weaken(g,subset)),in);
}

typedef struct {
  DefinitionState *s;
  Symbol g,m,r,diagram,labels,h,H,at,clamp,image,dom,graph,norm,len,map,darts,vertices,edges,E,F,colors,fn,trace;
  Theorem cover,labelsRows,mappedRing,colorFunction,colorDomain,colorRange,colorEdges,closed;
} DiagramColor;

static DiagramColor diagram_color(DefinitionState *s,Theorem given){
  Symbol g=get_thm(given)->x,m=p0(p0(X)),r=p1(p0(X)),diagram=p0(p1(X)),labels=p1(p1(X)),h=Y;
  Symbol col=require_four_coloring(s),labeling=require_map_diagram_labeling(s),fn=require_function_graph(s),op=require_map_pullback_diagram_coloring(s);
  Symbol darts=unary(require_map_darts(s),m),vertices=p0(p0(diagram)),edges=p1(p0(diagram)),graphColor=p0(diagram);
  Theorem rest=logic_and_right(given),data=logic_and_left(rest),color=logic_and_right(rest);
  Theorem labelingRows=fol_rewrite(data,opened(labeling,p0(X),p1(X)));
  Theorem facts=fol_rewrite(color,opened(col,graphColor,h)),fnData=logic_and_right(facts),domData=logic_and_right(fnData),rData=logic_and_right(domData);
  Theorem closure=fol_rewrite(fact(s,"map-closed-carrier",m,Y,g),opened(require_map_closed(s),m,darts));
  return (DiagramColor){.s=s,.g=g,.m=m,.r=r,.diagram=diagram,.labels=labels,.h=h,.H=term(op,pair(m,labels),h),
    .at=require_graph_apply(s),.clamp=require_to_four_color(s),.image=require_function_image(s),.dom=require_function_domain(s),
    .graph=fn,.norm=require_to_list(s),.len=require_list_length(s),.map=require_list_map(s),.darts=darts,.vertices=vertices,.edges=edges,
    .E=unary(require_map_edge(s),m),.F=unary(require_map_face(s),m),.colors=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),
    .fn=require_function(s),.trace=require_color_trace(s),.cover=logic_and_left(labelingRows),
    .labelsRows=logic_and_left(logic_and_right(labelingRows)),.mappedRing=logic_and_right(logic_and_right(labelingRows)),
    .colorFunction=logic_and_left(fnData),.colorDomain=logic_and_left(domData),.colorRange=logic_and_left(rData),
    .colorEdges=logic_and_right(rData),.closed=closure};
}

static Theorem diagram_graph_read(DefinitionState *s,Symbol op,Symbol x,Theorem in,Theorem definition){
  Symbol g=get_thm(in)->x;
  ThmBody built=view(get_thm(definition)->f,require_function_graph(s));
  Theorem read=apply(truth(g,fun_graph_value(s,built.x,built.y,x)),in);
  Theorem at=chain(exact(g,opened(op,built.out,x)),read);
  Theorem show=exact(g,proof_congruence(op,definition,proof_refl(x)));
  return chain(chain(show,at),exact(g,fol_value(x,built.y)));
}

static Theorem diagram_source_read(const DiagramColor *v,Symbol x,Theorem in){
  DefinitionState *s=v->s;
  Theorem def=opened(require_map_pullback_diagram_coloring(s),pair(v->m,v->labels),v->h);
  Theorem read=diagram_graph_read(s,v->at,x,in,def);
  return fol_align_conclusion(read,eq_value(term(v->at,v->H,x),term(v->at,v->h,term(v->at,v->labels,x))));
}

static Theorem diagram_value_color(const DiagramColor *v,Symbol x,Theorem in){
  DefinitionState *s=v->s;Symbol g=get_thm(in)->x,vertex=term(v->at,v->labels,x),color=term(v->at,v->h,vertex),four=require_four_colors(s);
  Theorem fields=rows_at(v->labelsRows,x,in);
  Theorem domain=move_set(vertex,logic_and_left(fields),logic_eq_symmetry(logic_weaken(g,v->colorDomain)));
  Symbol ops[]={v->at,v->fn,v->dom,v->image};FolFold raw[sizeof(ops)/sizeof(*ops)];
  for(unsigned i=0;i<sizeof(ops)/sizeof(*ops);++i)fol_unfold_begin(&raw[i],ops[i]);
  Theorem range=apply(truth(g,fun_apply_range(v->h,vertex)),bool_implications_conjoin(logic_weaken(g,v->colorFunction),domain));
  range=fol_align_conclusion(range,set_in(color,unary(v->image,v->h)));
  for(unsigned i=sizeof(ops)/sizeof(*ops);i-->0;)fol_fold_end(&raw[i]);
  Theorem actual=subset_point(unary(v->image,v->h),four,color,v->colorRange,range);
  Theorem stable=apply(fact(s,"to-color-identity",color,Y,g),actual);
  return chain(fol_object_congruence(diagram_source_read(v,x,in),unary(v->clamp,context.Bvar0)),stable);
}

static Theorem diagram_field_closed(const DiagramColor *v,Symbol field,Symbol x,Theorem in,Theorem closure){
  Theorem all=fol_rewrite(closure,opened(require_closed_under(v->s),v->darts,field));
  return rows_at(all,x,in);
}

static Theorem diagram_source_coloring(const DiagramColor *v){
  DefinitionState *s=v->s;Symbol b=context.Bvar0,g=v->g;
  Theorem def=opened(require_map_coloring(s),v->m,v->H);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false),e=term(v->at,v->E,x),f=term(v->at,v->F,x);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem in=logic_and_right(logic_assume(h));
  Theorem fe=logic_and_right(logic_and_right(v->closed));
  Theorem eIn=diagram_field_closed(v,v->E,x,in,logic_and_left(v->closed));
  Theorem fIn=diagram_field_closed(v,v->F,x,in,fe);
  Theorem data=logic_and_right(rows_at(v->labelsRows,x,in)),localFace=logic_and_left(data),adj=logic_and_right(data);
  Theorem change=fol_object_congruence(localFace,term(v->at,ctx_lift(v->h),b));
  Theorem here=diagram_value_color(v,x,in),across=diagram_value_color(v,e,eIn),front=diagram_value_color(v,f,fIn);
  Theorem same=chain(chain(front,change),logic_eq_symmetry(here));
  Symbol u=term(v->at,v->labels,e),w=term(v->at,v->labels,x);
  Theorem distinct=rows_at(v->colorEdges,pair(u,w),adj);
  Theorem first=fol_object_congruence(logic_eq_symmetry(across),neg(eq_value(b,ctx_lift(term(v->at,v->h,w)))));
  Theorem last=fol_object_congruence(logic_eq_symmetry(here),neg(eq_value(ctx_lift(view(get_thm(across)->y,equality_axioms.Eq).x),b)));
  Theorem opposite=rewrite(rewrite(distinct,first),last);
  Theorem output=fol_align_conclusion(bool_implications_conjoin(same,opposite),row.y);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(output)),def);
}

typedef struct {
  const DiagramColor *v;
  Symbol source,ring,word,body;
  Theorem sourceLength,ringEq,ringLength,ringNormal,colorRows;
} DiagramBoundary;

static Theorem diagram_boundary_at(Symbol i,Symbol g,void *payload){
  const DiagramBoundary *d=payload;const DiagramColor *v=d->v;DefinitionState *s=v->s;
  Symbol b=context.Bvar0,base=unary(v->norm,v->r),x=term(v->at,base,i);
  Theorem input=logic_extract(g,set_in(i,unary(v->len,d->source)));
  Theorem in=move_set(i,input,logic_weaken(g,d->sourceLength));
  Theorem normalLength=list(s,"list-length-normalized",v->r,Y,g);
  Theorem live=move_set(i,in,logic_eq_symmetry(normalLength));
  Theorem source=apply(fact(s,"boundary-color-value",pair(v->r,v->H),i,g),live);
  Theorem range=list_index_range(s,base,i,list(s,"to-list-valid",v->r,Y,g),live);
  Theorem dart=subset_point(unary(v->image,base),v->darts,x,v->cover,range);
  Theorem color=d->colorRows?logic_eq_symmetry(rows_at(d->colorRows,x,dart)):
    fol_object_congruence(diagram_source_read(v,x,dart),unary(v->clamp,b));
  Theorem original=chain(source,color);
  Theorem iTarget=move_set(i,in,logic_eq_symmetry(logic_weaken(g,d->ringLength)));
  Theorem decodedBound=move_set(i,iTarget,logic_eq_symmetry(list(s,"list-length-normalized",d->ring,Y,g)));
  Theorem toWord=chain(logic_weaken(g,d->ringNormal),logic_weaken(g,d->ringEq));
  Theorem identity=fol_object_congruence(toWord,term(v->at,b,ctx_lift(i)));
  Theorem mapped=apply(list(s,"list-map-value",pair(v->r,i),d->body,g),in);
  Theorem values=chain(chain(identity,mapped),exact(g,fol_value(x,d->body)));
  Theorem read=apply(fact(s,"boundary-color-value",pair(d->ring,v->h),i,g),decodedBound);
  Theorem decoded=chain(read,fol_object_congruence(values,unary(v->clamp,term(v->at,ctx_lift(v->h),b))));
  return fol_align_conclusion(chain(original,logic_eq_symmetry(decoded)),eq_value(term(v->at,d->source,i),term(v->at,d->word,i)));
}

static Theorem diagram_trace_layout(const DiagramColor *v,Symbol ring){
  DefinitionState *s=v->s;Symbol g=v->g,b=context.Bvar0,source=term(v->colors,ring,v->h);
  Theorem word=opened(v->colors,ring,v->h);
  ThmBody mapped=view(get_thm(word)->f,v->map);
  Theorem graph=opened(v->map,mapped.x,mapped.y);
  ThmBody raw=view(get_thm(graph)->f,v->graph);
  Theorem length=logic_eq_symmetry(list(s,"list-length-normalized",ring,Y,g));
  Theorem value=fol_object_congruence(length,term(v->graph,b,ctx_comp(raw.y,ctx_keep(context.Tail))));
  Theorem display=opened(require_diagram_trace(s),v->diagram,v->h);
  Theorem traceArgument=fol_object_congruence(value,unary(v->trace,b));
  Theorem expanded=proof_diagonal_congruence(v->trace,proof_trans(word,graph));
  Theorem equal=chain(exact(g,expanded),traceArgument);
  Symbol goal=get_thm(display)->f;
  ThmBody ends=view(get_thm(equal)->y,equality_axioms.Eq);
  Theorem back=exact(g,proof_trans(fol_equal(ends.y,goal),proof_symm(display)));
  return fol_align_conclusion(chain(equal,back),eq_value(unary(v->trace,source),term(require_diagram_trace(s),v->diagram,v->h)));
}

static Theorem diagram_source_trace(const DiagramColor *v,Theorem colorRows,Theorem *ringLength){
  DefinitionState *s=v->s;Symbol g=v->g,b=context.Bvar0,ring=p1(v->diagram),body=term(v->at,ctx_lift(v->labels),b);
  Symbol source=term(v->colors,v->r,v->H),word=term(v->colors,ring,v->h),mapped=term(v->map,v->r,body),typed=require_is_list(s);
  Theorem cShape=fact(s,"boundary-color-word",v->r,v->H,g),dShape=fact(s,"boundary-color-word",ring,v->h,g);
  Symbol isWord=require_is_color_word(s);
  Theorem cTyped=logic_and_left(fol_rewrite(logic_and_left(cShape),opened(isWord,source,source)));
  Theorem dTyped=logic_and_left(fol_rewrite(logic_and_left(dShape),opened(isWord,word,word)));
  Theorem toMapped=fol_align_conclusion(v->mappedRing,eq_value(ring,mapped));
  Theorem typedRing=rewrite(list(s,"list-map-valid",v->r,body,g),fol_object_congruence(logic_eq_symmetry(toMapped),unary(typed,b)));
  Theorem normal=apply(list(s,"to-list-identity",ring,Y,g),typedRing);
  Theorem length=chain(fol_object_congruence(toMapped,unary(v->len,b)),list(s,"list-map-length",v->r,body,g));
  Theorem dims=chain(logic_and_right(cShape),logic_eq_symmetry(chain(logic_and_right(dShape),length)));
  if(ringLength)*ringLength=length;
  DiagramBoundary d={v,source,ring,word,body,logic_and_right(cShape),toMapped,length,normal,colorRows};
  Theorem equal=list_extensionality(s,source,word,cTyped,dTyped,dims,diagram_boundary_at,&d);
  return chain(fol_object_congruence(equal,unary(v->trace,b)),diagram_trace_layout(v,ring));
}

#include "embedding-diagram-good.inc"
#include "embedding-diagram-encoding.inc"
#include "embedding-contract-encoding.inc"
#include "embedding-contract-decoded-trace.inc"
#include "embedding-code-valid.inc"
#include "encoding-candidate-normalization.inc"
#include "encoding-color-edge-query.inc"

Theorem four_color_embedding_diagram(DefinitionState *s,const char *name,Symbol target){
  if(!strcmp(name,"embedding-occurs-diagram-good-contradiction"))return diagram_good_theorem(s,target);
  if(!strcmp(name,"encoding-diagram-labeling"))return encoding_diagram_labeling(s,target);
  if(!strcmp(name,"encoding-occurs-good-contradiction"))return encoding_diagram_good(s,target);
  if(!strcmp(name,"encoding-contract-graph-coloring"))return encoding_contract_color_theorem(s,target);
  if(!strcmp(name,"encoding-occurrence-coloring-witness"))return encoding_occurrence_coloring_theorem(s,target);
  if(!strcmp(name,"encoding-occurrence-code-valid"))return encoding_code_valid_theorem(s,target);
  if(!strcmp(name,"encoding-occurrence-normalize-candidate"))return encoding_normalized_candidate_theorem(s,target);
  if(!strcmp(name,"encoding-color-edge-rule"))return encoding_color_edge_theorem(s);
  ScratchMark mark=theory_scratch_mark();
  const char *const deps[]={"map-closed-carrier","boundary-color-value","boundary-color-word","to-color-identity"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  const char *const lists[]={"list-map-value","list-map-valid","list-map-length","list-length-normalized","list-length-valid","to-list-valid","to-list-identity"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_graph_value(s,X,Y,X);(void)fun_apply_range(X,Y);
  FolOperator ops[]={{require_map_diagram_labeling(s),0,2},{require_map_pullback_diagram_coloring(s),0,2},{require_map_coloring(s),0,2},
    {require_four_coloring(s),0,2},{require_simple_graph(s),0,1},{require_is_finite_map(s),0,1},{require_map_darts(s),0,1},
    {require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_map_closed(s),0,2},{require_closed_under(s),0,2},
    {require_graph_apply(s),0,2},{require_function_graph(s),2,2},{require_function_image(s),0,1},
    {require_to_four_color(s),0,1},{require_is_color_word(s),0,1},{require_color_trace(s),0,1},{require_diagram_trace(s),0,2},
    {require_list_length(s),0,1},{require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_map(s),2,2},
    {four_color_patch_require(s,PATCH_BOUNDARY_COLORS),0,2}};
  FolFold scopes[sizeof(ops)/sizeof(*ops)];fol_operators_begin(scopes,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiagramColor v=diagram_color(s,logic_assume(rule.x));
  Theorem a=diagram_source_coloring(&v),b=diagram_source_trace(&v,0,NULL);
  Theorem result=fol_align_conclusion(bool_implications_conjoin(a,b),rule.y);
  fol_operators_end(scopes,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
