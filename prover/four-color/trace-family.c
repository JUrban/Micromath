#include "internal.h"
#include "color-bits.h"
#include "color-words.h"
#include "graph-application-view.h"
#include "ring-normalization-proof.h"
#include "walkup-proof.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/color-bits.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/masks.h"
#include "definitions/four-color/patch.h"
#include "definitions/four-color/walkup.h"
#include "definitions/functions.h"
#include "definitions/graphs.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"
#include <string.h>

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Symbol neg(Symbol a){return unary(boolean.Not,a);}

static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}
static Theorem exact(Symbol g,Theorem eq){return truth(g,eq_introduce(eq));}
static Theorem fact(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  return truth(g,four_color_finitary_fact(s,name,x,y));
}
static Theorem card(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  return truth(g,cardinal_truth(s,name,x,y));
}
static Theorem list(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  return truth(g,list_truth(s,name,x,y));
}
static Theorem set(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  const SetTheoryChallenge *c=set_theory_challenge(name);
  Theorem law=proof_equation(require_set_theory_theorem(s,c));
  Theorem def=opened(require_set_theory_challenge(s,c),X,Y);
  return truth(g,proof_template_instantiate(proof_trans(law,def),x,y));
}
static Theorem arithmetic(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  const DefinitionChallenge *c=arithmetic_challenge(name);
  Theorem law=proof_equation(require_arithmetic_theorem(s,c));
  Theorem def=opened(definition_require(s,&c->recipe),X,Y);
  return truth(g,proof_template_instantiate(proof_trans(law,def),x,y));
}

static Theorem apply(Theorem rule,Theorem input){
  return logic_apply(rule,fol_align_conclusion(input,view(get_thm(rule)->y,boolean.Impl).x));
}
static Theorem chain(Theorem a,Theorem b){
  ThmBody l=view(get_thm(a)->y,equality_axioms.Eq),r=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(l.y,r.y)));
}
static Theorem rewrite(Theorem proof,Theorem eq){
  return logic_eq_rewrite(fol_align_conclusion(proof,view(get_thm(eq)->y,equality_axioms.Eq).x),eq);
}
static Theorem open_fact(Theorem proof,Theorem def){return fol_rewrite(fol_align_conclusion(proof,get_thm(def)->out),def);}
static Theorem move_set(Symbol x,Theorem proof,Theorem eq){
  return rewrite(proof,fol_object_congruence(eq,set_in(ctx_lift(x),context.Bvar0)));
}
static Theorem move_point(Symbol a,Theorem proof,Theorem eq){
  return rewrite(proof,fol_object_congruence(eq,set_in(context.Bvar0,ctx_lift(a))));
}
static Theorem reject(Symbol test,Theorem impossible){
  return fol_rewrite(logic_curry(impossible),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}
static Theorem contradict(Theorem yes,Theorem no,Symbol result){
  return logic_contradiction(yes,fol_align_conclusion(no,neg(get_thm(yes)->y)),result);
}
static Theorem cases(Symbol g,Symbol test,Theorem yes,Theorem no){
  Theorem alternatives=truth(g,proof_symm(bool_or_complement(test)));
  return logic_or_cases(alternatives,yes,no);
}
static Theorem subset_member(Symbol x,Symbol a,Symbol b,Theorem subset,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem rule=bool_implication_transitive(logic_weaken(g,subset),set_subset_eliminate(x,a,b));
  return apply(rule,member);
}

static Symbol next_index(DefinitionState *s,Symbol n,Symbol i){
  Symbol j=unary(require_natural_successor(s),i);
  return ite(eq_value(j,n),boolean.False,j);
}

static Theorem natural_finite(DefinitionState *s,Symbol n,Theorem natural){
  Symbol g=get_thm(natural)->x;
  Theorem cardinal=apply(truth(g,cardinal_natural_value(s,n)),natural);
  Theorem same=fol_object_congruence(logic_eq_symmetry(cardinal),unary(require_natural(s),context.Bvar0));
  return fol_rewrite_reverse(rewrite(natural,same),opened(require_finite(s),n,n));
}

static Theorem four_finite(DefinitionState *s,Symbol g){
  Symbol n=boolean.False,successor=require_successor(s),nat=require_natural(s);
  Theorem natural=set(s,"nat-zero",X,Y,g);
  Theorem numerals[]={arithmetic_successor_zero(s),arithmetic_successor_one(s)};
  for(unsigned i=0;i<4;++i){
    natural=apply(set(s,"nat-successor",n,Y,g),natural);
    n=unary(successor,n);
    if(i<2){
      natural=fol_rewrite(natural,proof_diagonal_congruence(nat,numerals[i]));
      n=get_thm(numerals[i])->f;
    }
  }
  Symbol four=require_four_colors(s);
  natural=fol_rewrite_reverse(natural,proof_diagonal_congruence(nat,opened(four,X,Y)));
  return natural_finite(s,four,natural);
}

static Theorem select_finite(DefinitionState *s,Theorem def,Theorem finite){
  Symbol g=get_thm(finite)->x;
  ThmBody call=view(get_thm(def)->f,require_select(s));
  Theorem subset=truth(g,set_select_subset(call.x,call.y));
  Theorem result=apply(card(s,"finite-subset",get_thm(def)->f,call.x,g),bool_implications_conjoin(finite,subset));
  return fol_rewrite_reverse(result,proof_diagonal_congruence(require_finite(s),def));
}

static Theorem finite_space(DefinitionState *s){
  Symbol g=boolean.True,space=require_trace_space(s),words=require_color_words(s);
  Symbol n=unary(require_to_nat(s),X),four=require_four_colors(s);
  Theorem natural=arithmetic(s,"to-nat-closed",X,Y,g);
  Theorem pairFinite=apply(card(s,"finite-product",n,four,g),
    bool_implications_conjoin(natural_finite(s,n,natural),four_finite(s,g)));
  Theorem wordDef=opened(words,X,X);
  ThmBody selector=view(get_thm(wordDef)->f,require_select(s));
  Symbol product=term(definition_symbol(s,"set.CartProd"),n,four);
  Theorem powerset=apply(card(s,"finite-powerset",product,Y,g),logic_and_left(pairFinite));
  Theorem available=select_finite(s,wordDef,fol_align_conclusion(powerset,unary(require_finite(s),selector.x)));
  Theorem def=opened(space,X,X);
  ThmBody selection=view(get_thm(def)->f,require_select(s)),image=view(selection.x,sets.Image);
  Theorem images=apply(card(s,"finite-image",image.x,image.y,g),available);
  return logic_close(select_finite(s,def,images));
}

typedef struct {
  DefinitionState *s;
  Symbol input,trace,len,n,normalized,at,xor,range;
  Theorem word,normalize,definition,domain,function;
} TraceWord;

static TraceWord trace_word(DefinitionState *s,Symbol word,Theorem valid){
  Symbol g=get_thm(valid)->x,op=require_color_trace(s),at=require_graph_apply(s);
  Symbol len=require_list_length(s),range=require_function_image(s),normal=require_to_color_word(s);
  TraceWord v={.s=s,.input=word,.trace=unary(op,word),.len=len,.n=unary(len,word),.normalized=unary(normal,word),
    .at=at,.xor=require_four_color_xor(s),.range=range,.word=valid,.definition=opened(op,word,word)};
  v.normalize=apply(fact(s,"to-color-word-identity",word,Y,g),valid);
  ThmBody graph=view(get_thm(v.definition)->f,require_function_graph(s));
  Theorem domain=truth(g,fun_graph_domain(s,graph.x,graph.y));
  Theorem function=truth(g,fun_graph_function(s,graph.x,graph.y));
  FolFold raw;fol_unfold_begin(&raw,op);
  domain=fol_align_conclusion(domain,eq_value(fun_domain(v.trace),graph.x));
  v.function=fol_align_conclusion(function,fun_function(v.trace));
  fol_fold_end(&raw);
  v.domain=chain(domain,fol_object_congruence(v.normalize,unary(len,context.Bvar0)));
  return v;
}

static Symbol trace_word_value(const TraceWord *v,Symbol word,Symbol i){
  return term(v->xor,term(v->at,word,i),term(v->at,word,next_index(v->s,unary(v->len,word),i)));
}

static Theorem trace_at(const TraceWord *v,Symbol i,Theorem member){
  DefinitionState *s=v->s;Symbol g=get_thm(member)->x,b=context.Bvar0;
  Symbol trace=require_color_trace(s);
  ThmBody graph=view(get_thm(v->definition)->f,require_function_graph(s));
  Theorem normalized=logic_weaken(g,v->normalize);
  Theorem length=fol_object_congruence(logic_eq_symmetry(normalized),unary(v->len,b));
  Theorem at=apply(truth(g,fun_graph_value(s,graph.x,graph.y,i)),move_set(i,member,length));
  Symbol rawValue=trace_word_value(v,v->normalized,i);
  FolFold rawTrace,rawAt;
  fol_unfold_begin(&rawTrace,trace);fol_unfold_begin(&rawAt,v->at);
  at=fol_align_conclusion(at,eq_value(term(v->at,v->trace,i),rawValue));
  fol_fold_end(&rawAt);fol_fold_end(&rawTrace);
  Theorem fix=fol_object_congruence(normalized,trace_word_value(v,b,ctx_lift(i)));
  return chain(at,fol_align_conclusion(fix,eq_value(rawValue,trace_word_value(v,v->input,i))));
}

static Theorem word_fixed(const TraceWord *v,Symbol i,Theorem in){
  Symbol g=get_thm(in)->x;
  Theorem f=proof_template_instantiate(four_color_word_value(v->s),v->input,i);
  return apply(truth(g,f),bool_implications_conjoin(logic_weaken(g,v->word),in));
}

static Theorem xor_nonzero_at(const TraceWord *v,Symbol i,Theorem index,Theorem different){
  DefinitionState *s=v->s;Symbol g=get_thm(index)->x,a=term(v->at,v->input,i);
  Symbol j=next_index(s,v->n,i),b=term(v->at,v->input,j),z=boolean.False;
  Symbol value=term(v->xor,a,b),test=eq_value(value,z),h=both(g,test);
  Theorem atJ=apply(list(s,"list-cyclic-index",v->input,i,g),index);
  Theorem bothColors=bool_implications_conjoin(word_fixed(v,j,atJ),exact(g,four_color_clamp_digit(s,0)));
  Theorem exchange=apply(fact(s,"color-xor-target",pair(a,b),z,g),bothColors);
  Theorem equal=rewrite(logic_and_right(logic_assume(h)),logic_weaken(h,exchange));
  Theorem zero=fact(s,"color-xor-zero",a,Y,h);
  Theorem same=chain(chain(equal,zero),logic_weaken(h,word_fixed(v,i,index)));
  Theorem conflict=contradict(logic_eq_symmetry(same),logic_weaken(h,different),boolean.False);
  return reject(test,conflict);
}

static Theorem xor_member(DefinitionState *s,Symbol p,Symbol q,Theorem nonzero){
  Symbol g=get_thm(nonzero)->x,value=term(require_four_color_xor(s),p,q);
  Symbol four=require_four_colors(s),nz=require_nonzero_colors(s);
  Theorem start=truth(g,four_color_member(s,value));
  Theorem equal=exact(g,proof_template_instantiate(four_color_xor_clamp(s),p,q));
  Theorem range=move_point(four,start,equal);
  Theorem def=opened(nz,X,Y);
  ThmBody selection=view(get_thm(def)->f,require_select(s));
  Theorem test=fol_evaluate(value,selection.y);
  Theorem clauses=bool_implications_conjoin(range,fol_rewrite_reverse(nonzero,test));
  Theorem member=fol_rewrite_reverse(clauses,set_select_membership(value,selection.x,selection.y));
  return fol_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(value),def));
}

static Theorem trace_support(const TraceWord *v,Theorem adjacent){
  DefinitionState *s=v->s;Symbol g=get_thm(adjacent)->x,nz=require_nonzero_colors(s);
  Symbol range=unary(v->range,v->trace),x=set_subset_witness(range,nz),h=both(g,set_in(x,range)),i;
  Theorem in=logic_and_right(logic_assume(h));
  FolFold raw;fol_unfold_begin(&raw,v->range);
  Theorem read=fun_range_witness(v->trace,x,logic_weaken(h,v->function),in,&i);
  fol_fold_end(&raw);
  Theorem index=move_set(i,logic_and_left(read),logic_weaken(h,v->domain));
  Theorem diff=apply(fol_all_eliminate(logic_weaken(h,adjacent),i),index);
  Theorem value=trace_at(v,i,index);
  Symbol a=term(v->at,v->input,i),b=term(v->at,v->input,next_index(s,v->n,i));
  Theorem nzValue=xor_member(s,a,b,xor_nonzero_at(v,i,index,diff));
  fol_unfold_begin(&raw,v->at);
  Theorem shape=fol_align_conclusion(logic_and_right(read),eq_value(x,term(v->at,v->trace,i)));
  fol_fold_end(&raw);
  Theorem final=move_point(nz,nzValue,logic_eq_symmetry(chain(shape,value)));
  return set_subset_intro(range,nz,logic_curry(fol_align_conclusion(final,set_in(x,nz))));
}

static Theorem distinct_trace(DefinitionState *s,Theorem data){
  Symbol g=get_thm(data)->x;
  TraceWord v=trace_word(s,X,logic_and_left(data));
  Theorem range=trace_support(&v,logic_and_right(data));
  return apply(fact(s,"color-trace-space",X,Y,g),bool_implications_conjoin(v.word,range));
}

typedef struct {
  DefinitionState *s;
  Symbol map,ring,normal,k,word,at,len,clamp,darts,edge,node,range;
  Theorem length,perimeter,valid,colored;
} BoundaryWord;

static Symbol color_at(const BoundaryWord *b,Symbol k,Symbol x){return unary(b->clamp,term(b->at,k,x));}

static Theorem list_range_at(const BoundaryWord *b,Symbol i,Theorem bound){
  DefinitionState *s=b->s;Symbol g=get_thm(bound)->x,n=b->normal,x=term(b->at,n,i);
  Theorem typed=list(s,"to-list-valid",b->ring,Y,g);
  Theorem function=list_function(s,n,typed);
  Theorem domain=apply(list(s,"list-length-valid",n,Y,g),typed);
  Theorem belongs=move_set(i,bound,domain);
  Theorem in=apply(truth(g,fun_apply_range(n,i)),bool_implications_conjoin(function,belongs));
  FolFold rawAt,rawImage;
  fol_unfold_begin(&rawAt,b->at);fol_unfold_begin(&rawImage,b->range);
  Theorem result=fol_align_conclusion(in,set_in(x,unary(b->range,n)));
  fol_fold_end(&rawImage);fol_fold_end(&rawAt);
  return result;
}

static Theorem boundary_edge_adjacency(const BoundaryWord *b,Symbol left,Symbol right,Theorem step,Theorem live){
  Symbol g=get_thm(step)->x,end=term(b->at,b->edge,left),c0=color_at(b,b->k,left),c1=color_at(b,b->k,right);
  Theorem colors=open_fact(logic_weaken(g,b->colored),opened(require_map_coloring(b->s),b->map,b->k));
  Theorem unequal=logic_and_right(apply(fol_all_eliminate(colors,left),live));
  unequal=fol_align_conclusion(unequal,neg(eq_value(color_at(b,b->k,end),c0)));
  Theorem shift=fol_object_congruence(step,color_at(b,ctx_lift(b->k),context.Bvar0));
  unequal=rewrite(unequal,fol_object_congruence(shift,neg(eq_value(context.Bvar0,ctx_lift(c0)))));
  Symbol test=eq_value(c0,c1),h=both(g,test);
  Theorem opposite=logic_eq_symmetry(logic_and_right(logic_assume(h)));
  return reject(test,logic_contradiction(opposite,logic_weaken(h,unequal),boolean.False));
}

static Theorem boundary_adjacency(const BoundaryWord *b,Symbol i,Theorem member,bool edge){
  DefinitionState *s=b->s;Symbol g=get_thm(member)->x,r=b->normal,n=unary(b->len,r),j=next_index(s,n,i);
  Symbol ri=term(b->at,r,i),rj=term(b->at,r,j),image=unary(b->range,r);
  Symbol ni=term(b->at,edge?b->edge:b->node,ri);
  Symbol perimeter=edge?require_map_simple_edge_cycle(s):require_map_node_perimeter(s);
  Theorem alignedLength=logic_weaken(g,b->length);
  Theorem extent=exact(g,list_equation(s,"list-length-normalized",b->ring,Y));
  Theorem lengths=chain(alignedLength,logic_eq_symmetry(extent));
  Theorem iIn=move_set(i,member,lengths);
  Theorem jIn=apply(list(s,"list-cyclic-index",r,i,g),iIn);
  Theorem data=open_fact(logic_weaken(g,b->perimeter),opened(perimeter,b->map,b->ring));
  Theorem subset=logic_and_left(data);
  Theorem cycle=logic_and_right(logic_and_right(data));
  Theorem step=apply(fol_all_eliminate(cycle,i),iIn);
  step=fol_align_conclusion(step,eq_value(ni,rj));
  Theorem dartI=subset_member(ri,image,b->darts,subset,list_range_at(b,i,iIn));
  Theorem deny;
  if(edge){
    deny=boundary_edge_adjacency(b,ri,rj,step,dartI);
  }else{
    Theorem dartJ=subset_member(rj,image,b->darts,subset,list_range_at(b,j,jIn));
    Theorem flags=apply(fact(s,"map-coloring-node",b->map,b->k,g),logic_weaken(g,b->valid));
    Theorem all=rewrite(logic_weaken(g,b->colored),flags);
    Theorem rowI=apply(fol_all_eliminate(all,ri),dartI);
    Theorem rowJ=apply(fol_all_eliminate(all,rj),dartJ);
    Symbol e=term(b->at,ctx_lift(b->edge),context.Bvar0);
    Theorem follow=fol_object_congruence(step,color_at(b,ctx_lift(b->k),e));
    Theorem changed=chain(logic_eq_symmetry(follow),logic_and_left(rowI));
    deny=rewrite(logic_and_right(rowJ),fol_object_congruence(changed,
      neg(eq_value(context.Bvar0,ctx_lift(color_at(b,b->k,rj))))));
  }
  Theorem ai=apply(fact(s,"boundary-color-value",pair(b->ring,b->k),i,g),iIn);
  Theorem aj=apply(fact(s,"boundary-color-value",pair(b->ring,b->k),j,g),jIn);
  Symbol expectedJ=next_index(s,unary(b->len,b->word),i);
  Symbol body=term(b->at,ctx_lift(b->word),next_index(s,context.Bvar0,ctx_lift(i)));
  Theorem adjust=fol_object_congruence(lengths,body);
  adjust=fol_align_conclusion(adjust,eq_value(term(b->at,b->word,expectedJ),term(b->at,b->word,j)));
  Theorem comparison=logic_eq_congruence(equality_axioms.Eq,ai,chain(adjust,aj));
  return rewrite(deny,fol_object_congruence(logic_eq_symmetry(comparison),neg(context.Bvar0)));
}

static Theorem boundary_trace(DefinitionState *s,Theorem data,bool edge){
  Symbol g=get_thm(data)->x,m=p0(X),r=p1(X),len=require_list_length(s);
  Symbol wordOp=four_color_patch_require(s,PATCH_BOUNDARY_COLORS);
  Symbol w=term(wordOp,r,Y),t=unary(require_color_trace(s),w),space=require_trace_space(s);
  Theorem properties=fact(s,"boundary-color-word",r,Y,g),rest=logic_and_right(data);
  BoundaryWord b={.s=s,.map=m,.ring=r,.normal=unary(require_to_list(s),r),.k=Y,.word=w,
    .at=require_graph_apply(s),.len=len,.clamp=require_to_four_color(s),.darts=unary(require_map_darts(s),m),
    .edge=unary(require_map_edge(s),m),.node=unary(require_map_node(s),m),.range=require_function_image(s),
    .length=logic_and_right(properties),.perimeter=logic_and_left(rest),.valid=logic_and_left(data),.colored=logic_and_right(rest)};
  Theorem rule=fact(s,"color-word-distinct-trace",w,Y,g);
  Symbol premises=view(get_thm(rule)->y,boolean.Impl).x,all=view(premises,boolean.And).y;
  Symbol i=fol_witness(all,false),on=set_in(i,unary(len,w)),h=both(g,on);
  Theorem row=boundary_adjacency(&b,i,logic_and_right(logic_assume(h)),edge);
  Theorem adjacent=fol_all_intro(all,logic_curry(row));
  Theorem trace=apply(rule,bool_implications_conjoin(logic_and_left(properties),adjacent));
  return move_set(t,trace,fol_object_congruence(b.length,unary(space,context.Bvar0)));
}

typedef struct {
  DefinitionState *s;
  Symbol map,ring,set,space,word,trace,realized,data;
  Theorem definition;
} TraceFamily;

static TraceFamily trace_family(DefinitionState *s,Symbol m,Symbol r,bool incoming){
  Symbol op=incoming?require_map_incoming_trace_family(s):require_map_trace_family(s);
  Symbol realized=incoming?require_map_incoming_trace_realized(s):require_map_trace_realized(s);
  Symbol trace=incoming?require_color_incoming_trace(s):require_color_trace(s);
  Symbol space=require_trace_space(s),len=require_list_length(s);
  return (TraceFamily){.s=s,.map=m,.ring=r,.set=term(op,m,r),.space=unary(space,unary(len,r)),
    .word=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),.trace=trace,
    .realized=realized,.data=pair(m,r),.definition=opened(op,m,r)};
}

static Theorem family_selection(const TraceFamily *v,Symbol t){
  ThmBody selected=view(get_thm(v->definition)->f,require_select(v->s));
  Theorem formula=proof_congruence(sets.In,proof_refl(t),v->definition);
  Theorem choose=set_select_membership(t,selected.x,selected.y);
  Theorem eval=proof_congruence(boolean.And,proof_refl(set_in(t,selected.x)),fol_evaluate(t,selected.y));
  return proof_trans(proof_trans(formula,choose),eval);
}

static Theorem family_finite(const TraceFamily *v){
  DefinitionState *s=v->s;Symbol g=boolean.True,len=require_list_length(s);
  ThmBody selected=view(get_thm(v->definition)->f,require_select(s));
  Theorem finite=fact(s,"trace-space-finite",unary(len,v->ring),Y,g);
  Theorem space=select_finite(s,v->definition,finite);
  Theorem subset=set_select_subset(selected.x,selected.y);
  Theorem shape=proof_congruence(sets.Subset,v->definition,proof_refl(selected.x));
  Theorem inside=fol_rewrite_reverse(truth(g,subset),shape);
  return logic_close(bool_implications_conjoin(space,inside));
}

static Theorem realization(const TraceFamily *v,Symbol t,Theorem actual,Symbol *k){
  Theorem def=opened(v->realized,v->data,t);
  Theorem exists=open_fact(actual,def);
  *k=fol_witness(get_thm(exists)->y,true);
  return fol_exists_eliminate(exists);
}

static Theorem realize(const TraceFamily *v,Symbol t,Symbol k,Theorem colored,Theorem eq){
  Theorem def=opened(v->realized,v->data,t);
  Theorem witness=fol_exists_intro(get_thm(def)->f,k,bool_implications_conjoin(colored,eq));
  return fol_rewrite_reverse(witness,def);
}

static Theorem family_member(const TraceFamily *v,Symbol t,Theorem premise,bool edge){
  DefinitionState *s=v->s;Symbol g=get_thm(premise)->x,p=set_in(t,v->set),e=term(v->realized,v->data,t);
  Symbol in=both(g,p),out=both(g,e),k;
  Theorem equation=family_selection(v,t);
  Theorem parts=fol_rewrite(fol_align_conclusion(logic_and_right(logic_assume(in)),get_thm(equation)->out),equation);
  Theorem forwards=fol_align_conclusion(logic_and_right(parts),e);
  Theorem recorded=logic_and_right(logic_assume(out)),witness=realization(v,t,recorded,&k);
  Theorem need=bool_implications_conjoin(logic_weaken(out,logic_and_left(premise)),
    bool_implications_conjoin(logic_weaken(out,logic_and_right(premise)),logic_and_left(witness)));
  const char *name=edge?"map-boundary-edge-trace-valid":
    v->trace==require_color_incoming_trace(s)?"map-boundary-incoming-valid":"map-boundary-trace-valid";
  Theorem valid=apply(fact(s,name,v->data,k,out),need);
  Theorem shown=move_point(v->space,valid,logic_eq_symmetry(logic_and_right(witness)));
  Theorem inside=bool_implications_conjoin(shown,recorded);
  Theorem back=fol_rewrite_reverse(fol_align_conclusion(inside,get_thm(equation)->f),equation);
  return logic_equivalence(logic_curry(forwards),logic_curry(fol_align_conclusion(back,p)));
}

static Theorem zero_trace(DefinitionState *s,Symbol g){
  Symbol z=boolean.False;
  Theorem word=fact(s,"color-word-empty",X,Y,g);
  Theorem cycle=apply(fact(s,"color-path-trace-cyclic",z,Y,g),word);
  ThmBody path=view(view(get_thm(cycle)->y,equality_axioms.Eq).x,require_color_path_trace(s));
  Theorem empty=fact(s,"color-path-trace-empty",path.y,Y,g);
  return chain(logic_eq_symmetry(cycle),empty);
}

static Theorem zero_boundary(const TraceFamily *v,Symbol k,Theorem length){
  DefinitionState *s=v->s;Symbol g=get_thm(length)->x,w=term(v->word,v->ring,k);
  Theorem info=fact(s,"boundary-color-word",v->ring,k,g);
  Theorem zero=chain(logic_and_right(info),length);
  Theorem normal=list_empty_from_length(s,w,zero);
  Symbol word=require_is_color_word(s);
  Theorem isList=logic_and_left(open_fact(logic_and_left(info),opened(word,w,w)));
  Theorem typed=apply(list(s,"to-list-identity",w,Y,g),isList);
  Theorem canonical=chain(logic_eq_symmetry(typed),normal);
  Theorem convert=fol_object_congruence(canonical,unary(v->trace,context.Bvar0));
  return chain(convert,zero_trace(s,g));
}

static Theorem empty_trace_space(const TraceFamily *v,Theorem length){
  DefinitionState *s=v->s;Symbol g=get_thm(length)->x,z=boolean.False,len=require_list_length(s);
  Theorem theory=fact(s,"color-word-distinct-trace",z,Y,g);
  Symbol all=view(view(get_thm(theory)->y,boolean.Impl).x,boolean.And).y;
  Symbol i=fol_witness(all,false),h=both(g,set_in(i,unary(len,z)));
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Theorem index=logic_and_right(logic_assume(h));
  Theorem zero=exact(h,list_equation(s,"list-length-empty",X,Y));
  Theorem falseIn=move_set(i,index,zero);
  Theorem none=proof_trans(proof_diagonal_congruence(boolean.Not,set_empty(i)),bool_evaluate(neg(z)));
  Theorem vacuous=contradict(falseIn,truth(h,proof_symm(none)),row.y);
  Theorem allRows=fol_all_intro(all,logic_curry(fol_align_conclusion(vacuous,row.y)));
  Theorem inside=apply(theory,bool_implications_conjoin(fact(s,"color-word-empty",X,Y,g),allRows));
  Theorem sizes=chain(exact(g,list_equation(s,"list-length-empty",X,Y)),logic_eq_symmetry(length));
  Theorem size=fol_object_congruence(sizes,unary(require_trace_space(s),context.Bvar0));
  Theorem atSize=move_set(unary(v->trace,z),inside,size);
  return move_point(v->space,atSize,zero_trace(s,g));
}

static Theorem colorable_of_coloring(const TraceFamily *v,Symbol k,Theorem colored){
  Theorem def=opened(require_map_colorable(v->s),v->map,v->map);
  return fol_rewrite_reverse(fol_exists_intro(get_thm(def)->f,k,colored),def);
}

static Theorem selected_realization(const TraceFamily *v,Symbol t,Theorem member,Symbol *k){
  Theorem eq=family_selection(v,t);
  Theorem all=fol_rewrite(fol_align_conclusion(member,get_thm(eq)->out),eq);
  return realization(v,t,logic_and_right(all),k);
}

static Theorem family_singleton(const TraceFamily *v,Theorem size,Theorem colorable){
  DefinitionState *s=v->s;Symbol g=get_thm(colorable)->x,z=boolean.False,single=set_singleton(z);
  Symbol t=set_subset_witness(v->set,single),h=both(g,set_in(t,v->set)),k;
  Theorem member=logic_and_right(logic_assume(h));
  Theorem witness=selected_realization(v,t,member,&k);
  Theorem trace=chain(logic_and_right(witness),zero_boundary(v,k,logic_weaken(h,size)));
  Theorem onlyZero=fol_rewrite_reverse(trace,set_singleton_membership(t,z));
  Theorem belongs=set_subset_intro(v->set,single,logic_curry(onlyZero));

  Theorem def=opened(require_map_colorable(s),v->map,v->map);
  Theorem exists=open_fact(colorable,def),inSpace=empty_trace_space(v,size);
  k=fol_witness(get_thm(exists)->y,true);
  Theorem colored=fol_exists_eliminate(exists);
  Theorem constr=realize(v,z,k,colored,logic_eq_symmetry(zero_boundary(v,k,size)));
  Theorem eq=family_selection(v,z);
  Theorem zeroMember=fol_rewrite_reverse(fol_align_conclusion(bool_implications_conjoin(inSpace,constr),get_thm(eq)->f),eq);
  t=set_subset_witness(single,v->set);h=both(g,set_in(t,single));
  Theorem equal=fol_rewrite(logic_and_right(logic_assume(h)),set_singleton_membership(t,z));
  Theorem kept=move_point(v->set,logic_weaken(h,zeroMember),logic_eq_symmetry(equal));
  Theorem complete=set_subset_intro(single,v->set,logic_curry(fol_align_conclusion(kept,set_in(t,v->set))));
  return fol_rewrite(bool_implications_conjoin(belongs,complete),set_extensionality(v->set,single));
}

static Theorem family_empty(const TraceFamily *v,Theorem length,Symbol target){
  DefinitionState *s=v->s;Symbol g=get_thm(length)->x,z=boolean.False;
  Symbol color=unary(require_map_colorable(s),v->map);
  Symbol good=both(g,color),bad=both(g,neg(color)),t=set_subset_witness(v->set,z);
  Symbol h=both(bad,set_in(t,v->set)),k;
  Theorem actual=logic_and_right(logic_assume(h));
  Theorem colors=logic_and_left(selected_realization(v,t,actual,&k));
  Theorem exists=colorable_of_coloring(v,k,colors);
  Theorem denied=contradict(exists,logic_extract(h,neg(color)),set_in(t,z));
  Theorem missing=set_subset_intro(v->set,z,logic_curry(denied)),trivial=truth(bad,set_empty_subset(v->set));
  Theorem negative=fol_rewrite(bool_implications_conjoin(missing,trivial),set_extensionality(v->set,z));
  Theorem positive=family_singleton(v,logic_weaken(good,length),logic_and_right(logic_assume(good)));
  ThmBody rhs=view(view(target,equality_axioms.Eq).y,conditional.Ite);
  ThmBody branches=view(rhs.y,boolean.Pair);
  Theorem then=four_color_walkup_choose(rhs.x,branches.x,branches.y,true,logic_and_right(logic_assume(good)));
  Theorem otherwise=four_color_walkup_choose(rhs.x,branches.x,branches.y,false,logic_and_right(logic_assume(bad)));
  return cases(g,color,chain(positive,logic_eq_symmetry(then)),chain(negative,logic_eq_symmetry(otherwise)));
}

#include "trace-family-rotation.inc"
#include "trace-family-incoming.inc"
#include "trace-color-third.inc"
#include "trace-palette-affine.inc"
#include "trace-palette-word.inc"
#include "trace-palette-coloring.inc"
#include "cyclic-index-graph.inc"
#include "trace-active-rank.inc"
#include "trace-rotate-cons.inc"
#include "trace-family-reroot.inc"
#include "trace-flip-views.inc"
#include "trace-rotate-rank.inc"
#include "trace-flip-rotation.inc"
#include "trace-matching-rotation.inc"
#include "trace-rotation-period.inc"
#include "trace-family-reduction.inc"
#include "trace-switch-rotation.inc"
#include "trace-switch-reroot.inc"
#include "list-port-flip.inc"
#include "list-port-flip-cons.inc"
#include "trace-duplicate-ports.inc"
#include "trace-family-fixed.inc"
#include "trace-merge-ports.inc"
#include "trace-family-external.inc"
#include "trace-perimeter-step.inc"
#include "trace-perimeter-induction.inc"
#include "trace-family-normalized.inc"
#include "trace-perimeter-kempe.inc"

Theorem four_color_trace_family(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool space=!strcmp(name,"trace-space-finite"),finite=!strcmp(name,"map-trace-family-finite");
  bool distinct=!strcmp(name,"color-word-distinct-trace"),boundary=!strcmp(name,"map-boundary-trace-valid");
  bool edgeBoundary=!strcmp(name,"map-boundary-edge-trace-valid"),edgeMember=!strcmp(name,"map-edge-trace-family-member");
  bool entry=!strcmp(name,"color-trace-value");
  bool empty=!strcmp(name,"map-trace-family-empty");
  bool back=!strcmp(name,"ring-rotate-back-shape"),backAt=!strcmp(name,"ring-rotate-back-at");
  bool inverses=!strcmp(name,"ring-rotate-back-inverses"),incoming=!strcmp(name,"color-incoming-trace-space");
  bool incBoundary=!strcmp(name,"map-boundary-incoming-valid"),incMember=!strcmp(name,"map-incoming-trace-family-member");
  bool forward=!strcmp(name,"map-incoming-trace-family-forward");
  bool third=!strcmp(name,"color-nonzero-xor-third");
  bool affine=!strcmp(name,"color-palette-affine-on");
  bool wordPalette=!strcmp(name,"color-word-palette-trace-on"),mapPalette=!strcmp(name,"map-palette-coloring-values");
  bool paletteRows=!strcmp(name,"trace-palette-rows");
  bool familyPalette=!strcmp(name,"map-trace-family-palette");
  bool cyclic=!strcmp(name,"natural-cyclic-indices"),cycleValue=!strcmp(name,"cyclic-index-graph-value");
  bool cyclePerm=!strcmp(name,"cyclic-index-graph-permutation");
  bool rankFull=!strcmp(name,"list-active-count-rank"),rankCons=!strcmp(name,"list-active-rank-cons");
  bool rankSnoc=!strcmp(name,"list-active-rank-snoc-prefix"),rankBound=!strcmp(name,"list-active-rank-bound");
  bool countCons=!strcmp(name,"list-active-count-cons"),countSnoc=!strcmp(name,"list-active-count-snoc");
  bool rotateCons=!strcmp(name,"ring-rotate-cons"),rotateBoundary=!strcmp(name,"boundary-colors-rotate");
  bool rotateFamily=!strcmp(name,"map-trace-family-rotate"),rotateIncoming=!strcmp(name,"map-incoming-trace-family-rotate");
  bool activeList=!strcmp(name,"trace-active-list"),flipShape=!strcmp(name,"trace-flip-shape");
  bool flipValue=!strcmp(name,"trace-flip-value");
  bool rotateCount=!strcmp(name,"list-active-rotate-count"),rotateIndex=!strcmp(name,"list-active-rotate-index");
  bool rotateFlip=!strcmp(name,"trace-flip-rotate");
  bool rotateMatching=!strcmp(name,"trace-matching-rotate");
  bool rotateConcat=!strcmp(name,"ring-rotate-concat"),rotatePeriod=!strcmp(name,"ring-rotate-period");
  bool reductionShapes=!strcmp(name,"map-perimeter-trace-shapes");
  bool reduceTrace=!strcmp(name,"map-perimeter-reduce-trace");
  bool switchRotate=!strcmp(name,"trace-switch-rotate");
  bool rotatePoint=!strcmp(name,"map-incoming-trace-family-rotate-point");
  bool rotateBy=!strcmp(name,"map-incoming-trace-family-rotate-by");
  bool unrotatePoint=!strcmp(name,"map-incoming-trace-family-unrotate-point");
  bool rerootSwitch=!strcmp(name,"map-incoming-trace-family-reroot-switch");
  bool portShape=!strcmp(name,"list-port-flip-shape"),portValue=!strcmp(name,"list-port-flip-value");
  bool portBridge=!strcmp(name,"trace-port-flip");
  bool portCons=!strcmp(name,"list-port-flip-cons");
  bool portAgreement=!strcmp(name,"list-port-flip-mask-agreement");
  bool tailMask=!strcmp(name,"list-tail-mask-value");
  bool duplicatePorts=!strcmp(name,"trace-matching-duplicate"),fixedSwitch=!strcmp(name,"map-perimeter-fixed-switch");
  bool mergePorts=!strcmp(name,"trace-matching-merge");
  bool externalSwitch=!strcmp(name,"map-perimeter-external-switch");
  bool perimeterStep=!strcmp(name,"map-perimeter-switch-step");
  bool switchInduction=!strcmp(name,"map-incoming-trace-family-switch-typed");
  bool normalization=!strcmp(name,"map-perimeter-normalization"),normalizeColors=!strcmp(name,"boundary-colors-normalized");
  bool normalizeIncoming=!strcmp(name,"map-incoming-trace-family-normalized"),normalizeForward=!strcmp(name,"map-trace-family-normalized");
  bool normSwitch=!strcmp(name,"map-incoming-trace-family-switch");
  bool perimeterClosed=!strcmp(name,"map-perimeter-kempe-closed"),goodHit=!strcmp(name,"map-perimeter-good-trace-hit");
  if(normalization||normalizeColors||normalizeIncoming||normalizeForward){
    (void)list_truth(s,"to-list-idempotent",X,Y);(void)list_truth(s,"list-length-normalized",X,Y);
    if(normalizeColors){
      (void)four_color_finitary_fact(s,"boundary-color-word",X,Y);
      (void)four_color_finitary_fact(s,"boundary-color-value",X,Y);
    }
    if(normalizeIncoming||normalizeForward)(void)four_color_finitary_fact(s,"boundary-colors-normalized",X,Y);
  }else if(normSwitch){
    const char *const laws[]={"map-perimeter-normalization","map-incoming-trace-family-normalized","map-incoming-trace-family-switch-typed"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)list_truth(s,"to-list-valid",X,Y);
  }else if(perimeterClosed){
    const char *const laws[]={"map-incoming-trace-family-switch","map-incoming-trace-family-forward",
      "trace-switch-rotate","map-trace-family-finite","map-trace-family-palette","trace-space-shape"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  }else if(goodHit)(void)four_color_finitary_fact(s,"map-perimeter-kempe-closed",X,Y);
  else if(switchInduction){
    const char *const laws[]={"map-perimeter-reduce-trace","map-perimeter-switch-step","trace-space-shape",
      "trace-active-list","trace-flip-shape","matching-empty"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    const char *const lists[]={"list-length-natural","list-length-empty","to-list-identity"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    (void)set(s,"nat-induction",X,Y,boolean.True);(void)set(s,"nat-zero",X,Y,boolean.True);
    (void)arithmetic(s,"to-nat-identity",X,Y,boolean.True);
    (void)cardinal_truth(s,"cardinality-empty",X,Y);(void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
    (void)set_select_empty(X);
  }else if(perimeterStep){
    const char *const laws[]={"map-perimeter-fixed-switch","map-perimeter-external-switch","map-incoming-trace-family-reroot-switch"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)list_truth(s,"list-length-natural",X,Y);(void)set(s,"nat-member",X,Y,boolean.True);
  }else if(mergePorts){
    const char *const laws[]={"list-port-flip-cons","trace-port-flip","trace-active-list","list-active-count-cons",
      "matching-smooth-leading","matching-smooth-leading-selection","list-port-flip-mask-agreement","list-tail-mask-value",
      "color-nonzero-xor-third","color-xor-commutative","color-xor-cancel","to-color-identity"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);(void)four_color_zero_successor_member(s,X);
    (void)set(s,"nat-zero",X,Y,boolean.True);(void)arithmetic(s,"to-nat-identity",X,Y,boolean.True);
  }else if(duplicatePorts){
    const char *const laws[]={"list-port-flip-cons","trace-port-flip","trace-active-list","list-active-count-cons",
      "matching-prepend-pair","matching-prepend-pair-selection","list-tail-mask-value","color-nonzero-xor-third"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);(void)four_color_zero_successor_member(s,X);
    (void)set(s,"nat-zero",X,Y,boolean.True);(void)arithmetic(s,"to-nat-identity",X,Y,boolean.True);
  }else if(externalSwitch){
    const char *const laws[]={"map-paired-trace-external-prefix","trace-matching-merge","map-paired-coloring-lift-external",
      "map-paired-trace-external","map-incoming-trace-family-member","trace-space-shape","color-xor-diagonal"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    const char *const lists[]={"list-cons-equality","list-cons-length","list-cons-valid","list-cons-head","list-length-natural",
      "list-cons-tail-value","to-list-identity","list-length-valid"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    (void)four_color_zero_successor_member(s,X);(void)fun_apply_range(X,Y);
    (void)set(s,"ordinal-successor-comparison",X,Y,boolean.True);(void)set(s,"nat-zero",X,Y,boolean.True);
    (void)arithmetic(s,"to-nat-identity",X,Y,boolean.True);
  }else if(fixedSwitch){
    const char *const laws[]={"map-perimeter-trace-shapes","trace-matching-duplicate","map-paired-coloring-lift-fixed",
      "map-paired-trace-fixed","map-incoming-trace-family-member","trace-space-shape","to-color-identity"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  }else if(portAgreement){
    const char *const laws[]={"list-port-flip-shape","list-port-flip-value","list-active-rank-bound"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  }else if(portCons){
    const char *const laws[]={"list-port-flip-shape","list-port-flip-value","list-active-rank-cons","list-active-rank-bound"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    const char *const listLaws[]={"list-cons-valid","list-cons-length","list-cons-head","list-cons-tail-value",
      "list-length-natural","to-list-identity"};
    for(unsigned i=0;i<sizeof(listLaws)/sizeof(*listLaws);++i)(void)list_truth(s,listLaws[i],X,Y);
    const char *const setLaws[]={"nat-member","nat-predecessor","nat-zero","ordinal-successor-comparison","ordinal-subset-order"};
    for(unsigned i=0;i<sizeof(setLaws)/sizeof(*setLaws);++i)(void)set(s,setLaws[i],X,Y,boolean.True);
    (void)arithmetic(s,"to-nat-identity",X,Y,boolean.True);
    (void)cardinal_truth(s,"natural-filter-restrict",X,Y);(void)cardinal_truth(s,"cardinality-empty",X,Y);
    (void)set_select_empty(X);(void)set_empty_subset(X);
  }else if(tailMask)(void)set_select_membership(X,Y,X);
  else if(portShape||portValue){
    (void)list_truth(s,"list-graph-shape",X,Y);(void)list_truth(s,"list-length-natural",X,Y);
    (void)fun_graph_value(s,X,Y,X);
  }else if(portBridge){
    const char *const laws[]={"trace-flip-shape","trace-flip-value","trace-space-shape","list-port-flip-shape","list-port-flip-value"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)list_truth(s,"to-list-identity",X,Y);
  }else if(rerootSwitch){
    const char *const laws[]={"map-incoming-trace-family-rotate-by","map-incoming-trace-family-unrotate-point",
      "ring-rotate-by-properties"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)list_truth(s,"list-rotate-by-zero",X,Y);(void)list_truth(s,"list-rotate-by-step",X,Y);
    (void)set(s,"nat-weak-induction",X,Y,boolean.True);
  }else if(reduceTrace){
    const char *const laws[]={"map-perimeter-selected-reduction","map-incoming-trace-family-rotate-by",
      "ring-rotate-by-properties","map-paired-coloring-restrict","map-incoming-trace-family-member"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)four_color_nonzero_membership(s,four_color_digit(s,1));
    (void)list_truth(s,"list-length-natural",X,Y);(void)set(s,"nat-member",X,Y,boolean.True);
  }else if(rotateBy||unrotatePoint){
    (void)four_color_finitary_fact(s,"map-incoming-trace-family-rotate-point",X,Y);
    if(rotateBy){
      (void)list_truth(s,"list-rotate-by-zero",X,Y);(void)list_truth(s,"list-rotate-by-step",X,Y);
      (void)four_color_finitary_fact(s,"ring-rotate-by-properties",X,Y);
      (void)set(s,"nat-weak-induction",X,Y,boolean.True);
    }else{
      const char *const laws[]={"map-incoming-trace-family-rotate-by","ring-rotate-perimeter","ring-rotate-period",
        "ring-rotate-shape","trace-space-shape"};
      for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
      const char *const lists[]={"list-nonempty-decomposition","list-length-natural","list-rotate-by-head","to-list-identity"};
      for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
      (void)arithmetic(s,"to-nat-identity",X,Y,boolean.True);
    }
  }else if(switchRotate)(void)four_color_finitary_fact(s,"trace-matching-rotate",X,Y);
  else if(rotatePoint){
    (void)four_color_finitary_fact(s,"trace-switch-rotate",X,Y);
    (void)four_color_finitary_fact(s,"map-incoming-trace-family-rotate",X,Y);
    (void)four_color_finitary_fact(s,"trace-space-shape",X,Y);
  }else if(reductionShapes){
    const char *const laws[]={"map-incoming-trace-family-member","map-paired-trace-fixed","map-paired-trace-external",
      "trace-space-shape","color-xor-diagonal"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    const char *const lists[]={"list-cons-length","list-cons-valid","list-cons-head","list-length-natural",
      "list-cons-tail-value","to-list-identity","list-length-valid"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    (void)four_color_zero_successor_member(s,X);(void)fun_apply_range(X,Y);
    (void)set(s,"ordinal-successor-comparison",X,Y,boolean.True);(void)set(s,"nat-zero",X,Y,boolean.True);
    (void)arithmetic(s,"to-nat-identity",X,Y,boolean.True);
  }else if(rotatePeriod||rotateConcat){
    const char *const lists[]={"list-concat-empty-left","list-concat-empty-right","to-list-identity"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    if(rotatePeriod)(void)four_color_finitary_fact(s,"ring-rotate-concat",X,Y);
    else{
      const char *const step[]={"list-length-empty","list-rotate-by-zero","list-rotate-by-head","list-cons-concat",
        "list-concat-assoc","list-structural-induction","list-cons-normalized","list-cons-length","list-length-natural"};
      for(unsigned i=0;i<sizeof(step)/sizeof(*step);++i)(void)list_truth(s,step[i],X,Y);
      (void)four_color_finitary_fact(s,"ring-rotate-cons",X,Y);
      (void)arithmetic(s,"to-nat-identity",X,Y,boolean.True);
    }
  }else if(rotateMatching){
    const char *const laws[]={"trace-flip-rotate","matching-cyclic-conjugation","matching-selection-transport",
      "matching-carrier","trace-active-list","trace-space-shape","ring-rotate-shape","list-active-rotate-count",
      "cyclic-index-graph-permutation"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);(void)arithmetic(s,"to-nat-identity",X,Y,boolean.True);
    (void)fun_inverse_injective(X);(void)fun_inverse_projections(X);
  }else if(rotateFlip){
    const char *const laws[]={"trace-space-shape","ring-rotate-shape","ring-rotate-at","trace-flip-value",
      "trace-flip-shape","list-active-rotate-count","list-active-rotate-index","list-active-rank-bound",
      "cyclic-index-graph-permutation","cyclic-index-graph-value"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)list_truth(s,"to-list-identity",X,Y);(void)list_truth(s,"list-cyclic-index",X,Y);
    (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);(void)fun_inverse_value(X,Y);
  }else if(rotateCount||rotateIndex){
    const char *const laws[]={"list-active-count-cons","ring-rotate-cons","ring-rotate-shape"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)list_truth(s,"list-nonempty-decomposition",X,Y);(void)list_truth(s,"to-list-identity",X,Y);
    if(rotateCount)(void)four_color_finitary_fact(s,"list-active-count-snoc",X,Y);
    else{
      const char *const laws[]={"list-active-count-rank","list-active-rank-cons","list-active-rank-snoc-prefix",
        "list-active-rank-bound","ring-rotate-at"};
      for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
      const char *const lists[]={"list-cyclic-index","list-length-natural","list-cons-length","list-snoc-valid",
        "list-snoc-last","list-snoc-old-value"};
      for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
      const char *const setLaws[]={"successor-membership","successor-injective","nat-zero","nat-member",
        "ordinal-subset-order","membership-irreflexive"};
      for(unsigned i=0;i<sizeof(setLaws)/sizeof(*setLaws);++i)(void)set(s,setLaws[i],X,Y,boolean.True);
      (void)arithmetic(s,"to-nat-identity",X,Y,boolean.True);
      const char *const cardLaws[]={"nat-cardinality-natural","natural-filter-restrict","cardinality-empty"};
      for(unsigned i=0;i<sizeof(cardLaws)/sizeof(*cardLaws);++i)(void)cardinal_truth(s,cardLaws[i],X,Y);
      (void)set_select_empty(X);(void)set_empty_subset(X);
    }
  }else if(activeList||flipShape||flipValue){
    (void)four_color_finitary_fact(s,"trace-space-shape",X,Y);
    (void)list_truth(s,"to-list-identity",X,Y);
    if(activeList){
      (void)four_color_finitary_fact(s,"trace-active-views",X,Y);(void)set_select_congruence(X,X,Y);
    }
    else{
      (void)four_color_finitary_fact(s,"trace-active-list",X,Y);
      (void)four_color_normalization_identity(require_kempe_direction_private(s),X);
      (void)list_truth(s,"list-length-natural",X,Y);(void)list_truth(s,"list-graph-shape",X,Y);
      (void)fun_graph_value(s,X,Y,X);
    }
  }else if(rotateCons||rotateBoundary){
    (void)four_color_finitary_fact(s,"ring-rotate-shape",X,Y);
    (void)four_color_finitary_fact(s,"ring-rotate-at",X,Y);
    (void)list_truth(s,"to-list-identity",X,Y);
    if(rotateCons){
      const char *const lists[]={"list-cons-length","list-snoc-length","list-cons-valid","list-snoc-valid",
        "list-cons-tail-value","list-cons-head","list-snoc-last","list-snoc-old-value","list-length-natural"};
      for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
      (void)arithmetic(s,"to-nat-identity",X,Y,boolean.True);
      const char *const sets[]={"successor-membership","successor-injective","nat-member","membership-irreflexive"};
      for(unsigned i=0;i<sizeof(sets)/sizeof(*sets);++i)(void)set(s,sets[i],X,Y,boolean.True);
    }else{
      (void)four_color_finitary_fact(s,"boundary-color-word",X,Y);
      (void)four_color_finitary_fact(s,"boundary-color-value",X,Y);
      (void)list_truth(s,"list-length-normalized",X,Y);
      (void)list_truth(s,"list-cyclic-index",X,Y);
    }
  }else if(rotateFamily||rotateIncoming){
    const char *const laws[]={"boundary-colors-rotate","boundary-color-word","ring-rotate-perimeter","ring-rotate-trace"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    if(rotateIncoming){
      const char *const incomingLaws[]={"map-incoming-trace-family-member","color-incoming-from-shape",
        "ring-rotate-back-inverses","color-incoming-trace-forward","ring-rotate-shape"};
      for(unsigned i=0;i<sizeof(incomingLaws)/sizeof(*incomingLaws);++i)
        (void)four_color_finitary_fact(s,incomingLaws[i],X,Y);
    }else (void)four_color_finitary_fact(s,"map-trace-family-member",X,Y);
  }else if(rankFull){
    (void)set_lattice_selected(false,X,Y);(void)set_select_subset(X,Y);
  }else if(rankCons)(void)list_truth(s,"list-prefix-rank-cons",X,Y);
  else if(countCons)(void)list_truth(s,"list-filter-count-cons",X,Y);
  else if(rankSnoc||countSnoc){
    const char *const lists[]={"list-snoc-length","list-snoc-valid","to-list-identity","list-length-natural",
      "list-snoc-old-value","list-snoc-last"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    (void)cardinal_truth(s,"natural-filter-restrict",X,Y);
    (void)arithmetic(s,"to-nat-identity",X,Y,boolean.True);(void)set(s,"successor-membership",X,Y,boolean.True);
    if(countSnoc){
      (void)four_color_finitary_fact(s,"list-active-rank-snoc-prefix",X,Y);
      (void)four_color_finitary_fact(s,"list-active-count-rank",X,Y);
      (void)cardinal_truth(s,"natural-filter-successor",X,Y);
    }else (void)set_select_congruence(X,X,Y);
  }else if(rankBound){
    const char *const cards[]={"finite-cardinality","finite-subset","finite-proper-subset-cardinality"};
    for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
    (void)list_truth(s,"list-length-natural",X,Y);(void)cardinal_natural_value(s,X);
    (void)set(s,"membership-irreflexive",X,Y,boolean.True);
  }else if(cyclePerm){
    (void)four_color_finitary_fact(s,"natural-cyclic-indices",X,Y);
    (void)four_color_finitary_fact(s,"cyclic-index-graph-value",X,Y);
    (void)cardinal_truth(s,"finite-injective-endomorphism",X,Y);
    (void)cardinal_natural_value(s,X);(void)fun_graph_domain(s,X,Y);(void)fun_graph_function(s,X,Y);
    (void)fun_injective_from_values(X);(void)fun_range_subset(X,Y);
  }else if(cyclic){
    (void)four_color_finitary_fact(s,"ring-cyclic-inverse",X,Y);
    (void)list_truth(s,"list-cyclic-index",X,Y);(void)list_truth(s,"list-length-valid",X,Y);
    (void)fun_graph_domain(s,X,Y);(void)fun_graph_function(s,X,Y);
  }else if(cycleValue)(void)fun_graph_value(s,X,Y,X);
  else if(familyPalette){
    const char *const laws[]={"map-palette-coloring-values","color-word-palette-trace-on",
      "map-boundary-trace-valid","map-trace-family-member","boundary-color-word","boundary-color-value"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)list_truth(s,"list-length-normalized",X,Y);(void)list_truth(s,"list-length-valid",X,Y);
    (void)list_truth(s,"to-list-valid",X,Y);(void)fun_apply_range(X,Y);
  }else if(mapPalette){
    (void)four_color_finitary_fact(s,"to-color-identity",X,Y);
    (void)four_color_finitary_fact(s,"map-closed-carrier",X,Y);
    (void)fun_graph_value(s,X,Y,X);(void)fun_injective_values(X,X,Y);(void)fun_apply_range(X,Y);
    (void)four_color_member(s,X);
  }else if(wordPalette){
    const char *const laws[]={"color-palette-affine-on","to-color-word-identity","trace-space-shape","color-trace-list"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)fun_graph_value(s,X,Y,X);(void)fun_graph_domain(s,X,Y);(void)fun_graph_function(s,X,Y);
    (void)four_color_word_value(s);(void)four_color_member(s,X);
    (void)list_truth(s,"list-cyclic-index",X,Y);(void)list_truth(s,"list-length-valid",X,Y);
    (void)list_truth(s,"list-length-natural",X,Y);
  }else if(paletteRows){
    (void)four_color_finitary_fact(s,"trace-space-shape",X,Y);
    (void)fun_graph_value(s,X,Y,X);(void)fun_graph_domain(s,X,Y);(void)fun_graph_function(s,X,Y);
    (void)list_truth(s,"list-length-valid",X,Y);(void)list_truth(s,"list-length-natural",X,Y);
  }else if(affine){
    const char *const laws[]={"color-nonzero-xor-third","to-color-identity","color-xor-zero",
      "color-xor-target","color-xor-commutative","color-xor-cancel","color-xor-associative","color-xor-diagonal"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)four_color_member(s,X);(void)four_color_xor_clamp(s);(void)four_color_clamp_digit(s,0);
    (void)fun_injective_values(X,X,Y);(void)fun_apply_range(X,Y);
  }else if(third){
    (void)four_color_nonzero_membership(s,X);
    for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b){
      (void)four_color_xor_digit(s,a,b);(void)four_color_digit_equal(s,a,b);
    }
  }else if(forward){
    const char *const laws[]={"map-incoming-trace-family-member","map-trace-family-member","boundary-color-word","color-incoming-trace-forward"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  }else if(incBoundary){
    const char *const laws[]={"map-boundary-trace-valid","color-incoming-trace-space","boundary-color-word"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  }else if(incMember)(void)four_color_finitary_fact(s,"map-boundary-incoming-valid",X,Y);
  else if(back||backAt){
    (void)list_truth(s,"list-length-natural",X,Y);(void)list_truth(s,"list-length-valid",X,Y);
    (void)fun_graph_function(s,X,Y);(void)fun_graph_domain(s,X,Y);(void)fun_graph_value(s,X,Y,X);
  }else if(inverses){
    const char *const laws[]={"ring-rotate-back-shape","ring-rotate-back-at","ring-rotate-shape",
      "ring-rotate-at","ring-cyclic-inverse"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)list_truth(s,"list-cyclic-index",X,Y);(void)list_truth(s,"to-list-identity",X,Y);
  }else if(incoming){
    const char *const laws[]={"color-incoming-from-shape","color-incoming-trace-forward",
      "ring-rotate-back-inverses","ring-rotate-back-shape","ring-rotate-range","ring-rotate-trace",
      "color-trace-list","trace-space-shape","color-trace-space"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)list_truth(s,"to-list-identity",X,Y);
  }else if(space||finite){
    (void)cardinal_truth(s,"finite-subset",X,Y);
    if(space){
      const char *const cards[]={"finite-product","finite-powerset","finite-image"};
      for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
      (void)cardinal_natural_value(s,X);
      (void)arithmetic(s,"to-nat-closed",X,Y,boolean.True);
      (void)set(s,"nat-zero",X,Y,boolean.True);(void)set(s,"nat-successor",X,Y,boolean.True);
      (void)arithmetic_successor_zero(s);(void)arithmetic_successor_one(s);
    }else (void)four_color_finitary_fact(s,"trace-space-finite",X,Y);
  }else if(distinct){
    const char *const laws[]={"color-trace-space","to-color-word-identity","color-xor-zero","color-xor-target"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)list_truth(s,"list-cyclic-index",X,Y);
    (void)fun_graph_domain(s,X,Y);(void)fun_graph_function(s,X,Y);(void)fun_graph_value(s,X,Y,X);
    (void)four_color_clamp_digit(s,0);(void)four_color_word_value(s);(void)four_color_member(s,X);
    (void)four_color_xor_clamp(s);
  }else if(entry){
    (void)four_color_finitary_fact(s,"to-color-word-identity",X,Y);
    (void)fun_graph_domain(s,X,Y);(void)fun_graph_function(s,X,Y);(void)fun_graph_value(s,X,Y,X);
  }else if(boundary||edgeBoundary){
    const char *const laws[]={"boundary-color-word","boundary-color-value","map-coloring-node","color-word-distinct-trace"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    const char *const lists[]={"list-cyclic-index","list-length-normalized","list-length-valid","to-list-valid"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    (void)fun_apply_range(X,Y);
  }else if(empty){
    const char *const laws[]={"boundary-color-word","color-word-empty","color-path-trace-empty","color-path-trace-cyclic",
      "color-word-distinct-trace"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)list_truth(s,"list-length-empty",X,Y);(void)list_truth(s,"to-list-identity",X,Y);
  }else (void)four_color_finitary_fact(s,edgeMember?"map-boundary-edge-trace-valid":"map-boundary-trace-valid",X,Y);

  FolOperator ops[]={{require_color_trace(s),0,1},{require_to_color_word(s),0,1},{require_is_color_word(s),0,1},
    {require_color_words(s),0,1},{require_trace_space(s),0,1},{require_map_trace_family(s),0,2},
    {require_map_trace_realized(s),0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},
    {require_is_list(s),0,1},{require_graph_apply(s),0,2},{require_to_four_color(s),0,1},
    {require_four_color_xor(s),0,2},{require_function_image(s),0,1},{require_function_graph(s),2,2},
    {require_select(s),2,2},{sets.Image,2,2},{require_finite(s),0,1},{require_natural(s),0,1},
    {require_to_nat(s),0,1},{require_cardinality(s),0,1},{require_successor(s),0,1},{require_natural_successor(s),0,1},
    {require_is_finite_map(s),0,1},{require_map_darts(s),0,1},{require_map_node(s),0,1},{require_map_edge(s),0,1},
    {require_map_node_perimeter(s),0,2},{require_map_simple_edge_cycle(s),0,2},{require_map_coloring(s),0,2},{require_map_colorable(s),0,1},
    {four_color_patch_require(s,PATCH_BOUNDARY_COLORS),0,2},
    {require_ring_rotate_back(s),0,1},{require_list_rotate_once(s),0,1},
    {require_color_reverse_index(s),0,2},{require_color_incoming_trace(s),0,1},
    {require_color_incoming_from(s),0,2},{require_map_incoming_trace_family(s),0,2},
    {require_map_incoming_trace_realized(s),0,2},{require_permutation_on(s),0,2},
    {require_trace_palette(s),0,2},{require_to_trace(s),0,1},{require_color_palette_private(s),0,1},
    {require_map_palette_coloring(s),0,2},{require_map_face(s),0,1},{require_map_closed(s),0,2},
    {require_closed_under(s),0,2},{require_cyclic_index_graph(s),0,1},
    {require_list_active_indices(s),0,2},{require_list_active_rank(s),0,2},
    {require_nat_cardinality(s),0,1},{require_list_cons(s),0,2},{require_list_snoc(s),0,2},
    {require_trace_active(s),0,2},{require_trace_flip(s),0,2},{require_kempe_direction_private(s),0,1},
    {require_trace_rotate_mask(s),0,2},{require_list_port_flip(s),0,2},{require_list_tail_mask(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Theorem result;
  if(back)result=retreat_shape(s);
  else if(space)result=finite_space(s);
  else if(normalizeColors)result=normalize_boundary_colors(s);
  else if(normalizeIncoming||normalizeForward)result=normalize_trace_family(s,normalizeIncoming);
  else if(normalization){
    FolOperator shaped[]={{require_map_quasicubic(s),0,2},{require_injective_function(s),0,1},
      {require_map_node_orbit(s),0,2}};
    FolFold shapes[sizeof(shaped)/sizeof(*shaped)];fol_operators_begin(shapes,sizeof(shaped)/sizeof(*shaped),shaped);
    result=normalize_perimeter_geometry(s);
    fol_operators_end(shapes,sizeof(shaped)/sizeof(*shaped));
  }
  else if(portCons)result=list_port_flip_cons(s,get_thm(opened(target,X,Y))->f);
  else if(portShape){
    Symbol goal=get_thm(opened(target,X,Y))->f;
    ThmBody flip=view(view(view(goal,boolean.And).x,require_is_list(s)).x,require_list_port_flip(s));
    ThmBody args=view(flip.y,boolean.Pair);
    ListPortFlip v=list_port_flip(s,flip.x,args.x,args.y);
    result=logic_close(fol_align_conclusion(list_flip_shape(&v,boolean.True),goal));
  }
  else if(rotateCons)result=rotate_cons(s,get_thm(opened(target,X,Y))->f);
  else if(rotateBoundary)result=rotate_boundary_colors(s);
  else if(rankFull){
    ActiveWord word=active_word(s,X,Y);
    result=active_count_rank(&word);
  }else if(countCons||countSnoc){
    Symbol goal=get_thm(opened(target,X,Y))->f;
    result=countCons?cons_count(s,goal):snoc_count(s,goal);
  }
  else if(finite){
    TraceFamily v=trace_family(s,X,Y,false);
    result=family_finite(&v);
  }else{
    ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
    Theorem input=logic_assume(law.x);
    if(backAt)result=retreat_at(s,input,law.y);
    else if(third)result=third_color(s,input,law.y);
    else if(affine)result=generic_palette_affine(s,input);
    else if(wordPalette)result=generic_palette_word(s,input);
    else if(paletteRows)result=generic_trace_palette_rows(s,input,law.y);
    else if(mapPalette)result=map_palette_coloring(s,input,law.y);
    else if(familyPalette)result=palette_family(s,input);
    else if(cyclic)result=natural_cyclic_indices(s,input);
    else if(cycleValue)result=cyclic_graph_entry(s,input);
    else if(cyclePerm)result=cyclic_graph_permutation(s,input);
    else if(rankCons)result=rank_cons(s,input,law.y);
    else if(rankSnoc)result=rank_snoc_prefix(s,input,law.y);
    else if(rankBound)result=rank_bound(s,input);
    else if(rotateFamily||rotateIncoming)result=rotate_family(s,input,rotateIncoming);
    else if(rotateCount)result=rotate_active_count(s,input);
    else if(rotateIndex)result=rotate_active_index(s,input,law.y);
    else if(rotateFlip)result=rotate_flip(s,input,law.y);
    else if(portValue){
      ThmBody eq=view(law.y,equality_axioms.Eq),read=view(eq.x,require_graph_apply(s));
      ThmBody flip=view(read.x,require_list_port_flip(s)),args=view(flip.y,boolean.Pair);
      ListPortFlip v=list_port_flip(s,flip.x,args.x,args.y);
      result=list_flip_value(&v,read.y,input);
    }else if(portBridge)result=trace_port_flip(s,input,law.y);
    else if(portAgreement)result=list_port_flip_mask_agreement(s,input,law.y);
    else if(normSwitch||perimeterClosed||goodHit){
      FolOperator shaped[]={{require_map_plain(s),0,1},{require_map_planar(s),0,1},{require_map_quasicubic(s),0,2},
        {require_trace_switch_witness(s),0,2},{require_noncrossing_matching(s),0,2},{require_matching_selection(s),0,2},
        {require_kempe_closed(s),0,2},{require_diagram_good_at_trace(s),0,2},{require_diagram_extension_at_trace(s),0,2}};
      FolFold shapes[sizeof(shaped)/sizeof(*shaped)];fol_operators_begin(shapes,sizeof(shaped)/sizeof(*shaped),shaped);
      if(normSwitch)result=normalized_incoming_switch(s,input,law.y);
      else if(perimeterClosed)result=perimeter_kempe_closed(s,input);
      else result=perimeter_good_trace_hit(s,input,law.y);
      fol_operators_end(shapes,sizeof(shaped)/sizeof(*shaped));
    }
    else if(duplicatePorts||fixedSwitch||mergePorts||externalSwitch||perimeterStep||switchInduction){
      FolOperator shaped[]={{require_matching_prepend_pair(s),0,2},{require_matching_smooth_leading(s),0,2},{require_noncrossing_matching(s),0,2},
        {require_matching_selection(s),0,2},{require_trace_switch_witness(s),0,2},{require_map_plain(s),0,1},
        {require_map_quasicubic(s),0,2},{require_map_paired_walkup(s),0,2},{require_map_paired_perimeter(s),0,2},
        {require_list_last_or(s),0,2},{require_list_rotate_by(s),0,2},{require_map_planar(s),0,1}};
      FolFold shapes[sizeof(shaped)/sizeof(*shaped)];
      fol_operators_begin(shapes,sizeof(shaped)/sizeof(*shaped),shaped);
      if(mergePorts)result=merge_ports_matching(s,input,law.y);
      else if(duplicatePorts)result=duplicate_ports_matching(s,input,law.y);
      else if(externalSwitch)result=external_switches(s,input,law.y);
      else if(perimeterStep)result=perimeter_switch_step(s,input,law.y);
      else if(switchInduction)result=perimeter_switch_induction(s,input);
      else result=fixed_switches(s,input,law.y);
      fol_operators_end(shapes,sizeof(shaped)/sizeof(*shaped));
    }
    else if(tailMask){
      ThmBody out=view(view(law.y,equality_axioms.Eq).x,sets.In);
      ThmBody args=view(out.y,require_list_tail_mask(s));
      result=tail_mask_bit(s,args.x,args.y,out.x,input);
    }
    else if(rotateMatching){
      FolOperator shaped[]={{require_trace_rotate_matching(s),0,2},{require_noncrossing_matching(s),0,2},
        {require_noncrossing_matching_on(s),0,2},{require_matching_selection(s),0,2},
        {require_graph_conjugate(s),0,2},{require_function_domain(s),0,1},
        {require_function_image(s),0,1},{require_injective_function(s),0,1}};
      FolFold shapes[sizeof(shaped)/sizeof(*shaped)];
      fol_operators_begin(shapes,sizeof(shaped)/sizeof(*shaped),shaped);
      result=rotate_matching(s,input,law.y);
      fol_operators_end(shapes,sizeof(shaped)/sizeof(*shaped));
    }else if(rotatePeriod||rotateConcat){
      FolOperator shaped[]={{require_list_concat(s),0,2},{require_list_singleton(s),0,1},{require_list_rotate_by(s),0,2}};
      FolFold shapes[sizeof(shaped)/sizeof(*shaped)];
      fol_operators_begin(shapes,sizeof(shaped)/sizeof(*shaped),shaped);
      result=rotatePeriod?rotation_full_turn(s,input):rotate_whole_prefix(s,input);
      fol_operators_end(shapes,sizeof(shaped)/sizeof(*shaped));
    }else if(reductionShapes||reduceTrace){
      FolOperator shaped[]={{require_map_paired_walkup(s),0,2},{require_map_paired_perimeter(s),0,2},
        {require_map_plain(s),0,1},{require_map_planar(s),0,1},{require_map_quasicubic(s),0,2},
        {require_list_last_or(s),0,2},{require_list_rotate_by(s),0,2}};
      FolFold shapes[sizeof(shaped)/sizeof(*shaped)];
      fol_operators_begin(shapes,sizeof(shaped)/sizeof(*shaped),shaped);
      result=reductionShapes?perimeter_trace_shapes(s,input,law.y):perimeter_reduce_trace(s,input,law.y);
      fol_operators_end(shapes,sizeof(shaped)/sizeof(*shaped));
    }else if(switchRotate||rotatePoint){
      FolOperator shaped[]={{require_trace_switch_witness(s),0,2},{require_noncrossing_matching(s),0,2},
        {require_matching_selection(s),0,2},{require_trace_rotate_matching(s),0,2}};
      FolFold shapes[sizeof(shaped)/sizeof(*shaped)];
      fol_operators_begin(shapes,sizeof(shaped)/sizeof(*shaped),shaped);
      result=switchRotate?rotate_switch_witness(s,input,law.y):incoming_rotation_point(s,input,law.y);
      fol_operators_end(shapes,sizeof(shaped)/sizeof(*shaped));
    }else if(rotateBy||unrotatePoint||rerootSwitch){
      FolOperator shaped[]={{require_trace_switch_witness(s),0,2},{require_list_rotate_by(s),0,2},
        {require_map_quasicubic(s),0,2},{require_list_tail(s),0,1}};
      FolFold shapes[sizeof(shaped)/sizeof(*shaped)];
      fol_operators_begin(shapes,sizeof(shaped)/sizeof(*shaped),shaped);
      if(rotateBy)result=incoming_reroot_forward(s,input,law.y);
      else if(unrotatePoint)result=incoming_unrotate_point(s,input,law.y);
      else result=incoming_reroot_iff(s,input,law.y);
      fol_operators_end(shapes,sizeof(shaped)/sizeof(*shaped));
    }
    else if(activeList)result=trace_active_list(s,input);
    else if(flipShape||flipValue){
      FolFold meet;fol_fold_begin(&meet,require_intersection(s));
      Theorem guard=flipValue?logic_and_left(input):input;
      ThmBody traceGuard=view(get_thm(guard)->y,boolean.And);
      Symbol t=view(traceGuard.x,sets.In).x,d=view(traceGuard.y,sets.In).x;
      TraceFlipView v=trace_flip_view(s,t,d,flipValue?p0(Y):Y,guard);
      result=flipShape?trace_flip_shape(&v):trace_flip_entry(&v,p1(Y),logic_and_right(input));
      fol_fold_end(&meet);
    }
    else if(inverses)result=inverse_rotations(s,input);
    else if(incoming)result=incoming_space(s,input);
    else if(incBoundary)result=boundary_incoming_space(s,input);
    else if(forward)result=incoming_family_forward(s,input);
    else if(entry){
      TraceWord word=trace_word(s,X,logic_and_left(input));
      result=trace_at(&word,Y,logic_and_right(input));
    }else if(distinct)result=distinct_trace(s,input);
    else if(boundary||edgeBoundary)result=boundary_trace(s,input,edgeBoundary);
    else if(empty){
      TraceFamily v=trace_family(s,X,Y,false);
      result=family_empty(&v,input,law.y);
    }else{
      TraceFamily v=trace_family(s,p0(X),p1(X),incMember);
      result=family_member(&v,Y,input,edgeMember);
    }
    result=fol_align_conclusion(result,law.y);
  }
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
