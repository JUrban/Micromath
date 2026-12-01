#include "patch-proof.h"
#include "color-bits.h"
#include "definitions/four-color/finitary.h"
#include "definitions/four-color/masks.h"
#include "definitions/four-color/patch.h"
#include "definitions/graphs.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/lists/theorems.h"
#include "prover/sets/algebra.h"
#include "prover/sets/graphs.h"
#include <string.h>

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol p){return unary(boolean.P0,p);}
static Symbol p1(Symbol p){return unary(boolean.P1,p);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}

static Theorem apply(Theorem law,Theorem input){
  return logic_apply(law,fol_align_conclusion(input,view(get_thm(law)->y,boolean.Impl).x));
}

static Theorem chain(Theorem first,Theorem second){
  ThmBody a=view(get_thm(first)->y,equality_axioms.Eq),b=view(get_thm(second)->y,equality_axioms.Eq);
  return logic_eq_transitive(first,fol_align_conclusion(second,eq_value(a.y,b.y)));
}

static Theorem rewrite(Theorem input,Theorem equal){
  return logic_eq_rewrite(fol_align_conclusion(input,view(get_thm(equal)->y,equality_axioms.Eq).x),equal);
}

static Theorem change_set(Theorem member,Theorem eq,Symbol x){
  return rewrite(member,logic_eq_argument(sets.In,logic_weaken(get_thm(member)->x,eq),x,true));
}

static Theorem change_point(Theorem member,Theorem eq,Symbol set){
  return rewrite(member,logic_eq_argument(sets.In,logic_weaken(get_thm(member)->x,eq),set,false));
}

static Theorem apply_at(Symbol at,Symbol graph,Symbol i,Symbol j,Theorem equal){
  Theorem result=fol_object_congruence(equal,term(at,ctx_lift(graph),context.Bvar0));
  return fol_align_conclusion(result,eq_value(term(at,graph,i),term(at,graph,j)));
}

static Theorem lookup_equal(Symbol at,Symbol a,Symbol b,Symbol i,Theorem equal){
  Theorem result=fol_object_congruence(equal,term(at,context.Bvar0,ctx_lift(i)));
  return fol_align_conclusion(result,eq_value(term(at,a,i),term(at,b,i)));
}

static Symbol word_op(DefinitionState *s){return four_color_patch_require(s,PATCH_BOUNDARY_COLORS);}

static Theorem patch_trace_compatibility_view(DefinitionState *s,Symbol colors){
  Symbol compatible=four_color_patch_require(s,PATCH_TRACE_COMPATIBLE),trace=require_color_trace(s),
    bd=four_color_patch_require(s,PATCH_DISK_BOUNDARY),br=four_color_patch_require(s,PATCH_REMAINDER_BOUNDARY),
    reverse=four_color_patch_require(s,PATCH_REVERSE_LIST),rotate=require_list_rotate_once(s);
  Symbol t=unary(trace,term(word_op(s),unary(bd,X),p0(colors)));
  Symbol u=unary(trace,term(word_op(s),unary(br,X),p1(colors)));
  Symbol named=eq_value(u,unary(rotate,unary(reverse,t)));
  Theorem definition=opened(compatible,X,colors);
  FolFold raw[3];
  fol_unfold_begin(&raw[0],compatible);
  fol_unfold_begin(&raw[1],bd);
  fol_unfold_begin(&raw[2],br);
  Theorem result=proof_trans(definition,fol_equal(get_thm(definition)->f,named));
  for(unsigned i=3;i-->0;)fol_fold_end(&raw[i]);
  return result;
}

static Symbol color_at(DefinitionState *s,Symbol graph,Symbol x){
  return unary(require_to_four_color(s),term(require_graph_apply(s),graph,x));
}

static Theorem word_definition(DefinitionState *s,Symbol boundary,Symbol k,Symbol *body){
  Symbol listMap=require_list_map(s);
  *body=color_at(s,ctx_lift(k),context.Bvar0);
  Theorem definition=opened(word_op(s),boundary,k);
  return proof_trans(definition,fol_equal(get_thm(definition)->f,term(listMap,boundary,*body)));
}

static Theorem normalize_list(DefinitionState *s,Symbol word,Theorem valid){
  Symbol g=get_thm(valid)->x;
  return fol_align_conclusion(apply(truth(g,list_truth(s,"to-list-identity",word,Y)),valid),
    eq_value(unary(require_to_list(s),word),word));
}

static Theorem word_shape(DefinitionState *s){
  Symbol g=boolean.True,word=term(word_op(s),X,Y),palette=require_four_colors(s);
  Symbol at=require_graph_apply(s),len=require_list_length(s),list=require_is_list(s),op=require_is_color_word(s);
  Symbol body,src=unary(require_to_list(s),X);
  Theorem definition=word_definition(s,X,Y,&body);
  Theorem valid=truth(g,list_truth(s,"list-map-valid",X,body));
  valid=fol_rewrite_reverse(valid,proof_diagonal_congruence(list,definition));
  Theorem size=proof_trans(proof_diagonal_congruence(len,definition),list_equation(s,"list-map-length",X,body));
  Theorem mapped=truth(g,eq_introduce(definition));
  Theorem domain=fol_object_congruence(mapped,fun_image(context.Bvar0));
  Theorem image=truth(g,eq_introduce(list_equation(s,"list-map-image",X,body)));
  domain=fol_align_conclusion(chain(domain,image),eq_value(fun_image(word),set_image(fun_image(src),body)));
  Symbol range=fun_image(word),y=set_subset_witness(range,palette),local=both(g,set_in(y,range));
  Theorem member=change_set(logic_and_right(logic_assume(local)),domain,y);
  Theorem exists=fol_rewrite(member,set_image_membership(y,fun_image(src),body));
  Symbol x=fol_witness(get_thm(exists)->y,true);
  Theorem entry=fol_align_conclusion(logic_and_right(fol_exists_eliminate(exists)),eq_value(y,color_at(s,Y,x)));
  Theorem in=truth(local,four_color_member(s,term(at,Y,x)));
  in=change_point(in,logic_eq_symmetry(entry),palette);
  Theorem subset=set_subset_intro(range,palette,logic_curry(in));
  Theorem color=fol_rewrite_reverse(bool_implications_conjoin(valid,subset),opened(op,word,word));
  return logic_close(bool_implications_conjoin(color,truth(g,eq_introduce(size))));
}

static Theorem word_value(DefinitionState *s,Symbol guard){
  Symbol b=p0(X),k=p1(X),at=require_graph_apply(s),body,w=term(word_op(s),b,k);
  Theorem definition=word_definition(s,b,k,&body);
  Theorem size=truth(guard,list_truth(s,"list-length-normalized",b,Y));
  Theorem member=change_set(logic_assume(guard),size,Y);
  Theorem read=apply(truth(guard,list_truth(s,"list-map-value",pair(b,Y),body)),member);
  Symbol x=term(at,unary(require_to_list(s),b),Y);
  Theorem start=truth(guard,eq_introduce(proof_congruence(at,definition,proof_refl(Y))));
  Theorem result=chain(chain(start,read),truth(guard,eq_introduce(fol_value(x,body))));
  return fol_align_conclusion(result,eq_value(term(at,w,Y),color_at(s,k,x)));
}

typedef struct {
  Patch patch;
  PatchSide side[2];
  Symbol colors,k[2],word[2],boundary[2],n[2],reverse,reflected;
  Symbol trace,compatibility,agreement,aligned,delta;
  Theorem isWord[2],isList[2],wordNormal,wordLength[2],reflectedToDisk,reflectedToRem;
} PatchTrace;

static Theorem list_length_law(DefinitionState *s,Symbol g,Symbol word){
  return truth(g,list_truth(s,"list-length-normalized",word,Y));
}

static PatchTrace patch_trace(DefinitionState *s,Theorem valid,Symbol colors){
  PatchTrace t={.patch=four_color_patch_data(s,valid),.colors=colors,.k={p0(colors),p1(colors)},
    .reverse=four_color_patch_require(s,PATCH_REVERSE_LIST),.trace=require_color_trace(s),
    .compatibility=four_color_patch_require(s,PATCH_TRACE_COMPATIBLE),
    .agreement=four_color_patch_require(s,PATCH_COLOR_AGREEMENT)};
  const Patch *p=&t.patch;
  Symbol g=p->g,op=require_is_color_word(s),len=p->len;
  for(unsigned i=0;i<2;++i){
    t.side[i]=four_color_patch_side(p,i);
    Symbol word=t.word[i]=term(word_op(s),t.side[i].word,t.k[i]);
    t.boundary[i]=unary(p->list,t.side[i].word);
    t.n[i]=unary(len,t.boundary[i]);
    Theorem facts=truth(g,four_color_finitary_fact(s,"boundary-color-word",t.side[i].word,t.k[i]));
    t.isWord[i]=logic_and_left(facts);
    t.isList[i]=logic_and_left(fol_rewrite(t.isWord[i],opened(op,word,word)));
    t.wordLength[i]=chain(logic_and_right(facts),logic_eq_symmetry(list_length_law(s,g,t.side[i].word)));
  }
  t.reflected=unary(t.reverse,t.word[0]);
  t.wordNormal=normalize_list(s,t.word[0],t.isList[0]);
  Theorem reverseShape=truth(g,four_color_finitary_fact(s,"patch-reverse-shape",t.word[0],Y));
  Theorem reverseLength=chain(logic_and_right(reverseShape),list_length_law(s,g,t.word[0]));
  t.reflectedToDisk=chain(reverseLength,t.wordLength[0]);
  Theorem lengths=apply(truth(g,four_color_finitary_fact(s,"patch-boundary-lengths",X,Y)),valid);
  Theorem remToDisk=chain(chain(list_length_law(s,g,t.side[1].word),lengths),
    logic_eq_symmetry(list_length_law(s,g,t.side[0].word)));
  t.reflectedToRem=chain(t.reflectedToDisk,logic_eq_symmetry(remToDisk));
  t.delta=term(require_four_color_xor(s),term(p->at,t.reflected,boolean.False),term(p->at,t.word[1],boolean.False));
  t.aligned=term(four_color_patch_require(s,PATCH_ALIGNED_DISK_COLORING),X,colors);
  return t;
}

typedef struct {
  Symbol disk,rem;
  Theorem diskIn,remIn,same,diskColor,remColor;
} BoundaryRows;

static BoundaryRows boundary_rows(const PatchTrace *t,Symbol i,Theorem member){
  const Patch *p=&t->patch;
  DefinitionState *s=p->s;
  Symbol g=get_thm(member)->x,at=p->at,reverse=require_color_reverse_index(s);
  Symbol j=term(reverse,t->n[0],i),x=term(at,t->boundary[0],j),y=term(at,t->boundary[1],i);
  Theorem match=four_color_patch_fact(p,"patch-boundary-match",i,member);
  Theorem jIn=logic_and_left(match),typed=logic_and_left(logic_and_right(match));
  BoundaryRows b={.disk=x,.rem=y,.diskIn=logic_and_left(typed),.remIn=logic_and_right(typed),
    .same=logic_and_right(logic_and_right(match))};
  Theorem disk=apply(truth(g,four_color_finitary_fact(s,"boundary-color-value",pair(t->side[0].word,t->k[0]),j)),jIn);
  Theorem rem=apply(truth(g,four_color_finitary_fact(s,"boundary-color-value",pair(t->side[1].word,t->k[1]),i)),member);
  Symbol w=t->word[0],normal=unary(p->list,w),n=unary(p->len,normal),k=term(reverse,n,i);
  Theorem length=chain(list_length_law(s,g,w),logic_weaken(g,t->wordLength[0]));
  Theorem iIn=change_set(member,logic_eq_symmetry(t->reflectedToRem),i);
  iIn=change_set(iIn,logic_and_right(truth(g,four_color_finitary_fact(s,"patch-reverse-shape",w,Y))),i);
  Theorem reflected=apply(truth(g,four_color_finitary_fact(s,"patch-reverse-value",w,i)),iIn);
  reflected=fol_align_conclusion(reflected,eq_value(term(at,t->reflected,i),term(at,normal,k)));
  reflected=chain(reflected,lookup_equal(at,normal,w,k,logic_weaken(g,t->wordNormal)));
  Theorem position=fol_object_congruence(length,term(reverse,context.Bvar0,ctx_lift(i)));
  reflected=chain(reflected,apply_at(at,w,k,j,position));
  b.diskColor=chain(reflected,disk);
  b.remColor=rem;
  return b;
}

typedef struct {
  PatchTrace *trace;
  Theorem agreement;
} AgreedTrace;

static Theorem agreed_word_at(Symbol i,Symbol g,void *data){
  AgreedTrace *a=data;
  const PatchTrace *t=a->trace;
  const Patch *p=&t->patch;
  Theorem in=change_set(logic_and_right(logic_assume(g)),t->reflectedToRem,i);
  BoundaryRows rows=boundary_rows(t,i,in);
  Theorem agreement=fol_rewrite(logic_weaken(g,a->agreement),opened(t->agreement,X,t->colors));
  Theorem input=bool_implications_conjoin(bool_implications_conjoin(rows.diskIn,rows.remIn),rows.same);
  Theorem same=apply(fol_all_eliminate(agreement,pair(rows.disk,rows.rem)),input);
  Theorem output=chain(chain(rows.diskColor,same),logic_eq_symmetry(rows.remColor));
  return fol_align_conclusion(output,eq_value(term(p->at,t->reflected,i),term(p->at,t->word[1],i)));
}

static Theorem agreed_words(PatchTrace *t,Theorem agreement){
  const Patch *p=&t->patch;
  DefinitionState *s=p->s;
  Theorem shape=truth(p->g,four_color_finitary_fact(s,"patch-reverse-shape",t->word[0],Y));
  Theorem length=chain(t->reflectedToRem,logic_eq_symmetry(t->wordLength[1]));
  length=fol_align_conclusion(length,eq_value(unary(p->len,t->reflected),unary(p->len,t->word[1])));
  AgreedTrace a={.trace=t,.agreement=agreement};
  return list_extensionality(s,t->reflected,t->word[1],logic_and_left(shape),t->isList[1],length,agreed_word_at,&a);
}

static Theorem compatible_from_words(PatchTrace *t,Theorem agreement){
  const Patch *p=&t->patch;
  DefinitionState *s=p->s;
  Theorem words=agreed_words(t,agreement);
  Theorem trace=fol_object_congruence(logic_eq_symmetry(words),unary(t->trace,context.Bvar0));
  Theorem reversal=apply(truth(p->g,four_color_finitary_fact(s,"color-reverse-trace",t->word[0],Y)),t->isWord[0]);
  Theorem output=chain(trace,reversal);
  return fol_rewrite_reverse(output,patch_trace_compatibility_view(s,t->colors));
}

static Theorem align_disk_definition(const PatchTrace *t){
  DefinitionState *s=t->patch.s;
  Symbol op=four_color_patch_require(s,PATCH_ALIGNED_DISK_COLORING);
  Symbol graph=term(require_map_xor_coloring(s),t->side[0].map,pair(t->delta,t->k[0]));
  Theorem definition=opened(op,X,t->colors);
  return proof_trans(definition,fol_equal(get_thm(definition)->f,graph));
}

static Theorem align_at(const PatchTrace *t,Symbol x,Theorem domain){
  DefinitionState *s=t->patch.s;
  Symbol g=get_thm(domain)->x,args=pair(t->delta,t->k[0]),data=pair(t->side[0].map,args);
  Theorem law=four_color_finitary_fact(s,"map-xor-coloring-value",data,x);
  Theorem definition=align_disk_definition(t);
  Theorem read=truth(g,eq_introduce(proof_diagonal_congruence(require_to_four_color(s),
    proof_congruence(t->patch.at,definition,proof_refl(x)))));
  return chain(read,apply(truth(g,law),domain));
}

static Theorem compatible_agreement(PatchTrace *t,Theorem compatibility){
  const Patch *p=&t->patch;
  DefinitionState *s=p->s;
  Symbol g=p->g,at=p->at,colors=pair(t->aligned,t->k[1]),trace=t->trace;
  Theorem reversed=apply(truth(g,four_color_finitary_fact(s,"color-reverse-word",t->word[0],Y)),t->isWord[0]);
  Theorem reversedTrace=apply(truth(g,four_color_finitary_fact(s,"color-reverse-trace",t->word[0],Y)),t->isWord[0]);
  Theorem sameTrace=chain(reversedTrace,logic_eq_symmetry(fol_rewrite(compatibility,patch_trace_compatibility_view(s,t->colors))));
  sameTrace=fol_align_conclusion(sameTrace,eq_value(unary(trace,t->reflected),unary(trace,t->word[1])));
  Theorem length=chain(t->wordLength[1],logic_eq_symmetry(t->reflectedToRem));
  Theorem alignedWords=bool_implications_conjoin(bool_implications_conjoin(reversed,t->isWord[1]),
    bool_implications_conjoin(length,sameTrace));

  Theorem definition=opened(t->agreement,X,colors);
  Symbol all=get_thm(definition)->f,z=fol_witness(all,false),x=p0(z),y=p1(z);
  const PatchSide *d=&t->side[0],*r=&t->side[1];
  Symbol hd=term(at,d->graph,x),hr=term(at,r->graph,y);
  Symbol antecedent=both(both(set_in(x,d->carrier),set_in(y,r->carrier)),eq_value(hd,hr));
  Symbol local=both(g,antecedent);
  Theorem input=logic_and_right(logic_assume(local)),typed=logic_and_left(input),meet=logic_and_right(input);
  Theorem xIn=logic_and_left(typed),yIn=logic_and_right(typed);
  Theorem image=four_color_patch_image_member(p,d,x,xIn);
  image=change_point(image,meet,p->diskImage);
  Theorem seam=four_color_patch_fact(p,"patch-remainder-seam",y,yIn);
  Theorem on= rewrite(image,seam);
  Symbol i;
  Theorem located=list_range_witness(s,r->word,y,on,&i);
  Theorem index=change_set(logic_and_left(located),logic_eq_symmetry(list_length_law(s,local,r->word)),i);
  BoundaryRows rows=boundary_rows(t,i,index);
  Theorem yEq=logic_and_right(located);
  Theorem projected=apply_at(at,r->graph,y,rows.rem,yEq);
  Theorem xImage=chain(chain(meet,projected),logic_eq_symmetry(rows.same));
  Theorem xEq=four_color_patch_cancel_values(p,d->graph,d->injection,d->domain,
    x,rows.disk,xIn,rows.diskIn,xImage);
  Theorem first=fol_object_congruence(xEq,color_at(s,ctx_lift(t->aligned),context.Bvar0));
  first=chain(first,align_at(t,rows.disk,rows.diskIn));
  Symbol xor=require_four_color_xor(s);
  Theorem diskColor=fol_object_congruence(logic_eq_symmetry(rows.diskColor),term(xor,ctx_lift(t->delta),context.Bvar0));
  first=chain(first,diskColor);
  Theorem bound=change_set(index,logic_eq_symmetry(t->reflectedToRem),i);
  Theorem shift=four_color_finitary_fact(s,"color-trace-shift-at",pair(t->reflected,t->word[1]),i);
  Theorem translated=apply(truth(local,shift),bool_implications_conjoin(logic_weaken(local,alignedWords),bound));
  first=chain(chain(first,translated),rows.remColor);
  Theorem last=fol_object_congruence(logic_eq_symmetry(yEq),color_at(s,ctx_lift(t->k[1]),context.Bvar0));
  Theorem equal=chain(first,last);
  Theorem output=fol_all_intro(all,logic_curry(equal));
  return fol_rewrite_reverse(output,definition);
}

static Theorem colorability(const Patch *p,Symbol left,Symbol right){
  DefinitionState *s=p->s;
  Symbol g=p->g,colorable=require_map_colorable(s),col=require_map_coloring(s),ambient=p->ambientMap;
  Theorem definition=opened(colorable,ambient,ambient);
  Symbol local=both(g,left),exists=get_thm(definition)->f,k=fol_witness(exists,true);
  Theorem old=fol_rewrite(logic_and_right(logic_assume(local)),definition);
  Theorem legal=fol_exists_eliminate(old);
  Theorem parts=four_color_patch_fact(p,"patch-restrict-colorings",k,legal);
  Symbol kd=term(four_color_patch_require(s,PATCH_RESTRICT_DISK),X,k);
  Symbol kr=term(four_color_patch_require(s,PATCH_RESTRICT_REMAINDER),X,k),colors=pair(kd,kr);
  Theorem valid=logic_weaken(local,p->valid);
  Symbol compatible=four_color_patch_require(s,PATCH_TRACE_COMPATIBLE);
  Theorem agreement=logic_and_right(logic_and_right(parts));
  Theorem law=four_color_finitary_fact(s,"patch-agreement-trace",X,colors);
  Theorem trace=apply(truth(local,law),bool_implications_conjoin(valid,agreement));
  trace=fol_align_conclusion(trace,term(compatible,X,colors));
  Theorem facts=bool_implications_conjoin(logic_and_left(parts),bool_implications_conjoin(
    logic_and_left(logic_and_right(parts)),trace));
  Theorem forward=logic_curry(fol_exists_intro(right,colors,facts));

  local=both(g,right);
  colors=fol_witness(right,true);kd=p0(colors);kr=p1(colors);
  valid=logic_weaken(local,p->valid);
  parts=fol_exists_eliminate(logic_and_right(logic_assume(local)));
  PatchTrace t=patch_trace(s,valid,colors);
  Theorem dColor=logic_and_left(parts),rColor=logic_and_left(logic_and_right(parts));
  Theorem traceFits=fol_align_conclusion(logic_and_right(logic_and_right(parts)),term(compatible,X,colors));
  law=four_color_finitary_fact(s,"patch-trace-agreement",X,colors);
  Theorem aligns=apply(truth(local,law),bool_implications_conjoin(valid,traceFits));
  Symbol args=pair(t.delta,kd),disk=t.side[0].map;
  law=four_color_finitary_fact(s,"map-xor-coloring",disk,args);
  Theorem shifted=apply(truth(local,law),dColor);
  Theorem op=align_disk_definition(&t);
  shifted=fol_rewrite_reverse(shifted,proof_congruence(col,proof_refl(disk),op));
  Symbol aligned=pair(t.aligned,kr),glue=term(four_color_patch_require(s,PATCH_GLUE_COLORING),X,aligned);
  Theorem all=bool_implications_conjoin(shifted,bool_implications_conjoin(rColor,aligns));
  Theorem glued=four_color_patch_fact(&t.patch,"patch-glue-coloring",aligned,all);
  Theorem coloring=logic_and_right(logic_and_right(logic_and_right(glued)));
  Theorem back=fol_exists_intro(exists,glue,coloring);
  return logic_equivalence(forward,logic_curry(fol_rewrite_reverse(back,definition)));
}

#include "patch-trace-families.inc"

Theorem four_color_patch_trace(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  if(!strcmp(name,"patch-colorability-trace-families"))
    return theory_scratch_return(mark,patch_trace_families_theorem(s,target));
  bool shape=!strcmp(name,"boundary-color-word"),value=!strcmp(name,"boundary-color-value");
  bool assembly=!strcmp(name,"patch-colorability"),agree=!strcmp(name,"patch-agreement-trace");
  if(shape){
    (void)four_color_member(s,X);
    (void)list_equation(s,"list-map-image",X,Y);
    (void)list_equation(s,"list-map-length",X,Y);
    (void)list_truth(s,"list-map-valid",X,Y);
  }else if(value){
    (void)list_truth(s,"list-map-value",X,Y);
    (void)list_truth(s,"list-length-normalized",X,Y);
  }else{
    const char *laws[]={"boundary-color-word","boundary-color-value","patch-reverse-shape",
      "patch-reverse-value","patch-boundary-lengths","patch-boundary-match","color-reverse-trace"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)list_truth(s,"list-length-normalized",X,Y);
    (void)list_truth(s,"to-list-identity",X,Y);
    if(assembly){
      const char *deps[]={"patch-agreement-trace","patch-trace-agreement","patch-restrict-colorings",
        "patch-glue-coloring","map-xor-coloring"};
      for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
    }else if(!agree){
      const char *deps[]={"color-reverse-word","color-trace-shift-at","patch-remainder-seam","map-xor-coloring-value"};
      for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
    }
  }
  FolOperator ops[]={{require_list_length(s),0,1},{require_to_list(s),0,1},
    {require_is_list(s),0,1},{require_graph_apply(s),0,2},{require_to_four_color(s),0,1},
    {require_list_map(s),2,2},{word_op(s),0,2},{require_color_trace(s),0,1},
    {require_color_reverse_index(s),0,2},{require_four_color_xor(s),0,2},
    {require_map_darts(s),0,1},{require_map_coloring(s),0,2},
    {four_color_patch_require(s,PATCH_REVERSE_LIST),0,1},{require_map_xor_coloring(s),0,2},
    {four_color_patch_require(s,PATCH_TRACE_COMPATIBLE),0,2},{require_list_rotate_once(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Symbol statement=get_thm(opened(target,X,Y))->f;
  Theorem result;
  if(shape)result=word_shape(s);
  else{
    ThmBody implication=view(statement,boolean.Impl);
    if(value)result=word_value(s,implication.x);
    else if(assembly){
      Patch p=four_color_patch_data(s,logic_assume(implication.x));
      ThmBody equivalence=view(implication.y,equality_axioms.Eq);
      result=colorability(&p,equivalence.x,equivalence.y);
    }else{
      Theorem inputs=logic_assume(implication.x);
      PatchTrace t=patch_trace(s,logic_and_left(inputs),Y);
      Theorem known=logic_and_right(inputs);
      result=agree?compatible_from_words(&t,known):compatible_agreement(&t,known);
    }
    result=fol_align_conclusion(result,implication.y);
  }
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
