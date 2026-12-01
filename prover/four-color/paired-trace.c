#include "walkup-proof.h"
#include "color-bits.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/patch.h"
#include "definitions/four-color/walkup.h"
#include "definitions/functions.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include <string.h>

typedef struct {
  DefinitionState *s;
  Symbol g,m,d[2],at,clamp,n,e,z,ez,nz,fz,extra,tail,inner,old,ring,k[2];
  Symbol list,len,cons,map,last,from,trace,colors,xor,range;
  Theorem boundary,selection,oldColoring,agreement,geometry,cover,perimeter,valid,links;
} BoundaryTrace;

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Theorem truth(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(t));}
static Theorem exact(Symbol g,Theorem t){return truth(g,eq_introduce(proof_equation(t)));}

static Theorem kernel_chain(Theorem a,Theorem b){
  if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}

static Theorem chain(Theorem a,Theorem b){
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(x.y,y.y)));
}

static Theorem apply(Theorem law,Theorem premise){
  return logic_apply(law,fol_align_conclusion(premise,view(get_thm(law)->y,boolean.Impl).x));
}

static Theorem compose(Theorem premise,Theorem law){
  return bool_implication_transitive(fol_align_conclusion(premise,get_thm(law)->x),law);
}

static Theorem rewrite(Theorem t,Theorem eq){
  return logic_eq_rewrite(fol_align_conclusion(t,view(get_thm(eq)->y,equality_axioms.Eq).x),eq);
}

static Theorem fact(const BoundaryTrace *v,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,four_color_finitary_fact(v->s,name,a,b));
}

static Theorem list_fact(const BoundaryTrace *v,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,list_truth(v->s,name,a,b));
}

static Symbol at(const BoundaryTrace *v,Symbol a,Symbol b){return term(v->at,a,b);}
static Symbol color(const BoundaryTrace *v,Symbol k,Symbol x){return unary(v->clamp,at(v,k,x));}
static Symbol colors(const BoundaryTrace *v,Symbol w,Symbol k){return term(v->colors,w,k);}
static Symbol last(const BoundaryTrace *v,Symbol w,Symbol otherwise){return term(v->last,w,otherwise);}
static Symbol cons(const BoundaryTrace *v,Symbol a,Symbol w){return term(v->cons,a,w);}
static Symbol from(const BoundaryTrace *v,Symbol w,Symbol d){return term(v->from,w,d);}
static Symbol length(const BoundaryTrace *v,Symbol w){return unary(v->len,w);}
static Symbol image(const BoundaryTrace *v,Symbol w){return unary(v->range,unary(v->list,w));}
static Symbol delta(const BoundaryTrace *v,Symbol a,Symbol b){return term(v->xor,a,b);}

static Theorem in_subset(Symbol x,Symbol set,Symbol superset,Theorem cover,Theorem in){
  Symbol g=get_thm(in)->x;
  return apply(apply(truth(g,set_subset_eliminate(x,set,superset)),logic_weaken(g,cover)),in);
}

static Theorem set_move(Symbol x,Theorem in,Theorem eq){
  Symbol g=get_thm(in)->x;
  return rewrite(in,fol_object_congruence(logic_weaken(g,eq),set_in(ctx_lift(x),context.Bvar0)));
}

static Theorem color_move(const BoundaryTrace *v,Symbol k,Theorem eq){
  return fol_object_congruence(eq,color(v,ctx_lift(k),context.Bvar0));
}

static Theorem change_arguments(Symbol op,Theorem left,Theorem right){
  Symbol a=view(get_thm(left)->y,equality_axioms.Eq).y,b=view(get_thm(right)->y,equality_axioms.Eq).x;
  Theorem first=fol_object_congruence(left,term(op,context.Bvar0,ctx_lift(b)));
  Theorem second=fol_object_congruence(right,term(op,ctx_lift(a),context.Bvar0));
  return chain(first,second);
}

static Theorem color_map_view(const BoundaryTrace *v,Symbol w,Symbol k){
  Symbol body=color(v,ctx_lift(k),context.Bvar0);
  Theorem d=opened(v->colors,w,k);
  return kernel_chain(d,fol_equal(get_thm(d)->f,term(v->map,w,body)));
}

static Theorem color_cons(const BoundaryTrace *v,Symbol head,Symbol tail,Symbol k,Symbol g){
  Symbol body=color(v,ctx_lift(k),context.Bvar0);
  Theorem mapped=color_map_view(v,cons(v,head,tail),k);
  Theorem split=list_equation(v->s,"list-map-cons",pair(head,tail),body);
  Theorem entry=fol_value(head,body);
  Theorem cast=proof_congruence(v->cons,entry,proof_symm(color_map_view(v,tail,k)));
  return fol_align_conclusion(exact(g,kernel_chain(kernel_chain(mapped,split),cast)),
    eq_value(colors(v,cons(v,head,tail),k),cons(v,color(v,k,head),colors(v,tail,k))));
}

static Theorem color_last(const BoundaryTrace *v,Symbol w,Symbol k,Symbol d){
  Symbol g=v->g,body=color(v,ctx_lift(k),context.Bvar0),lastDart=last(v,w,d);
  Theorem before=proof_congruence(v->last,color_map_view(v,w,k),proof_symm(fol_value(d,body)));
  Theorem image=list_equation(v->s,"list-last-or-map",pair(w,d),body);
  Theorem after=fol_value(lastDart,body);
  return fol_align_conclusion(exact(g,kernel_chain(kernel_chain(before,image),after)),
    eq_value(last(v,colors(v,w,k),color(v,k,d)),color(v,k,lastDart)));
}

typedef struct {
  Theorem darts,colors;
} TerminalPrefix;

/* Eliminate the known nonempty prefixes on both lists. The remaining
 * default is the last prefix dart and its color, including an empty tail. */
static TerminalPrefix prefix_terminal(const BoundaryTrace *v,const Symbol *heads,const Symbol *tails,
    unsigned count,Symbol k){
  Symbol g=v->g,zero=boolean.False;
  Theorem d=truth(g,eq_reflexive(last(v,cons(v,heads[0],tails[0]),zero)));
  Theorem c=truth(g,eq_reflexive(last(v,colors(v,cons(v,heads[0],tails[0]),k),zero)));
  Symbol fallback=zero,colorFallback=zero;
  for(unsigned i=0;i<count;++i){
    Symbol h=heads[i],t=tails[i],entry=color(v,k,h),ct=colors(v,t,k);
    Theorem split=list_fact(v,"list-last-or-cons",pair(h,t),fallback,g);
    d=chain(d,split);
    Theorem cast=fol_object_congruence(color_cons(v,h,t,k,g),last(v,context.Bvar0,ctx_lift(colorFallback)));
    Theorem colored=list_fact(v,"list-last-or-cons",pair(entry,ct),colorFallback,g);
    c=chain(chain(c,cast),colored);
    fallback=h;
    colorFallback=entry;
  }
  return (TerminalPrefix){.darts=d,.colors=c};
}

static Theorem incoming_prefix(const BoundaryTrace *v,Symbol head,Symbol tail,Symbol k,Symbol previous){
  Symbol g=v->g,a=color(v,k,head),t=colors(v,tail,k);
  Theorem split=color_cons(v,head,tail,k,g);
  Theorem want=fol_object_congruence(split,from(v,context.Bvar0,ctx_lift(previous)));
  return chain(want,fact(v,"color-incoming-from-cons",pair(a,t),previous,g));
}

static Theorem enter_word(const BoundaryTrace *v,Symbol w,Symbol k,Theorem replace){
  Symbol data=colors(v,w,k),g=v->g;
  Theorem normal=exact(g,opened(v->trace,data,data));
  return chain(normal,fol_object_congruence(replace,from(v,ctx_lift(data),context.Bvar0)));
}

static Theorem map_is_list(const BoundaryTrace *v,Symbol w,Symbol k,Theorem shape){
  Symbol typed=require_is_color_word(v->s),value=colors(v,w,k);
  return logic_and_left(fol_rewrite(logic_and_left(shape),opened(typed,value,value)));
}

static Theorem cons_tail_inclusion(const BoundaryTrace *v,Symbol h,Symbol t,Theorem in,Symbol x){
  Symbol g=get_thm(in)->x,C=cons(v,h,t),a=set_singleton(h),b=image(v,t);
  Theorem typed=list_fact(v,"list-cons-valid",h,t,g);
  Theorem normal=apply(list_fact(v,"to-list-identity",C,Y,g),typed);
  Theorem left=fol_object_congruence(normal,unary(v->range,context.Bvar0));
  FolFold raw;fol_unfold_begin(&raw,v->range);
  Theorem equality=chain(left,exact(g,list_cons_image(v->s,h,t)));
  equality=fol_align_conclusion(equality,eq_value(image(v,C),set_union2(a,b)));
  fol_fold_end(&raw);
  Theorem either=logic_or_intro(in,set_in(x,a),true);
  Theorem member=fol_rewrite_reverse(either,set_union2_membership(x,a,b));
  return set_move(x,member,logic_eq_symmetry(equality));
}

typedef struct {
  const BoundaryTrace *v;
  Symbol w,word[2];
  Theorem length,normalLength,rangeToRing;
  bool fixed;
} WordAgreement;

static Theorem agreement_index(Symbol i,Symbol g,void *data){
  WordAgreement *a=data;
  const BoundaryTrace *v=a->v;
  Symbol w=a->w,norm=unary(v->list,w),x=at(v,norm,i);
  Theorem index=logic_extract(g,set_in(i,length(v,a->word[0])));
  Theorem toWord=set_move(i,index,a->length);
  Theorem toNorm=set_move(i,toWord,logic_eq_symmetry(a->normalLength));
  Theorem typed=list_fact(v,"to-list-valid",w,Y,g);
  Theorem live=list_index_range(v->s,norm,i,typed,toNorm);
  if(!a->fixed){
    Symbol fWord=cons(v,v->fz,v->inner);
    live=cons_tail_inclusion(v,v->fz,v->inner,live,x);
    live=cons_tail_inclusion(v,v->extra,fWord,live,x);
    live=set_move(x,live,a->rangeToRing);
  }else live=set_move(x,live,a->rangeToRing);
  Theorem hIn=in_subset(x,image(v,v->ring),v->d[1],v->cover,live);
  Theorem agree=apply(fol_all_eliminate(logic_weaken(g,v->agreement),x),hIn);
  Theorem read[2];
  for(unsigned j=0;j<2;++j)read[j]=apply(fact(v,"boundary-color-value",pair(w,v->k[j]),i,g),toNorm);
  return chain(chain(read[0],agree),logic_eq_symmetry(read[1]));
}

static Theorem mapped_agreement(const BoundaryTrace *v,bool fixed){
  Symbol w=fixed?v->tail:v->inner,g=v->g;
  WordAgreement a={.v=v,.w=w,.word={colors(v,w,v->k[0]),colors(v,w,v->k[1])},.fixed=fixed};
  Theorem first=fact(v,"boundary-color-word",w,v->k[0],g),second=fact(v,"boundary-color-word",w,v->k[1],g);
  a.length=logic_and_right(first);
  a.normalLength=list_fact(v,"list-length-normalized",w,Y,g);
  a.rangeToRing=fol_object_congruence(logic_eq_symmetry(logic_and_left(v->links)),image(v,context.Bvar0));
  Theorem size=chain(a.length,logic_eq_symmetry(logic_and_right(second)));
  return list_extensionality(v->s,a.word[0],a.word[1],map_is_list(v,w,v->k[0],first),
    map_is_list(v,w,v->k[1],second),size,agreement_index,&a);
}

static Theorem original_last_member(const BoundaryTrace *v,Theorem nonempty,Theorem cover){
  Symbol g=v->g,w=v->old,z=boolean.False,x=last(v,w,z);
  Theorem there=apply(list_fact(v,"list-last-or-member",w,z,g),nonempty);
  return in_subset(x,image(v,w),v->d[0],cover,there);
}

static Theorem old_word_nonempty(const BoundaryTrace *v){
  Symbol g=v->g,n=length(v,v->inner),z=boolean.False;
  Theorem lengthEq=list_equation(v->s,"list-cons-length",v->z,v->inner);
  Theorem bound=kernel_chain(proof_congruence(sets.In,proof_refl(z),lengthEq),four_color_zero_successor_member(v->s,n));
  return set_member_nonempty(length(v,v->old),z,truth(g,proof_symm(bound)));
}

static Theorem original_terminal_color(const BoundaryTrace *v){
  Symbol g=v->g,zero=boolean.False,x=last(v,v->old,zero),k=v->k[0];
  Theorem path=rewrite(v->perimeter,fact(v,"map-node-perimeter-cycle",v->m,v->old,g));
  Symbol body=four_color_node_link_body(v->s,v->m);
  Theorem closed=rewrite(logic_and_right(logic_and_right(path)),list_fact(v,"list-cycle-path",v->old,body,g));
  Theorem bound=old_word_nonempty(v),atEnd=apply(logic_and_right(closed),bound);
  Symbol j=at(v,unary(v->list,v->old),zero),data=pair(x,j);
  Theorem move=kernel_chain(ite_round_definition(ctx_let(data,body)),fol_evaluate(data,body));
  atEnd=fol_align_conclusion(fol_rewrite(atEnd,move),eq_value(at(v,v->n,x),j));
  Theorem actualHead=apply(list_fact(v,"to-list-identity",v->old,Y,g),list_fact(v,"list-cons-valid",v->z,v->inner,g));
  actualHead=fol_object_congruence(actualHead,at(v,context.Bvar0,ctx_lift(zero)));
  actualHead=chain(actualHead,exact(g,list_equation(v->s,"list-cons-head",v->z,v->inner)));
  atEnd=chain(atEnd,actualHead);
  Theorem xIn=original_last_member(v,bound,logic_and_left(path));
  Theorem flags=apply(fact(v,"map-coloring-node",v->m,k,g),v->valid);
  Theorem atX=apply(fol_all_eliminate(rewrite(v->oldColoring,flags),x),xIn);
  Symbol bodyColor=color(v,ctx_lift(k),at(v,ctx_lift(v->e),context.Bvar0));
  Theorem eq=fol_object_congruence(atEnd,bodyColor);
  return chain(logic_eq_symmetry(logic_and_left(atX)),eq);
}

static Theorem fixed_trace(const BoundaryTrace *v){
  Symbol g=v->g,z=v->z,n=v->nz,e=v->ez,w=v->tail,k=v->k[0],j=v->k[1];
  Symbol Z=color(v,k,z),N=color(v,k,n),E=color(v,k,e),d=delta(v,Z,E),cw=colors(v,w,k);
  Symbol heads[]={z,n},tails[]={v->inner,w};
  TerminalPrefix pref=prefix_terminal(v,heads,tails,2,k);
  Theorem nIsE=color_move(v,k,logic_and_left(logic_and_right(v->links)));
  Theorem termC=original_terminal_color(v);
  Theorem oldLast=chain(pref.colors,color_last(v,w,k,n));
  oldLast=chain(oldLast,color_move(v,k,logic_eq_symmetry(pref.darts)));
  Theorem before=chain(oldLast,termC);
  Theorem top=chain(enter_word(v,v->old,k,before),incoming_prefix(v,z,v->inner,k,E));
  Symbol first=delta(v,E,Z),second=delta(v,Z,N);
  Theorem prefix=incoming_prefix(v,n,w,k,Z);
  top=chain(top,fol_object_congruence(prefix,cons(v,ctx_lift(first),context.Bvar0)));
  Theorem flip=exact(g,proof_template_instantiate(four_color_xor_commutative(v->s),E,Z));
  Theorem diff=fol_object_congruence(nIsE,delta(v,ctx_lift(Z),context.Bvar0));
  Theorem defaultEq=chain(nIsE,logic_eq_symmetry(chain(color_last(v,w,k,n),
    chain(color_move(v,k,logic_eq_symmetry(pref.darts)),termC))));
  Theorem rest=fol_object_congruence(defaultEq,from(v,ctx_lift(cw),context.Bvar0));
  rest=chain(rest,fact(v,"color-incoming-from-last",cw,N,g));
  Theorem wEq=mapped_agreement(v,true);
  wEq=chain(wEq,fol_object_congruence(logic_eq_symmetry(logic_and_left(v->links)),colors(v,context.Bvar0,ctx_lift(j))));
  rest=chain(rest,fol_object_congruence(wEq,unary(v->trace,context.Bvar0)));
  Theorem two=change_arguments(v->cons,diff,rest);
  top=chain(top,fol_align_conclusion(change_arguments(v->cons,flip,two),
    eq_value(cons(v,first,cons(v,second,from(v,cw,N))),cons(v,d,cons(v,d,unary(v->trace,colors(v,v->ring,j)))))));
  return top;
}

static Theorem equal_last_darts(const BoundaryTrace *v,TerminalPrefix old,TerminalPrefix reduced){
  Symbol z=boolean.False;
  Theorem move=fol_object_congruence(logic_and_left(v->links),last(v,context.Bvar0,ctx_lift(z)));
  return chain(chain(move,reduced.darts),logic_eq_symmetry(old.darts));
}

static Theorem xor_adjacent(const BoundaryTrace *v,Symbol x,Symbol a,Symbol b,Symbol c){
  DefinitionState *s=v->s;
  Symbol g=v->g,j=v->k[1],d=delta(v,b,c);
  Theorem assoc=exact(g,proof_template_instantiate(four_color_xor_associative(s),pair(a,b),d));
  Theorem cancel=exact(g,proof_template_instantiate(four_color_xor_cancel(s),b,c));
  Theorem typed=truth(g,four_color_member(s,at(v,j,x)));
  Theorem normal=compose(typed,four_color_normalization_identity(v->clamp,c));
  Theorem inside=fol_object_congruence(chain(cancel,normal),delta(v,ctx_lift(a),context.Bvar0));
  return chain(assoc,inside);
}

static Theorem external_reduced_trace(const BoundaryTrace *v){
  Symbol k=v->k[1],g=v->g,zero=boolean.False,f=v->fz,extra=v->extra;
  Symbol a=color(v,k,last(v,v->ring,zero)),b=color(v,k,extra),word=colors(v,v->ring,k),x=context.Bvar0;
  Symbol inner=cons(v,f,v->inner);
  Theorem cyclic=logic_eq_symmetry(fact(v,"color-incoming-from-last",word,color(v,k,zero),g));
  Theorem terminal=fol_object_congruence(color_last(v,v->ring,k,zero),from(v,ctx_lift(word),x));
  Theorem shape=fol_object_congruence(logic_and_left(v->links),colors(v,x,ctx_lift(k)));
  Theorem move=fol_object_congruence(shape,from(v,x,ctx_lift(a)));
  Theorem first=incoming_prefix(v,extra,inner,k,a),second=incoming_prefix(v,f,v->inner,k,b);
  Theorem rest=fol_object_congruence(second,cons(v,ctx_lift(delta(v,a,b)),x));
  return chain(chain(chain(chain(cyclic,terminal),move),first),rest);
}

static Theorem external_trace(const BoundaryTrace *v){
  Symbol z=v->z,K=v->k[1],k=v->k[0],f=v->fz,s=v->extra,zero=boolean.False;
  Symbol fWord=cons(v,f,v->inner),a0=last(v,v->ring,zero);
  Symbol a=color(v,K,a0),b=color(v,K,s),c=color(v,K,f),oldZ=color(v,k,z);
  Symbol d0=delta(v,a,b),d1=delta(v,b,c);
  Symbol oldHeads[]={z,v->nz},oldTails[]={v->inner,v->tail};
  Symbol newHeads[]={s,f,v->nz},newTails[]={fWord,v->inner,v->tail};
  TerminalPrefix oldPref=prefix_terminal(v,oldHeads,oldTails,2,k);
  TerminalPrefix newPref=prefix_terminal(v,newHeads,newTails,3,K);
  Theorem ends=equal_last_darts(v,oldPref,newPref);
  Theorem terminal=logic_and_left(logic_and_right(logic_and_right(v->links)));
  Theorem lastIn=logic_and_left(terminal);
  Theorem lAgree=apply(fol_all_eliminate(v->agreement,a0),lastIn);
  Theorem oldLast=chain(oldPref.colors,color_last(v,v->tail,k,v->nz));
  oldLast=chain(oldLast,color_move(v,k,logic_eq_symmetry(oldPref.darts)));
  Theorem oldToNew=chain(oldLast,color_move(v,k,logic_eq_symmetry(ends)));
  oldToNew=chain(oldToNew,lAgree);
  Theorem newTrace=external_reduced_trace(v);

  Theorem zTyped=logic_and_right(logic_and_left(v->geometry));
  Theorem atZ=compose(v->valid,four_color_normalization_identity(require_to_finite_map(v->s),v->m));
  Theorem D=four_color_raw_map_field(v->s,require_map_darts(v->s),v->m,p0(v->m),atZ);
  Theorem zIn=set_move(z,zTyped,logic_eq_symmetry(D));
  Symbol coloringOp=require_map_coloring(v->s);
  Theorem face=fol_rewrite(v->oldColoring,opened(coloringOp,v->m,k));
  Theorem faceColors=logic_and_left(apply(fol_all_eliminate(face,z),zIn));
  Theorem fIn=logic_and_left(logic_and_left(logic_and_right(v->links)));
  Theorem fAgree=apply(fol_all_eliminate(v->agreement,f),fIn);
  Theorem zColor=chain(logic_eq_symmetry(faceColors),fAgree);
  Theorem oldTrace=chain(enter_word(v,v->old,k,oldToNew),incoming_prefix(v,z,v->inner,k,a));
  Theorem first=fol_object_congruence(zColor,delta(v,ctx_lift(a),context.Bvar0));
  first=chain(first,logic_eq_symmetry(xor_adjacent(v,f,a,b,c)));
  Theorem inner=mapped_agreement(v,false);
  Theorem rest=change_arguments(v->from,inner,zColor);
  Theorem oldResult=chain(oldTrace,fol_align_conclusion(change_arguments(v->cons,first,rest),
    eq_value(cons(v,delta(v,a,oldZ),from(v,colors(v,v->inner,k),oldZ)),
      cons(v,delta(v,d0,d1),from(v,colors(v,v->inner,K),c)))));
  return bool_implications_conjoin(newTrace,oldResult);
}

static BoundaryTrace trace_input(DefinitionState *s,Theorem input,bool fixed,bool prefix){
  Symbol M=p0(X),z=p1(X),h=term(require_map_paired_walkup(s),M,z),d=require_map_darts(s),g=get_thm(input)->x;
  Symbol atOp=require_graph_apply(s),tail=p0(Y),n=unary(require_map_node(s),M),e=unary(require_map_edge(s),M);
  BoundaryTrace v={.s=s,.g=g,.m=M,.d={unary(d,M),unary(d,h)},.at=atOp,.clamp=require_to_four_color(s),
    .n=n,.e=e,.z=z,.tail=tail,.k={p0(p1(Y)),p1(p1(Y))},.list=require_to_list(s),.len=require_list_length(s),
    .cons=require_list_cons(s),.map=require_list_map(s),.last=require_list_last_or(s),.from=require_color_incoming_from(s),
    .trace=require_color_incoming_trace(s),.colors=four_color_patch_require(s,PATCH_BOUNDARY_COLORS),
    .xor=require_four_color_xor(s),.range=require_function_image(s)};
  v.ez=at(&v,e,z);v.nz=at(&v,n,z);v.extra=at(&v,n,v.ez);v.fz=at(&v,unary(require_map_face(s),M),z);
  v.inner=cons(&v,v.nz,tail);v.old=cons(&v,z,v.inner);v.ring=term(require_map_paired_perimeter(s),X,tail);
  v.boundary=prefix?input:logic_and_left(input);
  v.geometry=logic_and_left(v.boundary);v.selection=logic_and_right(v.boundary);
  v.links=apply(fact(&v,fixed?"map-paired-perimeter-fixed-links":"map-paired-perimeter-external-links",X,tail,g),v.boundary);
  if(prefix){v.k[1]=p1(Y);return v;}
  v.oldColoring=logic_and_left(logic_and_right(input));v.agreement=logic_and_right(logic_and_right(input));
  Theorem original=logic_and_left(v.geometry);
  v.valid=logic_and_left(logic_and_left(original));
  Theorem properties=logic_and_right(logic_and_right(v.geometry));
  v.perimeter=logic_and_left(logic_and_right(properties));
  Symbol fFixed=eq_value(v.fz,z),outside=unary(boolean.Not,set_in(v.fz,image(&v,v.old)));
  Theorem choose=logic_or_intro(v.selection,fixed?outside:fFixed,!fixed);
  Theorem vertices=apply(fact(&v,"map-paired-perimeter-vertices",X,tail,g),bool_implications_conjoin(v.geometry,choose));
  v.cover=logic_and_left(logic_and_right(vertices));
  return v;
}

Theorem four_color_paired_trace(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool fixed=!strcmp(name,"map-paired-trace-fixed");
  bool prefix=!strcmp(name,"map-paired-trace-external-prefix");
  theory_require(fixed||prefix||!strcmp(name,"map-paired-trace-external"),"unknown paired trace law");
  const char *deps[]={"boundary-color-word","boundary-color-value","map-paired-perimeter-vertices","color-incoming-from-cons"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  (void)four_color_finitary_fact(s,fixed?"map-paired-perimeter-fixed-links":"map-paired-perimeter-external-links",X,Y);
  (void)four_color_finitary_fact(s,"color-incoming-from-last",X,Y);
  if(fixed){
    const char *facts[]={"map-coloring-node","map-node-perimeter-cycle"};
    for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
    (void)four_color_zero_successor_member(s,X);
    (void)list_truth(s,"list-cycle-path",X,Y);
  }else if(!prefix){
    (void)four_color_xor_associative(s);
    (void)four_color_xor_cancel(s);
    (void)four_color_member(s,X);
  }
  (void)four_color_xor_commutative(s);
  const char *listLaws[]={"list-map-cons","list-last-or-map","list-last-or-cons","list-length-normalized",
    "list-length-valid","to-list-valid","list-last-or-member","list-cons-length","list-cons-head","to-list-identity","list-cons-valid"};
  for(unsigned i=0;i<sizeof(listLaws)/sizeof(*listLaws);++i)(void)list_truth(s,listLaws[i],X,Y);
  (void)list_cons_image(s,X,Y);
  FolOperator ops[]={{require_map_paired_perimeter(s),0,2},{require_map_paired_walkup(s),0,2},
    {require_map_darts(s),0,1},{require_map_node(s),0,1},{require_map_edge(s),0,1},{require_map_face(s),0,1},
    {require_graph_apply(s),0,2},{require_to_four_color(s),0,1},{require_four_color_xor(s),0,2},
    {require_list_map(s),2,2},{require_list_cycle(s),2,2},{require_list_last_or(s),0,2},
    {require_to_list(s),0,1},{require_list_length(s),0,1},{require_list_cons(s),0,2},{require_is_list(s),0,1},
    {four_color_patch_require(s,PATCH_BOUNDARY_COLORS),0,2},{require_color_incoming_trace(s),0,1},
    {require_color_incoming_from(s),0,2},{require_function_image(s),0,1},{require_map_coloring(s),0,2},
    {require_is_finite_map(s),0,1},{require_is_color_word(s),0,1},{require_map_node_perimeter(s),0,2},
    {require_map_quasicubic(s),0,2},{require_to_finite_map(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  BoundaryTrace v=trace_input(s,logic_assume(law.x),fixed,prefix);
  Theorem result=prefix?external_reduced_trace(&v):fixed?fixed_trace(&v):external_trace(&v);
  result=fol_align_conclusion(result,law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
