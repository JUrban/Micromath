#include "walkup-proof.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/walkup.h"
#include "definitions/functions.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"
#include <string.h>

enum { EDGE, NODE, FACE };
static const char *const validity[]={"map-walkup-e-valid","map-walkup-n-valid","map-walkup-f-valid"};
static const char *const planarity[]={"map-walkup-e-planar","map-walkup-n-planar","map-walkup-f-planar"};
static const char *const dart_count[]={"map-walkup-e-dart-count","map-walkup-n-dart-count","map-walkup-f-dart-count"};
static const char *const point_values[]={"map-walkup-e-normalized-values","map-walkup-n-normalized-values","map-walkup-f-normalized-values"};
static const char *const clink_paths[]={"map-walkup-e-clink-path","map-walkup-n-clink-path","map-walkup-f-clink-path"};

typedef struct {
  DefinitionState *s;
  Symbol map,area,size,g,at,darts,count,cons,length,list,rawList,range,last,ordered,clink,path,moebius,jordan,below,validOp,planarOp;
  Symbol fields[3],walk[3],drop,inverse;
  Theorem valid,planar,smaller,rawArea;
} Separation;

typedef struct {
  const Separation *v;
  Symbol root,tail,word,range,tailRange;
  Theorem typed,cover,inj,path;
} PathWord;

typedef struct {
  PathWord word;
  Symbol last,previous,next;
  Theorem order,rootIn,lastIn,previousIn,nextIn,nodeTerminal;
} Moebius;

typedef struct {
  const Separation *v;
  Symbol g,dart,map,area,clipped,field[3];
  unsigned kind;
  Theorem base,valid,planar,areaShape,smaller;
} CutPath;

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Symbol neg(Symbol a){return unary(boolean.Not,a);}
static Symbol neq(Symbol a,Symbol b){return neg(eq_value(a,b));}
static Symbol either(Symbol a,Symbol b){return term(boolean.Or,a,b);}
static Theorem truth(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(t));}
static Theorem exact(Symbol g,Theorem t){return truth(g,eq_introduce(t));}

static Theorem kernel_chain(Theorem a,Theorem b){
  if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}

static Theorem apply(Theorem law,Theorem input){
  return logic_apply(law,fol_align_conclusion(input,view(get_thm(law)->y,boolean.Impl).x));
}

static Theorem compose(Theorem input,Theorem law){
  return bool_implication_transitive(fol_align_conclusion(input,get_thm(law)->x),law);
}

static Theorem chain(Theorem a,Theorem b){
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(x.y,y.y)));
}

static Theorem rewrite(Theorem input,Theorem eq){
  return logic_eq_rewrite(fol_align_conclusion(input,view(get_thm(eq)->y,equality_axioms.Eq).x),eq);
}

static Theorem contradict(Theorem on,Theorem off,Symbol goal){
  return logic_contradiction(on,fol_align_conclusion(off,neg(get_thm(on)->y)),goal);
}

static Theorem deny(Symbol test,Theorem request){
  return fol_rewrite(request,boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem reject(Symbol test,Theorem falseCase){return deny(test,logic_curry(falseCase));}

static Theorem cases(Symbol g,Symbol test,Theorem left,Theorem right){
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),left,right);
}

static Theorem sym_neq(Symbol a,Symbol b,Theorem ne){
  return fol_rewrite(ne,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(a,b)));
}

static Theorem fact(const Separation *v,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,four_color_finitary_fact(v->s,name,a,b));
}

static Theorem list_fact(const Separation *v,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,list_truth(v->s,name,a,b));
}

static Theorem set_fact(const Separation *v,const char *name,Symbol a,Symbol b,Symbol g){
  const SetTheoryChallenge *c=set_theory_challenge(name);
  Theorem raw=proof_equation(require_set_theory_theorem(v->s,c)),d=opened(require_set_theory_challenge(v->s,c),X,Y);
  return truth(g,proof_template_instantiate(kernel_chain(raw,d),a,b));
}

static Symbol at(const Separation *v,Symbol graph,Symbol x){return term(v->at,graph,x);}
static Symbol step(const Separation *v,unsigned op,Symbol x){return at(v,v->fields[op],x);}
static Symbol cons(const Separation *v,Symbol x,Symbol w){return term(v->cons,x,w);}
static Symbol normal(const Separation *v,Symbol w){return unary(v->list,w);}
static Symbol length(const Separation *v,Symbol w){return unary(v->length,w);}
static Symbol image(const Separation *v,Symbol w){return unary(v->range,normal(v,w));}
static Symbol last(const Separation *v,Symbol w,Symbol d){return term(v->last,w,d);}

static Theorem set_move(Symbol x,Theorem in,Theorem equal){
  Symbol g=get_thm(in)->x;
  return rewrite(in,fol_object_congruence(logic_weaken(g,equal),set_in(ctx_lift(x),context.Bvar0)));
}

static Theorem point_move(Symbol s,Theorem in,Theorem equal){
  Symbol g=get_thm(in)->x;
  return rewrite(in,fol_object_congruence(logic_weaken(g,equal),set_in(context.Bvar0,ctx_lift(s))));
}

static Theorem member_subset(Symbol x,Symbol a,Symbol b,Theorem subset,Theorem member){
  Symbol g=get_thm(member)->x;
  return apply(apply(truth(g,set_subset_eliminate(x,a,b)),logic_weaken(g,subset)),member);
}

static Theorem different_outside(Symbol a,Symbol b,Symbol range,Theorem inside,Theorem absent){
  Symbol g=get_thm(inside)->x,test=eq_value(a,b),h=both(g,test);
  Theorem same=logic_and_right(logic_assume(h));
  Theorem member=point_move(range,logic_weaken(h,inside),same);
  return reject(test,contradict(member,logic_weaken(h,absent),boolean.False));
}

static Theorem cons_image(const Separation *v,Symbol x,Symbol w,Symbol g){
  Symbol q=cons(v,x,w),desired=set_union2(set_singleton(x),image(v,w));
  Theorem valid=list_fact(v,"list-cons-valid",x,w,g);
  Theorem eq=apply(list_fact(v,"to-list-identity",q,Y,g),valid);
  Theorem normal=fol_object_congruence(eq,unary(v->range,context.Bvar0));
  Theorem shape=exact(g,list_cons_image(v->s,x,w));
  FolFold raw;
  fol_unfold_begin(&raw,v->range);
  Theorem out=fol_align_conclusion(chain(normal,shape),eq_value(image(v,q),desired));
  fol_fold_end(&raw);
  return out;
}

static Theorem cons_range_head(const Separation *v,Symbol h,Symbol t,Symbol g){
  Symbol a=set_singleton(h),b=image(v,t);
  Theorem own=fol_rewrite_reverse(truth(g,eq_reflexive(h)),set_singleton_membership(h,h));
  own=fol_rewrite_reverse(logic_or_intro(own,set_in(h,b),false),set_union2_membership(h,a,b));
  return set_move(h,own,logic_eq_symmetry(cons_image(v,h,t,g)));
}

static Theorem cons_tail_bound(const Separation *v,Symbol h,Symbol t,Symbol g){
  Symbol a=set_singleton(h),b=image(v,t),c=image(v,cons(v,h,t));
  Theorem subset=truth(g,set_union_inclusion(a,b,true));
  Theorem eq=logic_eq_symmetry(cons_image(v,h,t,g));
  return fol_align_conclusion(rewrite(subset,fol_object_congruence(eq,set_subset(ctx_lift(b),context.Bvar0))),set_subset(b,c));
}

static Theorem subset_transitive(Symbol a,Symbol b,Symbol c,Theorem first,Theorem second){
  Symbol g=get_thm(first)->x;
  return apply(truth(g,set_subset_transitive(a,b,c)),bool_implications_conjoin(first,logic_weaken(g,second)));
}

static Theorem word_member(const PathWord *w,Symbol x,Theorem member){
  return member_subset(x,w->range,w->v->area,w->cover,member);
}

static Theorem tail_member(const PathWord *w,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem subset=cons_tail_bound(w->v,w->root,w->tail,g);
  return member_subset(x,w->tailRange,w->range,subset,member);
}

static Theorem list_cons_nonempty(const Separation *v,Symbol x,Symbol w,Symbol g){
  Symbol q=cons(v,x,w),zero=boolean.False,n=length(v,w);
  Theorem eq=list_equation(v->s,"list-cons-length",x,w);
  Theorem member=kernel_chain(proof_congruence(sets.In,proof_refl(zero),eq),four_color_zero_successor_member(v->s,n));
  return set_member_nonempty(length(v,q),zero,truth(g,proof_symm(member)));
}

static Theorem list_terminal_member(const PathWord *w,Symbol g){
  const Separation *v=w->v;
  Symbol z=boolean.False,y=last(v,w->tail,w->root);
  Theorem active=list_cons_nonempty(v,w->root,w->tail,g);
  Theorem old=apply(list_fact(v,"list-last-or-member",w->word,z,g),active);
  Theorem same=list_fact(v,"list-last-or-cons",pair(w->root,w->tail),z,g);
  return fol_align_conclusion(point_move(w->range,old,same),set_in(y,w->range));
}

static PathWord path_word(const Separation *v,Symbol x,Symbol p,Theorem typed,Theorem cover,Theorem inj,Theorem path){
  Symbol word=cons(v,x,p);
  return (PathWord){.v=v,.root=x,.tail=p,.word=word,.range=image(v,word),.tailRange=image(v,p),
    .typed=typed,.cover=cover,.inj=inj,.path=path};
}

static Theorem map_product(const Separation *v,Symbol map,Symbol x,Theorem valid,Theorem member,unsigned field){
  Symbol g=get_thm(member)->x;
  Theorem out=apply(fact(v,"map-rotation-products",map,x,g),bool_implications_conjoin(logic_weaken(g,valid),member));
  if(field==EDGE)return logic_and_left(out);
  return field==NODE?logic_and_left(logic_and_right(out)):logic_and_right(logic_and_right(out));
}

static Theorem path_inverse(const Separation *v,Symbol map,Symbol x,Theorem valid,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem law=fact(v,"map-node-inverse-normalized",map,x,g);
  return apply(law,bool_implications_conjoin(logic_weaken(g,valid),member));
}

static Theorem ordered_members(const Separation *v,Symbol w,Symbol a,Symbol b,Theorem order){
  Symbol g=get_thm(order)->x;
  return apply(list_fact(v,"list-ordered-members",w,pair(a,b),g),order);
}

static Moebius read_moebius(const Separation *v,Symbol args,Theorem path){
  Symbol x=p0(args),p=p1(args);
  Symbol g=get_thm(path)->x,head=x,terminal=last(v,p,x),a=at(v,unary(v->inverse,v->fields[NODE]),terminal),b=step(v,NODE,x);
  Theorem row=fol_rewrite(path,opened(v->moebius,v->map,args));
  Theorem rest=logic_and_right(row),other=logic_and_right(rest),tail=logic_and_right(other);
  Moebius o={.word=path_word(v,x,p,logic_and_left(row),logic_and_left(rest),logic_and_left(other),logic_and_left(tail)),
    .last=terminal,.previous=a,.next=b,.order=logic_and_right(tail)};
  o.rootIn=word_member(&o.word,head,cons_range_head(v,x,p,g));
  o.lastIn=word_member(&o.word,terminal,list_terminal_member(&o.word,g));
  Theorem members=ordered_members(v,p,a,b,o.order);
  o.previousIn=word_member(&o.word,a,tail_member(&o.word,a,logic_and_left(members)));
  o.nextIn=word_member(&o.word,b,tail_member(&o.word,b,logic_and_right(members)));
  Theorem inverse=path_inverse(v,v->map,terminal,v->valid,o.lastIn);
  Theorem move=fol_object_congruence(inverse,at(v,ctx_lift(v->fields[NODE]),context.Bvar0));
  o.nodeTerminal=chain(move,map_product(v,v->map,terminal,v->valid,o.lastIn,EDGE));
  return o;
}

static Theorem cut_member_eq(const CutPath *c,Symbol x){
  const Separation *v=c->v;
  Theorem t=four_color_finitary_fact(v->s,"delete-dart-carrier-member",pair(v->area,pair(boolean.False,c->dart)),x);
  ThmBody eq=view(get_thm(t)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(t,equality_axioms.Eq,eq.x,eq.y));
}

static Theorem kept(const CutPath *c,Symbol x,Theorem member,Theorem noCut){
  return fol_rewrite_reverse(bool_implications_conjoin(member,noCut),cut_member_eq(c,x));
}

static Theorem survivor(const CutPath *c,Symbol x,Theorem member){return set_move(x,member,logic_eq_symmetry(c->areaShape));}

static Theorem successor_member(const Separation *v,Symbol n,Theorem sizeEq){
  Symbol g=get_thm(sizeEq)->x,law=unary(require_successor(v->s),n);
  Theorem ref=truth(g,eq_reflexive(n));
  Theorem k=set_fact(v,"successor-membership",n,n,g);
  k=fol_align_conclusion(k,eq_value(set_in(n,law),either(set_in(n,n),eq_value(n,n))));
  Theorem in=rewrite(logic_or_intro(ref,set_in(n,n),true),logic_eq_symmetry(k));
  return set_move(n,in,sizeEq);
}

static CutPath open_cut(const Separation *v,unsigned kind,Symbol dart,Theorem member){
  Symbol g=get_thm(member)->x,map=term(v->walk[kind],v->map,dart),newD=unary(v->darts,map);
  CutPath c={.v=v,.g=g,.dart=dart,.map=map,.area=newD,.clipped=term(v->drop,v->area,dart),.kind=kind,
    .base=bool_implications_conjoin(logic_weaken(g,v->valid),member),
    .field={unary(require_map_edge(v->s),map),unary(require_map_node(v->s),map),unary(require_map_face(v->s),map)}};
  Theorem raw= set_move(dart,member,v->rawArea);
  Theorem base=bool_implications_conjoin(logic_weaken(g,v->valid),raw);
  Theorem result=apply(fact(v,validity[kind],v->map,dart,g),base);
  c.valid=logic_and_left(result);
  Theorem dEq=fol_object_congruence(logic_eq_symmetry(logic_weaken(g,v->rawArea)),term(v->drop,context.Bvar0,ctx_lift(dart)));
  c.areaShape=chain(logic_and_left(logic_and_right(result)),dEq);
  Theorem p=bool_implications_conjoin(logic_weaken(g,v->valid),logic_weaken(g,v->planar));
  c.planar=apply(fact(v,planarity[kind],v->map,dart,g),bool_implications_conjoin(p,raw));
  Theorem count=apply(fact(v,dart_count[kind],v->map,dart,g),base);
  c.smaller=successor_member(v,unary(v->count,c.area),count);
  return c;
}

static Theorem cut_value(const CutPath *c,Symbol x,Theorem live,unsigned field){
  const Separation *v=c->v;
  Symbol g=get_thm(live)->x;
  Theorem law=fact(v,point_values[c->kind],pair(v->map,c->dart),x,g);
  Theorem all=apply(law,bool_implications_conjoin(logic_weaken(g,c->base),live));
  if(field==EDGE)return logic_and_left(all);
  return field==NODE?logic_and_left(logic_and_right(all)):logic_and_right(logic_and_right(all));
}

static Theorem skip_value(const CutPath *c,unsigned field,Symbol x,Theorem live,Theorem test,bool hit){
  const Separation *v=c->v;
  Symbol old=step(v,field,x),removed=step(v,field,c->dart);
  Theorem pick=four_color_walkup_choose(eq_value(old,c->dart),removed,old,hit,test);
  return chain(cut_value(c,x,live,field),pick);
}

static Theorem skip_link_to(const CutPath *c,unsigned field,Symbol x,Theorem live,Theorem equal,Theorem noCut){
  Theorem move=fol_object_congruence(logic_eq_symmetry(equal),neq(context.Bvar0,ctx_lift(c->dart)));
  Theorem test=rewrite(noCut,move);
  return chain(skip_value(c,field,x,live,test,false),equal);
}

static Theorem cut_path(const CutPath *c,const PathWord *word,Theorem off,Theorem noException){
  const Separation *v=c->v;
  Symbol g=get_thm(off)->x;
  Theorem data=bool_implications_conjoin(logic_weaken(g,word->cover),bool_implications_conjoin(off,logic_weaken(g,word->path)));
  if(c->kind!=EDGE)data=bool_implications_conjoin(data,noException);
  Theorem law=fact(v,clink_paths[c->kind],v->map,pair(c->dart,pair(word->root,word->tail)),g);
  return apply(law,bool_implications_conjoin(logic_weaken(g,c->base),data));
}

static Theorem retain_cover(const CutPath *c,const PathWord *word,Theorem off){
  Symbol g=get_thm(off)->x,x=set_subset_witness(word->range,c->area),local=both(g,set_in(x,word->range));
  Theorem in=logic_and_right(logic_assume(local));
  Theorem old=word_member(word,x,in),noCut=different_outside(x,c->dart,word->range,in,logic_weaken(local,off));
  return set_subset_intro(word->range,c->area,logic_curry(survivor(c,x,kept(c,x,old,noCut))));
}

/* All seven shortening cases use the same finite map and forbidden path entry
 * point. nodeTerminal identifies the last dart's predecessor on the reduced carrier. */
static Theorem shorter_forbidden(const CutPath *c,const PathWord *word,Symbol t,Symbol n,Theorem cover,
    Theorem path,Theorem order,Theorem nodeTerminal,Theorem nodeRoot,Symbol goal){
  const Separation *v=c->v;
  Symbol g=get_thm(path)->x,l=last(v,word->tail,word->root),pathArgs=pair(word->root,word->tail);
  Theorem nodes=ordered_members(v,word->tail,t,n,order);
  Theorem tail=tail_member(word,t,logic_and_left(nodes));
  Theorem tIn=member_subset(t,word->range,c->area,cover,tail);
  Theorem lIn=member_subset(l,word->range,c->area,cover,list_terminal_member(word,g));
  Theorem inverse=path_inverse(v,c->map,l,c->valid,lIn);
  Symbol inverseBody=at(v,ctx_lift(c->field[FACE]),at(v,ctx_lift(c->field[EDGE]),context.Bvar0));
  Theorem back=fol_object_congruence(logic_eq_symmetry(nodeTerminal),inverseBody);
  Theorem equation=chain(chain(inverse,back),map_product(v,c->map,t,c->valid,tIn,NODE));
  Theorem values=logic_eq_congruence(boolean.Pair,logic_eq_symmetry(equation),logic_eq_symmetry(nodeRoot));
  Theorem changed=rewrite(order,fol_object_congruence(values,term(v->ordered,ctx_lift(word->tail),context.Bvar0)));
  Theorem shape=bool_implications_conjoin(logic_weaken(g,word->typed),bool_implications_conjoin(cover,
    bool_implications_conjoin(logic_weaken(g,word->inj),bool_implications_conjoin(path,changed))));
  Theorem forbidden=fol_rewrite_reverse(shape,opened(v->moebius,c->map,pathArgs));
  Theorem lower=fol_rewrite(logic_weaken(g,v->smaller),opened(v->below,v->size,v->size));
  Theorem checks=bool_implications_conjoin(logic_weaken(g,c->valid),bool_implications_conjoin(logic_weaken(g,c->planar),logic_weaken(g,c->smaller)));
  Theorem jordan=apply(fol_all_eliminate(lower,c->map),checks);
  jordan=fol_rewrite(jordan,opened(v->jordan,c->map,c->map));
  Symbol bad=get_thm(forbidden)->y;
  Theorem off=deny(bad,fol_align_conclusion(fol_all_eliminate(jordan,pathArgs),term(boolean.Impl,bad,boolean.False)));
  return contradict(forbidden,off,goal);
}

static Theorem path_smaller_outside(const Moebius *old,Symbol x,Theorem cutIn,Theorem absent,Symbol goal){
  const PathWord *w=&old->word;
  const Separation *v=w->v;
  Symbol g=get_thm(absent)->x;
  CutPath c=open_cut(v,EDGE,x,cutIn);
  Theorem inside=retain_cover(&c,w,absent);
  Theorem moved=cut_path(&c,w,absent,0);
  Theorem oldOrder=logic_weaken(g,old->order);
  Theorem cv=cons_range_head(v,w->root,w->tail,g);
  Theorem end=list_terminal_member(w,g),start=logic_and_left(ordered_members(v,w->tail,old->previous,old->next,oldOrder));
  Theorem next=logic_and_right(ordered_members(v,w->tail,old->previous,old->next,oldOrder));
  Theorem tIn=tail_member(w,old->previous,start),nIn=tail_member(w,old->next,next);
  Theorem noT=different_outside(old->previous,x,w->range,tIn,absent),noL=different_outside(old->last,x,w->range,end,absent);
  Theorem noHead=different_outside(w->root,x,w->range,cv,absent),noNext=different_outside(old->next,x,w->range,nIn,absent);
  Theorem liveT=kept(&c,old->previous,logic_weaken(g,old->previousIn),noT);
  Theorem liveHead=kept(&c,w->root,logic_weaken(g,old->rootIn),noHead);
  Theorem lastNode=skip_link_to(&c,NODE,old->previous,liveT,logic_weaken(g,old->nodeTerminal),noL);
  Theorem firstNode=skip_value(&c,NODE,w->root,liveHead,noNext,false);
  return shorter_forbidden(&c,w,old->previous,old->next,inside,moved,oldOrder,lastNode,firstNode,goal);
}

static Theorem force_cover(const Moebius *old){
  const PathWord *w=&old->word;
  const Separation *v=w->v;
  Symbol g=v->g,x=set_subset_witness(v->area,w->range),test=set_in(x,w->range),h=both(g,set_in(x,v->area));
  Symbol yes=both(h,test),no=both(h,neg(test));
  Theorem cut=logic_extract(no,set_in(x,v->area)),off=logic_and_right(logic_assume(no));
  Theorem good=logic_and_right(logic_assume(yes)),failed=path_smaller_outside(old,x,cut,off,test);
  Theorem member=cases(h,test,good,failed);
  Theorem covering=set_subset_intro(v->area,w->range,logic_curry(member));
  return fol_rewrite(bool_implications_conjoin(covering,w->cover),set_extensionality(v->area,w->range));
}

typedef struct {
  PathWord word;
  Theorem same,headLink,fresh,below;
} SplitTail;

static Theorem word_normal(const Separation *v,Symbol w,Theorem typed){
  Symbol g=get_thm(typed)->x;
  return apply(list_fact(v,"to-list-identity",w,Y,g),typed);
}

static Theorem bind_word(Theorem proof,Theorem same,Symbol body){
  return rewrite(proof,fol_object_congruence(same,body));
}

static Theorem move_order(const Separation *v,Theorem order,Theorem eq,Symbol first,Symbol second){
  return bind_word(order,eq,term(v->ordered,context.Bvar0,ctx_lift(pair(first,second))));
}

static Theorem path_prefix_view(const PathWord *w,Symbol map,Theorem path){
  const Separation *v=w->v;
  Symbol body=four_color_clink_body(v->s,map),g=get_thm(path)->x;
  Theorem lp=fol_rewrite(path,opened(v->path,map,w->word));
  return rewrite(lp,list_fact(v,"list-path-cons",pair(w->root,w->tail),body,g));
}

static Theorem path_row_view(const Separation *v,Symbol map,Symbol x,Symbol y){
  Symbol body=four_color_clink_body(v->s,map),data=pair(x,y);
  return kernel_chain(ite_round_definition(ctx_let(data,body)),fol_evaluate(data,body));
}

static Theorem graph_cons_head(const Separation *v,Symbol x,Symbol tail,Symbol g){
  Symbol word=cons(v,x,tail),z=boolean.False;
  Theorem alias=word_normal(v,word,list_fact(v,"list-cons-valid",x,tail,g));
  Theorem term=fol_object_congruence(alias,at(v,context.Bvar0,ctx_lift(z)));
  return chain(term,exact(g,list_equation(v->s,"list-cons-head",x,tail)));
}

static Theorem word_unique(const PathWord *w,Symbol g){
  const Separation *v=w->v;
  Symbol injOp=require_injective_function(v->s);
  Theorem normalW=word_normal(v,w->word,list_fact(v,"list-cons-valid",w->root,w->tail,g));
  Theorem inj=bind_word(logic_weaken(g,w->inj),normalW,unary(injOp,context.Bvar0));
  return rewrite(inj,list_fact(v,"list-cons-injective",w->root,w->tail,g));
}

static SplitTail split_tail(const PathWord *w,Theorem nonempty){
  const Separation *v=w->v;
  Symbol g=get_thm(nonempty)->x,old=w->tail,rest=unary(require_list_tail(v->s),old);
  Symbol tail=normal(v,rest),head=at(v,normal(v,old),boolean.False);
  Theorem parts=apply(list_fact(v,"list-nonempty-decomposition",old,Y,g),nonempty);
  Theorem same=word_normal(v,old,logic_weaken(g,w->typed));
  same=chain(logic_eq_symmetry(same),logic_and_right(parts));
  same=chain(same,logic_eq_symmetry(list_fact(v,"list-cons-normalized",head,rest,g)));

  Theorem inside=word_unique(w,g);
  Theorem reducedInj=bind_word(logic_and_left(inside),same,unary(require_injective_function(v->s),normal(v,context.Bvar0)));
  Theorem fresh=bind_word(logic_and_right(inside),same,neg(set_in(ctx_lift(w->root),image(v,context.Bvar0))));
  Theorem bound=cons_tail_bound(v,w->root,w->tail,g);
  Theorem cover=subset_transitive(w->tailRange,w->range,v->area,bound,w->cover);
  cover=bind_word(cover,same,set_subset(image(v,context.Bvar0),ctx_lift(v->area)));
  Theorem subset=bind_word(bound,same,set_subset(image(v,context.Bvar0),ctx_lift(w->range)));
  Theorem path=path_prefix_view(w,v->map,logic_weaken(g,w->path));
  Theorem shorter=fol_rewrite_reverse(logic_and_left(path),opened(v->path,v->map,old));
  shorter=bind_word(shorter,same,term(v->path,ctx_lift(v->map),context.Bvar0));
  Theorem link=fol_rewrite(apply(logic_and_right(path),nonempty),path_row_view(v,v->map,w->root,head));
  link=fol_align_conclusion(link,term(v->clink,v->map,pair(w->root,head)));
  Theorem typed=list_fact(v,"to-list-valid",rest,Y,g);
  SplitTail ans={.word=path_word(v,head,tail,typed,cover,reducedInj,shorter),.same=same,.headLink=link,.fresh=fresh,.below=subset};
  return ans;
}

static Theorem cons_members(const PathWord *w,Symbol x,Theorem in){
  const Separation *v=w->v;
  Symbol g=get_thm(in)->x,a=set_singleton(w->root);
  Theorem split=fol_rewrite(set_move(x,in,cons_image(v,w->root,w->tail,g)),set_union2_membership(x,a,w->tailRange));
  return fol_rewrite(split,proof_congruence(boolean.Or,set_singleton_membership(x,w->root),proof_refl(set_in(x,w->tailRange))));
}

static Theorem drop_cons_member(const PathWord *w,Symbol x,Theorem in,Theorem apart){
  Symbol g=get_thm(in)->x,a=eq_value(x,w->root),b=set_in(x,w->tailRange),ga=both(g,a),gb=both(g,b);
  Theorem old=cons_members(w,x,in);
  Theorem impossible=contradict(logic_and_right(logic_assume(ga)),logic_weaken(ga,apart),b);
  return logic_or_cases(old,impossible,logic_and_right(logic_assume(gb)));
}

static Theorem absent_from_subset(Symbol x,Symbol a,Symbol b,Theorem subset,Theorem absent){
  Symbol g=get_thm(absent)->x,test=set_in(x,a),local=both(g,test);
  Theorem in=member_subset(x,a,b,subset,logic_and_right(logic_assume(local)));
  return reject(test,contradict(in,logic_weaken(local,absent),boolean.False));
}

static Theorem empty_list(const Separation *v,Symbol w,Theorem typed,Theorem zero){
  Symbol g=get_thm(zero)->x;
  return chain(logic_eq_symmetry(word_normal(v,w,logic_weaken(g,typed))),list_empty_from_length(v->s,w,zero));
}

static Theorem empty_range(const Separation *v,Symbol g){
  Symbol z=boolean.False,w=normal(v,z),range=v->range;
  Theorem law=opened(range,z,z);
  ThmBody d=view(get_thm(law)->f,sets.Image);
  Theorem view=kernel_chain(law,set_image_empty(d.y));
  Theorem stable=word_normal(v,z,list_fact(v,"list-empty",X,Y,g));
  Theorem e=fol_object_congruence(stable,unary(range,context.Bvar0));
  return fol_align_conclusion(chain(e,exact(g,view)),eq_value(unary(range,w),z));
}

static Theorem singleton_cons_member(const PathWord *w,Symbol x,Theorem in,Theorem zero){
  const Separation *v=w->v;
  Symbol g=get_thm(in)->x,a=eq_value(x,w->root),b=set_in(x,w->tailRange),h=both(g,b),z=boolean.False;
  Theorem split=cons_members(w,x,in);
  Theorem less=fol_object_congruence(logic_weaken(h,zero),image(v,context.Bvar0));
  Theorem reduced=chain(less,empty_range(v,h));
  Theorem empty=fol_rewrite(set_move(x,logic_and_right(logic_assume(h)),reduced),set_empty(x));
  Theorem implication=proof_symm(boolean_equation(term(boolean.Impl,z,a),boolean.True,1,&a));
  Theorem absurd=apply(truth(h,implication),empty);
  return logic_or_cases(split,logic_and_right(logic_assume(both(g,a))),absurd);
}

static Theorem cancellation(const Separation *v,unsigned field,Symbol x,Symbol y,Theorem xIn,Theorem yIn,Theorem eq){
  Symbol g=get_thm(eq)->x,b=context.Bvar0;
  Symbol inverse=at(v,ctx_lift(v->fields[(field+1)%3]),at(v,ctx_lift(v->fields[(field+2)%3]),b));
  Theorem move=fol_object_congruence(eq,inverse);
  Theorem left=map_product(v,v->map,x,v->valid,logic_weaken(g,xIn),field);
  Theorem right=map_product(v,v->map,y,v->valid,logic_weaken(g,yIn),field);
  return chain(chain(logic_eq_symmetry(left),move),right);
}

static Theorem strip_last(const Separation *v,const SplitTail *s,Symbol fallback,Symbol g){
  Theorem eq=fol_object_congruence(logic_weaken(g,s->same),last(v,context.Bvar0,ctx_lift(fallback)));
  return chain(eq,list_fact(v,"list-last-or-cons",pair(s->word.root,s->word.tail),fallback,g));
}

static Theorem old_tail_nonempty(const Moebius *o){
  const PathWord *w=&o->word;
  const Separation *v=w->v;
  Symbol g=v->g,z=boolean.False,test=eq_value(length(v,w->tail),z),local=both(g,test);
  Theorem eq=empty_list(v,w->tail,w->typed,logic_and_right(logic_assume(local)));
  Theorem order=move_order(v,logic_weaken(local,o->order),eq,o->previous,o->next);
  Theorem impossible=list_fact(v,"list-ordered-empty",pair(o->previous,o->next),Y,local);
  return reject(test,contradict(order,impossible,boolean.False));
}

static Theorem second_tail_nonempty(const Moebius *o,const SplitTail *one){
  const PathWord *w=&one->word;
  const Separation *v=w->v;
  Symbol g=v->g,z=boolean.False,t=o->previous,n=o->next,y=w->root,x=o->word.root,test=eq_value(length(v,w->tail),z),h=both(g,test);
  Theorem empty=empty_list(v,w->tail,w->typed,logic_and_right(logic_assume(h)));
  Theorem order=move_order(v,logic_weaken(h,o->order),logic_weaken(h,one->same),t,n);
  Theorem members=ordered_members(v,w->word,t,n,order);
  Theorem sameT=singleton_cons_member(w,t,logic_and_left(members),empty);
  Theorem sameN=singleton_cons_member(w,n,logic_and_right(members),empty);
  Theorem lastIfEmpty=fol_object_congruence(empty,last(v,context.Bvar0,ctx_lift(y)));
  Theorem lastY=chain(chain(strip_last(v,one,x,h),lastIfEmpty),list_fact(v,"list-last-or-empty",y,Y,h));
  Theorem nY=chain(fol_object_congruence(logic_eq_symmetry(sameT),at(v,ctx_lift(v->fields[NODE]),context.Bvar0)),logic_weaken(h,o->nodeTerminal));
  nY=chain(nY,lastY);
  Theorem yIn=word_member(w,y,cons_range_head(v,y,w->tail,h));
  Theorem xy=cancellation(v,NODE,x,y,o->rootIn,yIn,chain(sameN,logic_eq_symmetry(nY)));
  Theorem notX=different_outside(y,x,w->range,cons_range_head(v,y,w->tail,h),logic_weaken(h,one->fresh));
  return reject(test,contradict(logic_eq_symmetry(xy),notX,boolean.False));
}

typedef struct {
  const Moebius *old;
  SplitTail y,z;
  Theorem lastY,lastZ,order,yIn,zIn,yNeX,zNeX,zNeY,lastNeX,lastNeY,fx,fy;
} LeadingPath;

static LeadingPath leading_path(const Moebius *o){
  const Separation *v=o->word.v;
  Symbol g=v->g,x=o->word.root,t=o->previous,n=o->next;
  LeadingPath e={.old=o};
  e.y=split_tail(&o->word,old_tail_nonempty(o));
  e.z=split_tail(&e.y.word,second_tail_nonempty(o,&e.y));
  Symbol y=e.y.word.root,z=e.z.word.root;
  e.lastY=strip_last(v,&e.y,x,g);
  e.lastZ=chain(e.lastY,strip_last(v,&e.z,y,g));
  e.order=move_order(v,o->order,e.y.same,t,n);
  Theorem a=cons_range_head(v,y,e.y.word.tail,g),b=cons_range_head(v,z,e.z.word.tail,g);
  Theorem zOnY=member_subset(z,e.z.word.range,e.y.word.range,e.z.below,b);
  e.yIn=word_member(&e.y.word,y,a);e.zIn=word_member(&e.z.word,z,b);
  e.yNeX=different_outside(y,x,e.y.word.range,a,e.y.fresh);
  e.zNeX=different_outside(z,x,e.y.word.range,zOnY,e.y.fresh);
  e.zNeY=different_outside(z,y,e.z.word.range,b,e.z.fresh);
  Theorem lInZ=point_move(e.z.word.range,list_terminal_member(&e.z.word,g),logic_eq_symmetry(e.lastZ));
  Theorem lInY=member_subset(o->last,e.z.word.range,e.y.word.range,e.z.below,lInZ);
  e.lastNeX=different_outside(o->last,x,e.y.word.range,lInY,e.y.fresh);
  e.lastNeY=different_outside(o->last,y,e.z.word.range,lInZ,e.z.fresh);
  return e;
}

static Theorem order_drop(const Separation *v,const PathWord *w,Symbol t,Symbol n,Theorem order,Theorem distinct){
  Symbol g=get_thm(order)->x,a=eq_value(w->root,t),b=set_in(n,w->range),head=both(a,b),rest=term(v->ordered,w->tail,pair(t,n));
  Theorem split=rewrite(order,list_fact(v,"list-ordered-cons",pair(w->root,w->tail),pair(t,n),g));
  Symbol left=both(g,head),right=both(g,rest);
  Theorem eq=logic_and_left(logic_and_right(logic_assume(left)));
  Theorem no=contradict(logic_eq_symmetry(eq),logic_weaken(left,distinct),rest);
  return logic_or_cases(split,no,logic_and_right(logic_assume(right)));
}

static Theorem order_first(const PathWord *w,Symbol n,Theorem member){
  const Separation *v=w->v;
  Symbol g=get_thm(member)->x,end=term(v->ordered,w->tail,pair(w->root,n));
  Theorem start=bool_implications_conjoin(truth(g,eq_reflexive(w->root)),member);
  Theorem rule=list_fact(v,"list-ordered-cons",pair(w->root,w->tail),pair(w->root,n),g);
  return rewrite(logic_or_intro(start,end,false),logic_eq_symmetry(rule));
}

static Theorem prefix_cut_path(const CutPath *c,Symbol x,const PathWord *tail,Theorem movedPath,Theorem link){
  const Separation *v=c->v;
  Symbol g=get_thm(movedPath)->x,t=tail->word,body=four_color_clink_body(v->s,c->map),q=cons(v,x,t);
  Symbol nz=neq(length(v,t),boolean.False),h=both(g,nz),y=at(v,normal(v,t),boolean.False);
  Theorem atHead=graph_cons_head(v,tail->root,tail->tail,g);
  Theorem next=bind_word(link,logic_eq_symmetry(atHead),term(v->clink,ctx_lift(c->map),pair(ctx_lift(x),context.Bvar0)));
  next=fol_rewrite_reverse(logic_weaken(h,next),path_row_view(v,c->map,x,y));
  Theorem path=fol_rewrite(movedPath,opened(v->path,c->map,t));
  Theorem split=list_fact(v,"list-path-cons",pair(x,t),body,g);
  Theorem restored=rewrite(bool_implications_conjoin(path,logic_curry(next)),logic_eq_symmetry(split));
  return fol_rewrite_reverse(restored,opened(v->path,c->map,q));
}

static PathWord prepend_kept(const CutPath *c,Symbol x,const PathWord *tail,Theorem rootLive,Theorem fresh,
    Theorem covered,Theorem path,Theorem link){
  const Separation *v=c->v;
  Symbol g=get_thm(rootLive)->x,w=tail->word,q=cons(v,x,w),single=set_singleton(x),R=image(v,w),area=c->area;
  Theorem imageEq=cons_image(v,x,w,g);
  Theorem sub=fol_rewrite_reverse(bool_implications_conjoin(truth(g,set_empty_subset(area)),survivor(c,x,rootLive)),
    set_insert_subset(boolean.False,x,area));
  sub=fol_rewrite(sub,proof_congruence(sets.Subset,set_union_empty(single),proof_refl(area)));
  Theorem whole=apply(truth(g,set_union_subset(single,R,area)),bool_implications_conjoin(sub,covered));
  whole=bind_word(whole,logic_eq_symmetry(imageEq),set_subset(context.Bvar0,ctx_lift(area)));
  Theorem properties=bool_implications_conjoin(logic_weaken(g,tail->inj),fresh);
  Theorem inj=rewrite(properties,logic_eq_symmetry(list_fact(v,"list-cons-injective",x,w,g)));
  Theorem norm=word_normal(v,q,list_fact(v,"list-cons-valid",x,w,g));
  inj=bind_word(inj,logic_eq_symmetry(norm),unary(require_injective_function(v->s),context.Bvar0));
  Theorem joined=prefix_cut_path(c,x,tail,path,link);
  Theorem typed=list_fact(v,"list-cons-valid",tail->root,tail->tail,g);
  return path_word(v,x,w,typed,whole,inj,joined);
}

static Theorem face_link(const CutPath *c,Symbol x,Symbol y,Theorem face){
  const Separation *v=c->v;
  Symbol other=eq_value(at(v,c->field[NODE],y),x),end=eq_value(at(v,c->field[FACE],x),y);
  Theorem row=logic_or_intro(fol_align_conclusion(face,end),other,true);
  return fol_rewrite_reverse(row,opened(v->clink,c->map,pair(x,y)));
}

static Theorem root_apart(const LeadingPath *e,Symbol g){
  return sym_neq(e->y.word.root,e->old->word.root,logic_weaken(g,e->yNeX));
}

static Theorem x_fresh_z_path(const LeadingPath *e,Symbol g){
  Symbol x=e->old->word.root;
  return absent_from_subset(x,e->z.word.range,e->y.word.range,e->z.below,logic_weaken(g,e->y.fresh));
}

static Theorem order_in_third(const LeadingPath *e,Theorem tNeY){
  const Separation *v=e->old->word.v;
  Symbol g=get_thm(tNeY)->x,t=e->old->previous,n=e->old->next;
  Theorem out=order_drop(v,&e->y.word,t,n,logic_weaken(g,e->order),tNeY);
  return move_order(v,out,logic_weaken(g,e->z.same),t,n);
}

static Theorem third_terminal(const LeadingPath *e,Symbol fallback,Theorem terminal){
  const Separation *v=e->old->word.v;
  Symbol g=get_thm(terminal)->x;
  Theorem last=list_fact(v,"list-last-or-cons",pair(e->z.word.root,e->z.word.tail),fallback,g);
  return chain(chain(terminal,logic_weaken(g,e->lastZ)),logic_eq_symmetry(last));
}

static Theorem terminal_stays(const LeadingPath *e,const CutPath *c,Theorem previousLive,Theorem lastNotCut){
  const Moebius *o=e->old;
  Symbol g=get_thm(previousLive)->x;
  return skip_link_to(c,NODE,o->previous,previousLive,logic_weaken(g,o->nodeTerminal),lastNotCut);
}

static Theorem first_backward(const LeadingPath *e,Theorem nyIsX,Symbol goal){
  const Moebius *o=e->old;
  const Separation *v=o->word.v;
  Symbol g=get_thm(nyIsX)->x,x=o->word.root,y=e->y.word.root,t=o->previous,n=o->next;
  CutPath c=open_cut(v,EDGE,x,logic_weaken(g,o->rootIn));
  Theorem off=logic_weaken(g,e->y.fresh),cover=retain_cover(&c,&e->y.word,off),path=cut_path(&c,&e->y.word,off,0);
  Symbol test=eq_value(t,y),h=both(g,test);
  Theorem tEq=logic_and_right(logic_assume(h));
  Theorem toX=chain(fol_object_congruence(tEq,at(v,ctx_lift(v->fields[NODE]),context.Bvar0)),logic_weaken(h,nyIsX));
  Theorem lastIsX=chain(logic_eq_symmetry(logic_weaken(h,o->nodeTerminal)),toX);
  Theorem tNotY=reject(test,contradict(lastIsX,logic_weaken(h,e->lastNeX),boolean.False));
  Theorem order=order_drop(v,&e->y.word,t,n,logic_weaken(g,e->order),tNotY);
  Theorem tMember=logic_and_left(ordered_members(v,e->y.word.word,t,n,logic_weaken(g,e->order)));
  Theorem tNeX=different_outside(t,x,e->y.word.range,tMember,off);
  Theorem tLive=kept(&c,t,logic_weaken(g,o->previousIn),tNeX);
  Theorem nt=terminal_stays(e,&c,tLive,logic_weaken(g,e->lastNeX));
  nt=chain(nt,logic_weaken(g,e->lastY));
  Theorem yLive=kept(&c,y,logic_weaken(g,e->yIn),logic_weaken(g,e->yNeX));
  Theorem ny=skip_value(&c,NODE,y,yLive,nyIsX,true);
  return shorter_forbidden(&c,&e->y.word,t,n,cover,path,order,nt,ny,goal);
}

static Theorem outside_of_face_target(const LeadingPath *e,Theorem zBack,Theorem xLive){
  const Separation *v=e->old->word.v;
  Symbol g=get_thm(xLive)->x,x=e->old->word.root,z=e->z.word.root,y=e->y.word.root,n=e->old->next;
  Symbol test=eq_value(n,y),h=both(g,test);
  Theorem eq=chain(logic_and_right(logic_assume(h)),logic_eq_symmetry(logic_weaken(h,zBack)));
  Theorem same=cancellation(v,NODE,x,z,e->old->rootIn,e->zIn,eq);
  return reject(test,contradict(logic_eq_symmetry(same),logic_weaken(h,e->zNeX),boolean.False));
}

static Theorem after_node_cut(const LeadingPath *e,Theorem zBack,Symbol goal){
  const Moebius *o=e->old;
  const Separation *v=o->word.v;
  Symbol g=get_thm(zBack)->x,x=o->word.root,y=e->y.word.root,z=e->z.word.root,t=o->previous,n=o->next;
  CutPath c=open_cut(v,FACE,y,logic_weaken(g,e->yIn));
  Symbol faceEdge=step(v,FACE,step(v,EDGE,y));
  Symbol inverse=at(v,ctx_lift(v->fields[FACE]),at(v,ctx_lift(v->fields[EDGE]),context.Bvar0));
  Theorem toZ=chain(fol_object_congruence(logic_eq_symmetry(zBack),inverse),map_product(v,v->map,z,v->valid,logic_weaken(g,e->zIn),NODE));
  Theorem zFresh=logic_and_right(word_unique(&e->z.word,g));
  Theorem noFace=bind_word(zFresh,logic_eq_symmetry(toZ),neg(set_in(context.Bvar0,ctx_lift(e->z.word.tailRange))));
  noFace=fol_align_conclusion(noFace,neg(set_in(faceEdge,e->z.word.tailRange)));
  Theorem off=logic_weaken(g,e->z.fresh),cover=retain_cover(&c,&e->z.word,off),path=cut_path(&c,&e->z.word,off,noFace);
  Theorem xLive=kept(&c,x,logic_weaken(g,o->rootIn),root_apart(e,g));
  Theorem zLive=kept(&c,z,logic_weaken(g,e->zIn),logic_weaken(g,e->zNeY));
  Symbol test=eq_value(step(v,NODE,y),y),local=both(g,test);
  Theorem equal=chain(logic_and_right(logic_assume(local)),logic_eq_symmetry(logic_weaken(local,zBack)));
  Theorem noFixed=reject(test,contradict(cancellation(v,NODE,y,z,e->yIn,e->zIn,equal),
    sym_neq(z,y,logic_weaken(local,e->zNeY)),boolean.False));
  Theorem bypass=fact(v,"map-walkup-f-path-bypass",pair(v->map,y),x,g);
  Theorem given=bool_implications_conjoin(bool_implications_conjoin(xLive,noFixed),logic_weaken(g,e->fx));
  Theorem face=chain(apply(bypass,bool_implications_conjoin(c.base,given)),toZ);
  PathWord q=prepend_kept(&c,x,&e->z.word,xLive,x_fresh_z_path(e,g),cover,path,face_link(&c,x,z,face));
  Theorem nNeY=outside_of_face_target(e,zBack,xLive);
  Theorem actualNx=skip_value(&c,NODE,x,xLive,nNeY,false);
  Symbol tAtY=eq_value(t,y),equalCase=both(g,tAtY),different=both(g,neg(tAtY));
  Theorem tEq=logic_and_right(logic_assume(equalCase));
  Theorem choice=skip_value(&c,NODE,z,logic_weaken(equalCase,zLive),logic_weaken(equalCase,zBack),true);
  Theorem old=fol_object_congruence(logic_eq_symmetry(tEq),at(v,ctx_lift(v->fields[NODE]),context.Bvar0));
  Theorem terminal=chain(chain(choice,old),logic_weaken(equalCase,o->nodeTerminal));
  terminal=third_terminal(e,x,terminal);
  Theorem nxOnY=logic_and_right(ordered_members(v,e->y.word.word,t,n,logic_weaken(equalCase,e->order)));
  Theorem nxLater=drop_cons_member(&e->y.word,n,nxOnY,logic_weaken(equalCase,nNeY));
  nxLater=set_move(n,nxLater,fol_object_congruence(logic_weaken(equalCase,e->z.same),image(v,context.Bvar0)));
  Theorem ordered=order_first(&e->z.word,n,nxLater);
  Theorem yes=shorter_forbidden(&c,&q,z,n,logic_weaken(equalCase,q.cover),logic_weaken(equalCase,q.path),ordered,
    terminal,logic_weaken(equalCase,actualNx),goal);

  Theorem tNeY=logic_and_right(logic_assume(different));
  Theorem tLive=kept(&c,t,logic_weaken(different,o->previousIn),tNeY);
  terminal=third_terminal(e,x,terminal_stays(e,&c,tLive,logic_weaken(different,e->lastNeY)));
  Theorem no=shorter_forbidden(&c,&q,t,n,logic_weaken(different,q.cover),logic_weaken(different,q.path),order_in_third(e,tNeY),
    terminal,logic_weaken(different,actualNx),goal);
  return cases(g,tAtY,yes,no);
}

static Theorem after_face_cut(const LeadingPath *e,Theorem tNeY,Symbol goal){
  const Moebius *o=e->old;
  const Separation *v=o->word.v;
  Symbol g=get_thm(tNeY)->x,x=o->word.root,y=e->y.word.root,z=e->z.word.root,t=o->previous,n=o->next;
  CutPath c=open_cut(v,EDGE,y,logic_weaken(g,e->yIn));
  Theorem off=logic_weaken(g,e->z.fresh),cover=retain_cover(&c,&e->z.word,off),path=cut_path(&c,&e->z.word,off,0);
  Theorem xLive=kept(&c,x,logic_weaken(g,o->rootIn),root_apart(e,g));
  Theorem face=chain(skip_value(&c,FACE,x,xLive,logic_weaken(g,e->fx),true),logic_weaken(g,e->fy));
  PathWord q=prepend_kept(&c,x,&e->z.word,xLive,x_fresh_z_path(e,g),cover,path,face_link(&c,x,z,face));
  Theorem order=order_in_third(e,tNeY);
  Theorem nIn=logic_and_right(ordered_members(v,e->z.word.word,t,n,order));
  Theorem nNeY=different_outside(n,y,e->z.word.range,nIn,off);
  Theorem nx=skip_value(&c,NODE,x,xLive,nNeY,false);
  Theorem tLive=kept(&c,t,logic_weaken(g,o->previousIn),tNeY);
  Theorem terminal=third_terminal(e,x,terminal_stays(e,&c,tLive,logic_weaken(g,e->lastNeY)));
  return shorter_forbidden(&c,&q,t,n,q.cover,q.path,order,terminal,nx,goal);
}

static Theorem after_middle_node_cut(const LeadingPath *e,Theorem tEqY,Theorem nNeY,Symbol goal){
  const Moebius *o=e->old;
  const Separation *v=o->word.v;
  Symbol g=get_thm(nNeY)->x,x=o->word.root,y=e->y.word.root,z=e->z.word.root,t=o->previous,n=o->next;
  CutPath c=open_cut(v,NODE,y,logic_weaken(g,e->yIn));
  Theorem fy=logic_weaken(g,e->fy),off=logic_weaken(g,e->z.fresh);
  Theorem zFresh=logic_and_right(word_unique(&e->z.word,g));
  Theorem except=bind_word(zFresh,logic_eq_symmetry(fy),neg(set_in(context.Bvar0,ctx_lift(e->z.word.tailRange))));
  Theorem cover=retain_cover(&c,&e->z.word,off),path=cut_path(&c,&e->z.word,off,except);
  Theorem xLive=kept(&c,x,logic_weaken(g,o->rootIn),root_apart(e,g));
  Theorem zLive=kept(&c,z,logic_weaken(g,e->zIn),logic_weaken(g,e->zNeY));
  Theorem face=chain(skip_value(&c,FACE,x,xLive,logic_weaken(g,e->fx),true),fy);
  PathWord q=prepend_kept(&c,x,&e->z.word,xLive,x_fresh_z_path(e,g),cover,path,face_link(&c,x,z,face));
  Theorem xNeZ=sym_neq(z,x,logic_weaken(g,e->zNeX));
  Theorem xNeFy=bind_word(xNeZ,logic_eq_symmetry(fy),neq(ctx_lift(x),context.Bvar0));
  Theorem eq=apply(fact(v,"map-walkup-n-path-unchanged",pair(v->map,y),x,g),
    bool_implications_conjoin(c.base,bool_implications_conjoin(xLive,bool_implications_conjoin(xNeFy,nNeY))));
  Theorem order=logic_and_right(ordered_members(v,e->y.word.word,t,n,logic_weaken(g,e->order)));
  Theorem later=drop_cons_member(&e->y.word,n,order,nNeY);
  Theorem became=set_move(n,later,fol_object_congruence(logic_weaken(g,e->z.same),image(v,context.Bvar0)));
  Theorem newOrder=order_first(&e->z.word,n,became);
  Theorem nOfY=fol_object_congruence(logic_eq_symmetry(logic_weaken(g,tEqY)),at(v,ctx_lift(v->fields[NODE]),context.Bvar0));
  Theorem end=chain(nOfY,logic_weaken(g,o->nodeTerminal));
  Theorem noFix=bind_word(logic_weaken(g,e->lastNeY),logic_eq_symmetry(end),neq(context.Bvar0,ctx_lift(y)));
  Theorem fxLive=point_move(c.clipped,zLive,logic_eq_symmetry(fy));
  Theorem terminal=apply(fact(v,"map-walkup-n-path-predecessor",v->map,y,g),
    bool_implications_conjoin(c.base,bool_implications_conjoin(fxLive,noFix)));
  Theorem convert=fol_object_congruence(logic_eq_symmetry(fy),at(v,ctx_lift(c.field[NODE]),context.Bvar0));
  terminal=third_terminal(e,x,chain(chain(convert,terminal),end));
  return shorter_forbidden(&c,&q,z,n,q.cover,q.path,newOrder,terminal,eq,goal);
}

static Theorem face_move(const Separation *v,Symbol x,Symbol y,Theorem link){
  return fol_rewrite(link,opened(v->clink,v->map,pair(x,y)));
}

static void leading_faces(LeadingPath *e){
  const Moebius *o=e->old;
  const Separation *v=o->word.v;
  Symbol g=v->g,x=o->word.root,y=e->y.word.root,z=e->z.word.root;
  Symbol ny=eq_value(step(v,NODE,y),x),fx=eq_value(step(v,FACE,x),y);
  Theorem first=face_move(v,x,y,e->y.headLink);
  Theorem gone=first_backward(e,logic_and_right(logic_assume(both(g,ny))),fx);
  e->fx=logic_or_cases(first,gone,logic_and_right(logic_assume(both(g,fx))));
  Symbol nz=eq_value(step(v,NODE,z),y),fy=eq_value(step(v,FACE,y),z);
  Theorem second=face_move(v,y,z,e->z.headLink);
  Theorem next=after_node_cut(e,logic_and_right(logic_assume(both(g,nz))),fy);
  e->fy=logic_or_cases(second,next,logic_and_right(logic_assume(both(g,fy))));
}

static Theorem force_terminal_predecessor(const LeadingPath *e){
  const Moebius *o=e->old;
  const Separation *v=o->word.v;
  Symbol g=v->g,test=eq_value(o->previous,e->y.word.root),left=both(g,test),right=both(g,neg(test));
  Theorem bad=after_face_cut(e,logic_and_right(logic_assume(right)),test);
  return cases(g,test,logic_and_right(logic_assume(left)),bad);
}

static Theorem force_opening_node(const LeadingPath *e,Theorem predecessor){
  const Moebius *o=e->old;
  const Separation *v=o->word.v;
  Symbol g=v->g,test=eq_value(o->next,e->y.word.root),left=both(g,test),right=both(g,neg(test));
  Theorem away=logic_and_right(logic_assume(right));
  Theorem bad=after_middle_node_cut(e,predecessor,away,test);
  return cases(g,test,logic_and_right(logic_assume(left)),bad);
}

static Theorem last_node(const LeadingPath *e,Theorem predecessor,Symbol g){
  const Moebius *o=e->old;
  const Separation *v=o->word.v;
  Theorem value=fol_object_congruence(logic_eq_symmetry(logic_weaken(g,predecessor)),at(v,ctx_lift(v->fields[NODE]),context.Bvar0));
  return chain(value,logic_weaken(g,o->nodeTerminal));
}

static Theorem three_dart_case(const LeadingPath *e,Theorem covers,Theorem predecessor,Theorem nodeHead,Theorem emptyLen){
  const Moebius *o=e->old;
  const Separation *v=o->word.v;
  Symbol g=get_thm(emptyLen)->x,x=o->word.root,y=e->y.word.root,z=e->z.word.root,zero=boolean.False;
  Symbol a=set_singleton(x),b=set_singleton(y),c=set_singleton(z),remaining=e->z.word.tail;
  Theorem empty=empty_list(v,remaining,e->z.word.typed,emptyLen);
  Theorem zRange=cons_image(v,z,remaining,g);
  Theorem noTail=chain(fol_object_congruence(empty,image(v,context.Bvar0)),empty_range(v,g));
  Theorem zSet=fol_object_congruence(noTail,set_union2(ctx_lift(c),context.Bvar0));
  Symbol zeroToC=set_union2(c,zero);
  Theorem lastSet=exact(g,set_union_empty_right(c));
  lastSet=fol_align_conclusion(lastSet,eq_value(zeroToC,c));
  zRange=chain(chain(zRange,zSet),lastSet);

  Theorem secondRange=cons_image(v,y,e->y.word.tail,g);
  Theorem shift=fol_object_congruence(logic_weaken(g,e->z.same),
    set_union2(ctx_lift(b),image(v,context.Bvar0)));
  secondRange=chain(chain(secondRange,shift),fol_object_congruence(zRange,set_union2(ctx_lift(b),context.Bvar0)));
  Theorem firstRange=cons_image(v,x,o->word.tail,g);
  shift=fol_object_congruence(logic_weaken(g,e->y.same),set_union2(ctx_lift(a),image(v,context.Bvar0)));
  firstRange=chain(chain(firstRange,shift),fol_object_congruence(secondRange,set_union2(ctx_lift(a),context.Bvar0)));
  Theorem arrange=exact(g,set_union_insert(a,b,z));
  Theorem carrier=chain(chain(logic_weaken(g,covers),firstRange),arrange);
  Theorem distinct=bool_implications_conjoin(root_apart(e,g),bool_implications_conjoin(
    sym_neq(z,y,logic_weaken(g,e->zNeY)),logic_weaken(g,e->zNeX)));
  Theorem convert=fol_object_congruence(empty,last(v,context.Bvar0,ctx_lift(z)));
  Theorem end=chain(chain(logic_weaken(g,e->lastZ),convert),list_fact(v,"list-last-or-empty",z,Y,g));
  Theorem nY=chain(last_node(e,predecessor,g),end);
  Theorem nodes=bool_implications_conjoin(logic_weaken(g,nodeHead),nY);
  Theorem faces=bool_implications_conjoin(logic_weaken(g,e->fx),logic_weaken(g,e->fy));
  Theorem args=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(
    bool_implications_conjoin(carrier,distinct),bool_implications_conjoin(nodes,faces)));
  Theorem impossible=apply(fact(v,"map-three-dart-nonplanar",v->map,pair(x,pair(y,z)),g),args);
  return contradict(logic_weaken(g,v->planar),impossible,boolean.False);
}

typedef struct {
  const LeadingPath *first;
  SplitTail w;
  Theorem wIn,wNeY,wNeZ,lastNeZ,xFresh,yFresh,last;
} LongerPath;

static LongerPath longer_path(const LeadingPath *e,Theorem more){
  const Moebius *o=e->old;
  const Separation *v=o->word.v;
  Symbol g=get_thm(more)->x,x=o->word.root,y=e->y.word.root,z=e->z.word.root,l=o->last;
  LongerPath d={.first=e,.w=split_tail(&e->z.word,more)};
  const PathWord *w=&d.w.word;
  Symbol a=w->root;
  Theorem head=cons_range_head(v,a,w->tail,g);
  Theorem withinZ=member_subset(a,w->range,e->z.word.range,d.w.below,head);
  d.wIn=word_member(w,a,head);
  d.wNeZ=different_outside(a,z,w->range,head,d.w.fresh);
  d.wNeY=different_outside(a,y,e->z.word.range,withinZ,logic_weaken(g,e->z.fresh));
  Theorem old=x_fresh_z_path(e,g);
  d.xFresh=absent_from_subset(x,w->range,e->z.word.range,d.w.below,old);
  d.yFresh=absent_from_subset(y,w->range,e->z.word.range,d.w.below,logic_weaken(g,e->z.fresh));
  d.last=chain(logic_weaken(g,e->lastZ),strip_last(v,&d.w,z,g));
  Theorem there=point_move(w->range,list_terminal_member(w,g),logic_eq_symmetry(d.last));
  d.lastNeZ=different_outside(l,z,w->range,there,d.w.fresh);
  return d;
}

static Theorem exclude_from_cons(const PathWord *w,Symbol x,Theorem notHead,Theorem off){
  Symbol g=get_thm(off)->x,test=set_in(x,w->range),local=both(g,test);
  Theorem member=logic_and_right(logic_assume(local));
  Theorem tail=drop_cons_member(w,x,member,logic_weaken(local,notHead));
  return reject(test,contradict(tail,logic_weaken(local,off),boolean.False));
}

static Theorem shorten_longer(const LongerPath *d,Theorem oldLink,Theorem predecessor,Theorem nodeHead,bool useFace){
  const LeadingPath *e=d->first;
  const Moebius *o=e->old;
  const Separation *v=o->word.v;
  Symbol g=get_thm(oldLink)->x,x=o->word.root,y=e->y.word.root,z=e->z.word.root,a=d->w.word.root;
  unsigned kind=useFace?FACE:EDGE;
  CutPath c=open_cut(v,kind,z,logic_weaken(g,e->zIn));
  Theorem xNeZ=sym_neq(z,x,logic_weaken(g,e->zNeX)),yNeZ=sym_neq(z,y,logic_weaken(g,e->zNeY));
  Theorem xLive=kept(&c,x,logic_weaken(g,o->rootIn),xNeZ),yLive=kept(&c,y,logic_weaken(g,e->yIn),yNeZ);
  Theorem off=logic_weaken(g,d->w.fresh),noException=0,start,middle;
  if(useFace){
    Symbol inverse=at(v,ctx_lift(v->fields[FACE]),at(v,ctx_lift(v->fields[EDGE]),context.Bvar0));
    Theorem point=fol_object_congruence(logic_eq_symmetry(oldLink),inverse);
    Theorem target=chain(point,map_product(v,v->map,a,v->valid,logic_weaken(g,d->wIn),NODE));
    Theorem fresh=logic_and_right(word_unique(&d->w.word,g));
    noException=bind_word(fresh,logic_eq_symmetry(target),neg(set_in(context.Bvar0,ctx_lift(d->w.word.tailRange))));
    Theorem apart=sym_neq(a,y,logic_weaken(g,d->wNeY));
    apart=bind_word(apart,logic_eq_symmetry(target),neq(ctx_lift(y),context.Bvar0));
    Theorem original=bool_implications_conjoin(bool_implications_conjoin(xLive,yLive),logic_weaken(g,e->y.headLink));
    Theorem data=bool_implications_conjoin(c.base,bool_implications_conjoin(original,apart));
    start=apply(fact(v,"map-walkup-f-clink",pair(v->map,z),pair(x,y),g),data);
    Symbol test=eq_value(step(v,NODE,z),z),local=both(g,test);
    Theorem eq=chain(logic_and_right(logic_assume(local)),logic_eq_symmetry(logic_weaken(local,oldLink)));
    Theorem distinct=sym_neq(a,z,logic_weaken(local,d->wNeZ));
    Theorem noFixed=reject(test,contradict(cancellation(v,NODE,z,a,e->zIn,d->wIn,eq),distinct,boolean.False));
    Theorem bridge=bool_implications_conjoin(bool_implications_conjoin(yLive,noFixed),logic_weaken(g,e->fy));
    Theorem step=apply(fact(v,"map-walkup-f-path-bypass",pair(v->map,z),y,g),bool_implications_conjoin(c.base,bridge));
    middle=face_link(&c,y,a,chain(step,target));
  }else{
    Theorem step=skip_link_to(&c,FACE,x,xLive,logic_weaken(g,e->fx),yNeZ);
    start=face_link(&c,x,y,step);
    step=skip_value(&c,FACE,y,yLive,logic_weaken(g,e->fy),true);
    middle=face_link(&c,y,a,chain(step,oldLink));
  }
  Theorem cover=retain_cover(&c,&d->w.word,off),path=cut_path(&c,&d->w.word,off,noException);
  PathWord inner=prepend_kept(&c,y,&d->w.word,yLive,logic_weaken(g,d->yFresh),cover,path,middle);
  Theorem fresh=exclude_from_cons(&inner,x,root_apart(e,g),logic_weaken(g,d->xFresh));
  PathWord full=prepend_kept(&c,x,&inner,xLive,fresh,inner.cover,inner.path,start);
  Theorem first=skip_link_to(&c,NODE,x,xLive,logic_weaken(g,nodeHead),yNeZ);
  Theorem end=skip_link_to(&c,NODE,y,yLive,last_node(e,predecessor,g),logic_weaken(g,d->lastNeZ));
  Theorem l0=list_fact(v,"list-last-or-cons",pair(y,inner.tail),x,g);
  Theorem l1=list_fact(v,"list-last-or-cons",pair(a,d->w.word.tail),y,g);
  Theorem same=chain(l0,l1);
  end=chain(chain(end,logic_weaken(g,d->last)),logic_eq_symmetry(same));
  Theorem yIn=cons_range_head(v,y,inner.tail,g);
  Theorem order=order_first(&inner,y,yIn);
  return shorter_forbidden(&c,&full,y,y,full.cover,full.path,order,end,first,boolean.False);
}

static Theorem longer_case(const LeadingPath *e,Theorem predecessor,Theorem nodeHead,Theorem more){
  const Separation *v=e->old->word.v;
  Symbol g=get_thm(more)->x,z=e->z.word.root;
  LongerPath extra=longer_path(e,more);
  Symbol w=extra.w.word.root,forward=eq_value(step(v,FACE,z),w),backward=eq_value(step(v,NODE,w),z);
  Theorem clink=face_move(v,z,w,extra.w.headLink);
  Theorem yes=shorten_longer(&extra,logic_and_right(logic_assume(both(g,backward))),predecessor,nodeHead,true);
  Theorem no=shorten_longer(&extra,logic_and_right(logic_assume(both(g,forward))),predecessor,nodeHead,false);
  return logic_or_cases(clink,yes,no);
}

static Theorem reduce_forbidden(const Moebius *o,Symbol args,Theorem forbidden){
  const Separation *v=o->word.v;
  Symbol g=v->g;
  Theorem typed=bool_implications_conjoin(v->valid,v->planar),ind=bool_implications_conjoin(v->smaller,forbidden);
  Theorem covered=apply(fact(v,"map-moebius-covers-if-minimal",v->map,args,g),bool_implications_conjoin(typed,ind));
  LeadingPath e=leading_path(o);
  leading_faces(&e);
  Theorem predecessor=force_terminal_predecessor(&e),nodeHead=force_opening_node(&e,predecessor);
  Symbol test=eq_value(length(v,e.z.word.tail),boolean.False),shortGuard=both(g,test),longGuard=both(g,neg(test));
  Theorem small=three_dart_case(&e,covered,predecessor,nodeHead,logic_and_right(logic_assume(shortGuard)));
  Theorem more=longer_case(&e,predecessor,nodeHead,logic_and_right(logic_assume(longGuard)));
  return cases(g,test,small,more);
}

static Separation separation_terms(DefinitionState *s,Symbol map,Symbol guard){
  Symbol darts=require_map_darts(s),d=unary(darts,map),count=require_nat_cardinality(s);
  return (Separation){.s=s,.map=map,.area=d,.size=unary(count,d),.g=guard,.darts=darts,.count=count,
    .at=require_graph_apply(s),.cons=require_list_cons(s),.length=require_list_length(s),.list=require_to_list(s),
    .rawList=require_is_list(s),.range=require_function_image(s),.last=require_list_last_or(s),
    .ordered=require_list_ordered_occurrence(s),.clink=require_map_clink(s),.path=require_map_clink_path(s),
    .moebius=require_map_moebius_path(s),.jordan=require_map_jordan(s),.below=require_map_jordan_below(s),
    .validOp=require_is_finite_map(s),.planarOp=require_map_planar(s),
    .fields={unary(require_map_edge(s),map),unary(require_map_node(s),map),unary(require_map_face(s),map)},
    .walk={require_map_walkup_edge(s),require_map_walkup_node(s),require_map_walkup_face(s)},
    .drop=require_delete_dart_carrier(s),.inverse=require_inverse(s)};
}

static Separation separation(DefinitionState *s,Symbol map,Theorem valid,Theorem planar,Theorem smaller){
  Separation v=separation_terms(s,map,get_thm(valid)->x);
  Symbol normMap=require_to_finite_map(s);
  v.valid=valid;v.planar=planar;v.smaller=smaller;
  Theorem normalized=compose(valid,four_color_normalization_identity(normMap,map));
  v.rawArea=four_color_raw_map_field(s,v.darts,map,p0(map),normalized);
  return v;
}

static Symbol map_size(const Separation *v,Symbol map){return unary(v->count,unary(v->darts,map));}

static Symbol size_claim(const Separation *v,Symbol n){
  Symbol map=context.Bvar0;
  Symbol needs=both(unary(v->validOp,map),both(unary(v->planarOp,map),eq_value(map_size(v,map),ctx_lift(n))));
  return quant_all_implies(needs,unary(v->jordan,map));
}

static Theorem earlier_separation(const Separation *v,Symbol n,Theorem earlier){
  Symbol g=get_thm(earlier)->x;
  Theorem def=opened(v->below,n,n);
  Symbol all=get_thm(def)->f,h=fol_witness(all,false),k=map_size(v,h);
  Symbol shape=both(unary(v->validOp,h),both(unary(v->planarOp,h),set_in(k,n))),local=both(g,shape);
  Theorem input=logic_and_right(logic_assume(local)),facts=logic_and_right(input),smaller=logic_and_right(facts);
  Theorem appropriate=apply(fol_all_eliminate(logic_weaken(local,earlier),k),smaller);
  appropriate=fol_align_conclusion(appropriate,size_claim(v,k));
  Theorem premises=bool_implications_conjoin(logic_and_left(input),bool_implications_conjoin(logic_and_left(facts),truth(local,eq_reflexive(k))));
  Theorem result=apply(fol_all_eliminate(appropriate,h),premises);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),def);
}

static Theorem jordan_induction(const Separation *v,Theorem typed){
  Symbol g=get_thm(typed)->x,pred=size_claim(v,context.Bvar0);
  Theorem induction=set_fact(v,"nat-induction",pred,pred,boolean.True);
  ThmBody rule=view(get_thm(induction)->y,boolean.Impl);
  Symbol n=fol_witness(rule.x,false);
  Theorem evaluation=fol_evaluate(n,fol_body(rule.x,false));
  ThmBody atSize=view(get_thm(evaluation)->f,boolean.Impl),result=view(atSize.y,boolean.Impl);
  Symbol claim=size_claim(v,n),m=fol_witness(claim,false);
  Symbol ready=both(boolean.True,atSize.x),have=both(ready,result.x),k=map_size(v,m);
  Symbol shape=both(unary(v->validOp,m),both(unary(v->planarOp,m),eq_value(k,n))),local=both(have,shape);
  Theorem premises=logic_and_right(logic_assume(local)),data=logic_and_right(premises);
  Theorem below=earlier_separation(v,n,logic_extract(local,result.x));
  Theorem substitute=fol_object_congruence(logic_eq_symmetry(logic_and_right(data)),unary(v->below,context.Bvar0));
  Theorem smaller=rewrite(below,substitute);
  Theorem base=bool_implications_conjoin(logic_and_left(premises),logic_and_left(data));
  Theorem jordan=apply(fact(v,"map-planar-jordan-step",m,Y,local),bool_implications_conjoin(base,smaller));
  Theorem step=fol_all_intro(claim,logic_curry(jordan));
  step=logic_curry(fol_align_conclusion(step,result.y));
  Theorem supported=fol_all_intro(rule.x,logic_curry(step));
  Theorem universal=logic_close(apply(induction,supported));
  Theorem number=truth(g,cardinal_truth(v->s,"nat-cardinality-natural",unary(v->darts,X),Y));
  Symbol size=map_size(v,X);
  Theorem exact=apply(fol_all_eliminate(truth(g,universal),size),number);
  Theorem here=fol_all_eliminate(fol_align_conclusion(exact,size_claim(v,size)),X);
  Theorem asPoint=bool_implications_conjoin(logic_and_left(typed),bool_implications_conjoin(logic_and_right(typed),truth(g,eq_reflexive(size))));
  return apply(here,asPoint);
}

Theorem four_color_moebius_path(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool covers=!strcmp(name,"map-moebius-covers-if-minimal");
  bool induction=!strcmp(name,"map-planar-jordan");
  theory_require(covers||induction||!strcmp(name,"map-planar-jordan-step"),"unknown finite separation obligation");
  const char *rules[]={"map-rotation-products","map-node-inverse-normalized","delete-dart-carrier-member",
    "map-walkup-e-valid","map-walkup-e-planar","map-walkup-e-dart-count","map-walkup-e-normalized-values","map-walkup-e-clink-path"};
  for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)four_color_finitary_fact(s,rules[i],X,Y);
  const char *lists[]={"list-cons-valid","to-list-identity","list-cons-length","list-last-or-cons","list-last-or-member","list-ordered-members"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  if(!covers&&!induction){
    const char *extra[]={"map-moebius-covers-if-minimal","map-three-dart-nonplanar","map-walkup-f-clink",
      "map-walkup-f-path-bypass","map-walkup-n-path-predecessor","map-walkup-n-path-unchanged"};
    for(unsigned i=0;i<sizeof(extra)/sizeof(*extra);++i)(void)four_color_finitary_fact(s,extra[i],X,Y);
    for(unsigned i=NODE;i<=FACE;++i){
      (void)four_color_finitary_fact(s,validity[i],X,Y);
      (void)four_color_finitary_fact(s,planarity[i],X,Y);
      (void)four_color_finitary_fact(s,dart_count[i],X,Y);
      (void)four_color_finitary_fact(s,point_values[i],X,Y);
      (void)four_color_finitary_fact(s,clink_paths[i],X,Y);
    }
    const char *paths[]={"list-nonempty-decomposition","list-cons-normalized","list-cons-injective","list-path-cons",
      "list-empty","list-ordered-empty","list-ordered-cons","list-last-or-empty"};
    for(unsigned i=0;i<sizeof(paths)/sizeof(*paths);++i)(void)list_truth(s,paths[i],X,Y);
  }
  if(induction){
    (void)four_color_finitary_fact(s,"map-planar-jordan-step",X,Y);
    (void)require_set_theory_theorem(s,set_theory_challenge("nat-induction"));
    (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
  }
  (void)list_cons_image(s,X,Y);
  (void)four_color_zero_successor_member(s,X);
  Separation prep={.s=s};
  (void)set_fact(&prep,"successor-membership",X,Y,boolean.True);
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_graph_apply(s),0,2},{require_is_finite_map(s),0,1},{require_to_finite_map(s),0,1},{require_map_planar(s),0,1},
    {require_map_walkup_edge(s),0,2},{require_map_walkup_node(s),0,2},{require_map_walkup_face(s),0,2},
    {require_list_cons(s),0,2},{require_to_list(s),0,1},{require_list_length(s),0,1},{require_is_list(s),0,1},
    {require_list_last_or(s),0,2},{require_list_ordered_occurrence(s),0,2},{require_function_image(s),0,1},
    {require_map_moebius_path(s),0,2},{require_map_jordan(s),0,1},{require_map_jordan_below(s),0,1},
    {require_map_clink(s),0,2},{require_map_clink_path(s),0,2},{require_delete_dart_carrier(s),0,2},
    {require_inverse(s),0,1},{require_nat_cardinality(s),0,1},{require_successor(s),0,1},
    {require_list_path(s),2,2},{require_list_tail(s),0,1},{require_natural(s),0,1},{require_injective_function(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem data=logic_assume(law.x),base=logic_and_left(data),rest=logic_and_right(data);
  Theorem out;
  if(covers){
    Separation v=separation(s,X,logic_and_left(base),logic_and_right(base),logic_and_left(rest));
    Moebius old=read_moebius(&v,Y,logic_and_right(rest));
    out=force_cover(&old);
  }else if(induction){
    Separation v=separation(s,X,base,rest,0);
    out=jordan_induction(&v,data);
  }else{
    Symbol jordan=require_map_jordan(s),forbidden=require_map_moebius_path(s);
    Theorem def=opened(jordan,X,X);
    Symbol every=get_thm(def)->f,args=fol_witness(every,false),test=term(forbidden,X,args),local=both(law.x,test);
    Theorem input=logic_and_right(logic_assume(local));
    Separation v=separation(s,X,logic_weaken(local,logic_and_left(base)),logic_weaken(local,logic_and_right(base)),logic_weaken(local,rest));
    Moebius old=read_moebius(&v,args,input);
    Theorem reduced=reduce_forbidden(&old,args,input);
    out=fol_rewrite_reverse(fol_all_intro(every,logic_curry(reduced)),def);
  }
  out=fol_align_conclusion(out,law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,out);
}

#include "clink-extension.inc"
#include "perimeter-selection.inc"
#include "face-pair-segment.inc"
#include "perimeter-orbit-selection.inc"
#include "perimeter-reduction.inc"
