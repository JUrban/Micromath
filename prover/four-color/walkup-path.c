#include "walkup-proof.h"
#include "definitions/four-color/walkup.h"
#include "definitions/functions.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include "prover/sets/theorems.h"
#include <string.h>

enum { EDGE, NODE, FACE };
static const char *const raw_values[]={"map-walkup-e-values","map-walkup-n-values","map-walkup-f-values"};
static const char *const normalized_values[]={"map-walkup-e-normalized-values","map-walkup-n-normalized-values","map-walkup-f-normalized-values"};
static const char *const clink_steps[]={"map-walkup-e-clink","map-walkup-n-clink","map-walkup-f-clink"};

typedef struct {
  DefinitionState *s;
  Symbol m,d,raw,at,p[3],fields[3],tuple,rawTuple;
  Theorem valid,rawCarrier,rawFields;
} PathMap;

typedef struct {
  PathMap m;
  Symbol g,cut,h,live,p[3],problem;
  unsigned kind;
  Theorem base,cutIn;
} PathWalkup;

static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Symbol neg(Symbol a){return unary(boolean.Not,a);}
static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Theorem truth(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(t));}

static Theorem apply(Theorem law,Theorem input){
  return logic_apply(law,fol_align_conclusion(input,view(get_thm(law)->y,boolean.Impl).x));
}

static Theorem compose(Theorem input,Theorem law){
  return bool_implication_transitive(fol_align_conclusion(input,get_thm(law)->x),law);
}

static Theorem rewrite(Theorem input,Theorem eq){
  return logic_eq_rewrite(fol_align_conclusion(input,view(get_thm(eq)->y,equality_axioms.Eq).x),eq);
}

static Theorem chain(Theorem a,Theorem b){
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(x.y,y.y)));
}

static Theorem reject(Symbol test,Theorem failure){
  return fol_rewrite(logic_curry(failure),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem contradict(Theorem on,Theorem off,Symbol goal){
  return logic_contradiction(on,fol_align_conclusion(off,neg(get_thm(on)->y)),goal);
}

static Theorem fact(DefinitionState *s,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,four_color_finitary_fact(s,name,a,b));
}

static Theorem list_fact(DefinitionState *s,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,list_truth(s,name,a,b));
}

static Symbol at(const PathMap *m,Symbol p,Symbol x){return term(m->at,p,x);}
static Symbol step(const PathMap *m,unsigned field,Symbol x){return at(m,m->p[field],x);}
static Symbol ineq(Symbol a,Symbol b){return neg(eq_value(a,b));}

static Theorem move_set(Symbol x,Theorem in,Theorem eq){
  Symbol g=get_thm(in)->x;
  return rewrite(in,fol_object_congruence(logic_weaken(g,eq),set_in(ctx_lift(x),context.Bvar0)));
}

static Theorem move_point(Symbol set,Theorem in,Theorem eq){
  Symbol g=get_thm(in)->x;
  return rewrite(in,fol_object_congruence(logic_weaken(g,eq),set_in(context.Bvar0,ctx_lift(set))));
}

static Symbol tuple_field(Symbol tuple,unsigned field){
  return field==EDGE?p0(tuple):field==NODE?p0(p1(tuple)):p1(p1(tuple));
}

static PathMap path_map(DefinitionState *s,Symbol map,Theorem valid){
  Symbol selector[]={require_map_edge(s),require_map_node(s),require_map_face(s)};
  Symbol darts=require_map_darts(s);
  PathMap m={.s=s,.m=map,.d=unary(darts,map),.raw=p0(map),.at=require_graph_apply(s),.valid=valid};
  Theorem normal=compose(valid,four_color_normalization_identity(require_to_finite_map(s),map));
  m.rawCarrier=four_color_raw_map_field(s,darts,map,m.raw,normal);
  Theorem move[3];
  for(unsigned i=0;i<3;++i){
    m.p[i]=unary(selector[i],map);
    m.fields[i]=tuple_field(p1(map),i);
    move[i]=logic_eq_symmetry(four_color_raw_map_field(s,selector[i],map,m.fields[i],normal));
  }
  m.tuple=pair(m.p[EDGE],pair(m.p[NODE],m.p[FACE]));
  m.rawTuple=pair(m.fields[EDGE],pair(m.fields[NODE],m.fields[FACE]));
  Theorem tail=logic_eq_congruence(boolean.Pair,move[NODE],move[FACE]);
  m.rawFields=fol_align_conclusion(logic_eq_congruence(boolean.Pair,move[EDGE],tail),eq_value(m.rawTuple,m.tuple));
  return m;
}

static Theorem rotation_products(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,valid=require_is_finite_map(s),cycle=require_map_cycle_once(s),x=Y;
  PathMap m=path_map(s,X,logic_and_left(input));
  Theorem member=move_set(x,logic_and_right(input),m.rawCarrier);
  Symbol maps[]={X,unary(cycle,X),unary(cycle,unary(cycle,X))};
  Theorem checked=m.valid,answers[3];
  for(unsigned i=0;i<3;++i){
    Theorem source=checked;
    Symbol data=maps[i];
    if(i){
      Theorem definition=four_color_cycle_definition(s,X,i);
      source=fol_rewrite(source,proof_diagonal_congruence(valid,definition));
      data=get_thm(definition)->f;
    }
    Theorem unpack=fol_rewrite(source,opened(valid,data,data));
    for(unsigned j=0;j<4;++j)unpack=logic_and_right(unpack);
    Theorem equation=apply(fol_all_eliminate(unpack,x),member);
    Symbol t=context.Bvar0;
    Symbol e=tuple_field(t,i),n=tuple_field(t,(i+1)%3),f=tuple_field(t,(i+2)%3);
    Symbol form=eq_value(at(&m,n,at(&m,f,at(&m,e,ctx_lift(x)))),ctx_lift(x));
    Theorem converted=fol_object_congruence(m.rawFields,form);
    answers[i]=rewrite(equation,converted);
    if(i<2)checked=logic_and_left(apply(fact(s,"map-cycle-valid",maps[i],Y,g),checked));
  }
  return bool_implications_conjoin(answers[0],bool_implications_conjoin(answers[1],answers[2]));
}

static Theorem inverse_normalized(DefinitionState *s,Theorem input,bool face){
  Symbol g=get_thm(input)->x,x=Y,inv=require_inverse(s);
  PathMap m=path_map(s,X,logic_and_left(input));
  Theorem member=move_set(x,logic_and_right(input),m.rawCarrier);
  Theorem inverse=apply(fact(s,"map-inverse-values",X,x,g),bool_implications_conjoin(m.valid,member));
  Symbol t=context.Bvar0,e=tuple_field(t,EDGE),n=tuple_field(t,NODE),f=tuple_field(t,FACE),b=ctx_lift(x);
  Symbol equation=face?eq_value(at(&m,unary(inv,f),b),at(&m,e,at(&m,n,b))):
    eq_value(at(&m,unary(inv,n),b),at(&m,f,at(&m,e,b)));
  Theorem known=face?logic_and_right(inverse):logic_and_left(inverse);
  return rewrite(known,fol_object_congruence(m.rawFields,equation));
}

static PathWalkup path_walkup(DefinitionState *s,Symbol map,Symbol cut,unsigned kind,Theorem base){
  PathMap m=path_map(s,map,logic_and_left(base));
  Symbol operations[]={require_map_walkup_edge(s),require_map_walkup_node(s),require_map_walkup_face(s)};
  Symbol h=term(operations[kind],map,cut),clip=require_delete_dart_carrier(s);
  PathWalkup w={.m=m,.g=get_thm(base)->x,.cut=cut,.h=h,.live=term(clip,m.d,cut),.kind=kind,
    .base=base,.cutIn=logic_and_right(base),.p={unary(require_map_edge(s),h),unary(require_map_node(s),h),unary(require_map_face(s),h)}};
  Symbol where=kind==FACE?step(&m,EDGE,cut):cut;
  w.problem=step(&m,FACE,where);
  return w;
}

static Theorem live_member_law(const PathWalkup *w,Symbol x){
  Theorem t=four_color_finitary_fact(w->m.s,"delete-dart-carrier-member",pair(w->m.d,pair(boolean.False,w->cut)),x);
  ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));
}

static Symbol walkup_expression(const PathWalkup *w,unsigned field,Symbol graphs,Symbol cut,Symbol x){
  const PathMap *m=&w->m;
  Symbol p=tuple_field(graphs,field),old=at(m,p,x),removed=at(m,p,cut);
  if(field!=w->kind)return ite(eq_value(old,cut),removed,old);
  Symbol n=tuple_field(graphs,(field+1)%3),f=tuple_field(graphs,(field+2)%3);
  Symbol affected=eq_value(at(m,f,old),cut),neighbor=at(m,p,at(m,n,cut));
  return ite(eq_value(removed,cut),old,ite(affected,removed,ite(eq_value(old,cut),neighbor,old)));
}

static Theorem normalized_step_laws(const PathWalkup *w,Symbol x,Theorem live){
  const PathMap *m=&w->m;
  Symbol g=get_thm(live)->x,clip=require_delete_dart_carrier(m->s),cut=w->cut;
  Theorem cutIn=move_set(cut,logic_weaken(g,w->cutIn),m->rawCarrier);
  Theorem rawClip=fol_object_congruence(logic_weaken(g,m->rawCarrier),term(clip,context.Bvar0,ctx_lift(cut)));
  Theorem xIn=move_set(x,live,rawClip);
  Theorem base=bool_implications_conjoin(logic_weaken(g,m->valid),cutIn);
  Theorem law=fact(m->s,raw_values[w->kind],pair(m->m,cut),x,g);
  Theorem steps=apply(law,bool_implications_conjoin(base,xIn));
  Theorem fields[]={logic_and_left(steps),logic_and_left(logic_and_right(steps)),logic_and_right(logic_and_right(steps))};
  for(unsigned i=0;i<3;++i){
    Symbol rhs=walkup_expression(w,i,context.Bvar0,ctx_lift(cut),ctx_lift(x));
    Theorem eq=fol_object_congruence(logic_weaken(g,m->rawFields),rhs);
    fields[i]=chain(fields[i],eq);
  }
  return bool_implications_conjoin(fields[0],bool_implications_conjoin(fields[1],fields[2]));
}

static Theorem at_step(const PathWalkup *w,Symbol x,Theorem live,unsigned field){
  Symbol g=get_thm(live)->x;
  Theorem law=fact(w->m.s,normalized_values[w->kind],pair(w->m.m,w->cut),x,g);
  Theorem out=apply(law,bool_implications_conjoin(logic_weaken(g,w->base),live));
  if(field==EDGE)return logic_and_left(out);
  Theorem tail=logic_and_right(out);
  return field==NODE?logic_and_left(tail):logic_and_right(tail);
}

static Theorem plain_skip(const PathWalkup *w,unsigned field,Symbol x,Theorem live,Theorem condition,bool isCut){
  const PathMap *m=&w->m;
  Symbol y=step(m,field,x),cutValue=step(m,field,w->cut);
  Theorem test=four_color_walkup_choose(eq_value(y,w->cut),cutValue,y,isCut,condition);
  return chain(at_step(w,x,live,field),test);
}

static Theorem moved_test(Symbol other,Theorem equality,Theorem notEqual){
  return rewrite(notEqual,fol_object_congruence(logic_eq_symmetry(equality),ineq(context.Bvar0,ctx_lift(other))));
}

static Theorem products_at(const PathMap *m,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x;
  return apply(fact(m->s,"map-rotation-products",m->m,x,g),bool_implications_conjoin(logic_weaken(g,m->valid),in));
}

static Theorem coupled_same(const PathWalkup *w,Symbol x,Theorem live,Theorem ordinary,Theorem avoids){
  const PathMap *m=&w->m;
  Symbol g=get_thm(live)->x,cut=w->cut,k=w->kind,old=step(m,k,x),cutStep=step(m,k,cut);
  Symbol t0=eq_value(cutStep,cut),t1=eq_value(step(m,(k+2)%3,old),cut),t2=eq_value(old,cut);
  Symbol replacement=step(m,k,step(m,(k+1)%3,cut)),lower=ite(t2,replacement,old),higher=ite(t1,cutStep,lower);
  Theorem step=at_step(w,x,live,k);
  Symbol a=both(g,t0),b=both(g,neg(t0));
  Theorem next=four_color_walkup_choose(t0,old,higher,true,logic_and_right(logic_assume(a)));
  Theorem first=chain(logic_weaken(a,step),next);
  Theorem second=chain(logic_weaken(b,step),four_color_walkup_choose(t0,old,higher,false,logic_and_right(logic_assume(b))));
  second=chain(second,four_color_walkup_choose(t1,cutStep,lower,false,logic_weaken(b,ordinary)));
  second=chain(second,four_color_walkup_choose(t2,replacement,old,false,logic_weaken(b,avoids)));
  Theorem cases=truth(g,proof_symm(bool_or_complement(t0)));
  return logic_or_cases(cases,first,second);
}

static Theorem skip_exception_from_product(const PathWalkup *w,Symbol x,Theorem in,Theorem no,Theorem fx){
  const PathMap *m=&w->m;
  Symbol g=get_thm(in)->x,c=w->cut;
  if(w->kind==NODE){
    Symbol test=eq_value(step(m,EDGE,step(m,NODE,x)),c),local=both(g,test);
    Theorem product=logic_and_left(logic_and_right(products_at(m,x,logic_weaken(local,in))));
    Theorem output=fol_object_congruence(logic_and_right(logic_assume(local)),at(m,ctx_lift(m->p[FACE]),context.Bvar0));
    Theorem impossible=chain(logic_eq_symmetry(product),output);
    return reject(test,contradict(impossible,logic_weaken(local,no),boolean.False));
  }
  Symbol test=eq_value(step(m,NODE,step(m,FACE,x)),c),local=both(g,test);
  Theorem product=logic_and_right(logic_and_right(products_at(m,x,logic_weaken(local,in))));
  Theorem output=fol_object_congruence(logic_and_right(logic_assume(local)),at(m,ctx_lift(m->p[EDGE]),context.Bvar0));
  Theorem equal=chain(logic_eq_symmetry(product),output);
  Theorem move=fol_object_congruence(equal,at(m,ctx_lift(m->p[FACE]),context.Bvar0));
  Theorem impossible=chain(logic_eq_symmetry(logic_weaken(local,fx)),move);
  return reject(test,contradict(impossible,logic_weaken(local,no),boolean.False));
}

static Theorem preserve_clink(const PathWalkup *w,Symbol x,Symbol y,Theorem points,Theorem before,Theorem exception){
  const PathMap *m=&w->m;
  DefinitionState *s=m->s;
  Symbol op=require_map_clink(s),g=get_thm(points)->x,xy=pair(x,y);
  Theorem xLive=logic_and_left(points),yLive=logic_and_right(points);
  Theorem xData=fol_rewrite(xLive,live_member_law(w,x)),yData=fol_rewrite(yLive,live_member_law(w,y));
  Theorem cases=fol_rewrite(before,opened(op,m->m,xy));
  Symbol backward=eq_value(step(m,NODE,y),x),forward=eq_value(step(m,FACE,x),y);
  cases=fol_align_conclusion(cases,term(boolean.Or,backward,forward));
  Symbol nodeCase=both(g,backward),faceCase=both(g,forward);
  Theorem oldN=logic_and_right(logic_assume(nodeCase)),oldF=logic_and_right(logic_assume(faceCase));
  Theorem nSkips=moved_test(w->cut,oldN,logic_weaken(nodeCase,logic_and_right(xData)));
  Theorem fSkips=moved_test(w->cut,oldF,logic_weaken(faceCase,logic_and_right(yData)));
  Theorem nIn=logic_weaken(nodeCase,yLive),fIn=logic_weaken(faceCase,xLive);
  Theorem n,f;
  if(w->kind==NODE){
    Theorem ordinary=skip_exception_from_product(w,y,logic_weaken(nodeCase,logic_and_left(yData)),logic_weaken(nodeCase,exception),0);
    n=coupled_same(w,y,nIn,ordinary,nSkips);
  }else n=plain_skip(w,NODE,y,nIn,nSkips,false);
  if(w->kind==FACE){
    Theorem ordinary=skip_exception_from_product(w,x,logic_weaken(faceCase,logic_and_left(xData)),logic_weaken(faceCase,exception),oldF);
    f=coupled_same(w,x,fIn,ordinary,fSkips);
  }else f=plain_skip(w,FACE,x,fIn,fSkips,false);
  Theorem left=logic_or_intro(chain(n,oldN),eq_value(at(m,w->p[FACE],x),y),false);
  Theorem right=logic_or_intro(chain(f,oldF),eq_value(at(m,w->p[NODE],y),x),true);
  return fol_rewrite_reverse(logic_or_cases(cases,left,right),opened(op,w->h,xy));
}

static Theorem exceptional_node(const PathWalkup *w,Theorem live,Theorem noFixed){
  const PathMap *m=&w->m;
  Symbol g=get_thm(live)->x,c=w->cut,x=step(m,FACE,c),n=step(m,NODE,c),old=step(m,NODE,x);
  Symbol t0=eq_value(n,c),t1=eq_value(step(m,EDGE,old),c),t2=eq_value(old,c);
  Symbol substitute=step(m,NODE,step(m,FACE,c)),nested=ite(t2,substitute,old);
  Theorem step=at_step(w,x,live,NODE);
  Theorem test=logic_and_right(logic_and_right(products_at(m,c,logic_weaken(g,w->cutIn))));
  Theorem first=four_color_walkup_choose(t0,old,ite(t1,n,nested),false,noFixed);
  Theorem second=four_color_walkup_choose(t1,n,nested,true,test);
  return chain(chain(step,first),second);
}

static Theorem face_cut_nonfixed(const PathWalkup *w,Symbol x,Theorem in,Theorem old,Theorem xNotCut){
  const PathMap *m=&w->m;
  Symbol g=get_thm(in)->x,c=w->cut,test=eq_value(step(m,FACE,c),c),local=both(g,test);
  Theorem fSame=chain(logic_weaken(local,old),logic_eq_symmetry(logic_and_right(logic_assume(local))));
  Symbol body=at(m,ctx_lift(m->p[EDGE]),at(m,ctx_lift(m->p[NODE]),context.Bvar0));
  Theorem unfold=fol_object_congruence(fSame,body);
  Theorem left=logic_and_right(logic_and_right(products_at(m,x,logic_weaken(local,in))));
  Theorem right=logic_and_right(logic_and_right(products_at(m,c,logic_weaken(local,w->cutIn))));
  Theorem same=chain(chain(logic_eq_symmetry(left),unfold),right);
  return reject(test,contradict(same,logic_weaken(local,xNotCut),boolean.False));
}

static Theorem exceptional_face(const PathWalkup *w,Symbol x,Theorem live,Theorem nodeNotFixed,Theorem oldToCut){
  const PathMap *m=&w->m;
  Symbol c=w->cut,old=step(m,FACE,x),f=step(m,FACE,c),t0=eq_value(f,c),t1=eq_value(step(m,NODE,old),c),t2=eq_value(old,c);
  Theorem typed=fol_rewrite(live,live_member_law(w,x));
  Theorem noFixed=face_cut_nonfixed(w,x,logic_and_left(typed),oldToCut,logic_and_right(typed));
  Theorem node=fol_object_congruence(oldToCut,at(m,ctx_lift(m->p[NODE]),context.Bvar0));
  Theorem noNode=moved_test(c,node,nodeNotFixed);
  Symbol replacement=step(m,FACE,step(m,EDGE,c)),nested=ite(t2,replacement,old);
  Theorem first=four_color_walkup_choose(t0,old,ite(t1,f,nested),false,noFixed);
  Theorem second=four_color_walkup_choose(t1,f,nested,false,noNode);
  Theorem third=four_color_walkup_choose(t2,replacement,old,true,oldToCut);
  return chain(chain(chain(at_step(w,x,live,FACE),first),second),third);
}

static Theorem set_fact(DefinitionState *s,const char *name,Symbol a,Symbol b,Symbol g){
  const SetTheoryChallenge *c=set_theory_challenge(name);
  Theorem rule=proof_equation(require_set_theory_theorem(s,c)),d=opened(require_set_theory_challenge(s,c),X,Y);
  if(get_thm(rule)->f!=get_thm(d)->out)rule=proof_trans(rule,fol_equal(get_thm(rule)->f,get_thm(d)->out));
  return truth(g,proof_template_instantiate(proof_trans(rule,d),a,b));
}

static Theorem not_equal_outside(Symbol a,Symbol b,Symbol set,Theorem in,Theorem out){
  Symbol g=get_thm(in)->x,test=eq_value(a,b),trial=both(g,test);
  Theorem there=move_point(set,logic_weaken(trial,in),logic_and_right(logic_assume(trial)));
  return reject(test,contradict(there,logic_weaken(trial,out),boolean.False));
}

static Theorem source_dart(Symbol x,Symbol from,Symbol carrier,Theorem subset,Theorem in){
  Symbol g=get_thm(in)->x;
  return apply(apply(truth(g,set_subset_eliminate(x,from,carrier)),logic_weaken(g,subset)),in);
}

static Theorem path_live(const PathWalkup *w,Symbol x,Symbol range,Theorem subset,Theorem in,Theorem cutAbsent){
  Symbol g=get_thm(in)->x;
  Theorem typed=source_dart(x,range,w->m.d,subset,in);
  Theorem noCut=not_equal_outside(x,w->cut,range,in,logic_weaken(g,cutAbsent));
  return fol_rewrite_reverse(bool_implications_conjoin(typed,noCut),live_member_law(w,x));
}

static Theorem list_ordinal(DefinitionState *s,Symbol n,Theorem natural){
  Symbol op=require_natural(s);
  return logic_and_left(fol_rewrite(natural,opened(op,n,n)));
}

static Theorem natural_index(DefinitionState *s,Symbol n,Symbol i,Theorem natural,Theorem bound){
  return apply(set_fact(s,"nat-member",n,i,get_thm(bound)->x),bool_implications_conjoin(natural,bound));
}

static Theorem actual_successor(DefinitionState *s,Symbol n,Theorem natural){
  Symbol g=get_thm(natural)->x,next=require_natural_successor(s),succ=require_successor(s);
  const DefinitionChallenge *c=arithmetic_challenge("to-nat-identity");
  Theorem t=proof_equation(require_arithmetic_theorem(s,c)),d=opened(definition_require(s,&c->recipe),X,Y);
  t=proof_trans(t,d);
  Theorem eq=apply(truth(g,proof_template_instantiate(t,n,Y)),natural);
  Theorem raw=truth(g,eq_introduce(opened(next,n,n)));
  return chain(raw,fol_object_congruence(eq,unary(succ,context.Bvar0)));
}

typedef struct {
  const PathWalkup *v;
  Symbol head,tail,w,size,sizeT,len,list,range,succ;
  Theorem consNormal;
} ConsecutivePath;

static Theorem path_index(const ConsecutivePath *p,Symbol word,Symbol i,Theorem bound){
  DefinitionState *s=p->v->m.s;
  Symbol g=get_thm(bound)->x,norm=unary(p->list,word);
  Theorem lenEq=list_fact(s,"list-length-normalized",word,Y,g);
  Theorem normBound=move_set(i,bound,logic_eq_symmetry(lenEq));
  return list_index_range(s,norm,i,list_fact(s,"to-list-valid",word,Y,g),normBound);
}

static Theorem path_target_in_tail(const ConsecutivePath *p,Symbol i,Theorem first,Theorem second){
  const PathMap *m=&p->v->m;
  DefinitionState *s=m->s;
  Symbol g=get_thm(first)->x,n=p->size,nT=p->sizeT,j=unary(p->succ,i),norm=unary(p->list,p->w);
  Theorem nNat=list_fact(s,"list-length-natural",p->w,Y,g),tNat=list_fact(s,"list-length-natural",p->tail,Y,g);
  Theorem iNat=natural_index(s,n,i,nNat,first);
  Theorem size=truth(g,eq_introduce(list_equation(s,"list-cons-length",p->head,p->tail)));
  size=chain(size,actual_successor(s,nT,tNat));
  Theorem relative=move_set(j,second,size);
  Theorem ord=bool_implications_conjoin(list_ordinal(s,i,iNat),list_ordinal(s,nT,tNat));
  Theorem reduced=apply(set_fact(s,"ordinal-successor-comparison",i,nT,g),ord);
  Theorem bound=rewrite(relative,reduced);
  Theorem in=path_index(p,p->tail,i,bound);
  Theorem normal=fol_object_congruence(logic_weaken(g,p->consNormal),at(m,context.Bvar0,ctx_lift(j)));
  Theorem row=apply(list_fact(s,"list-cons-tail-value",pair(p->head,p->tail),i,g),bound);
  Theorem view=logic_eq_symmetry(chain(normal,row));
  return fol_align_conclusion(move_point(unary(p->range,unary(p->list,p->tail)),in,view),
    set_in(at(m,norm,j),unary(p->range,unary(p->list,p->tail))));
}

Symbol four_color_clink_body(DefinitionState *s,Symbol map){
  return term(require_map_clink(s),ctx_lift(map),context.Bvar0);
}

static Theorem preserve_path(const PathWalkup *v,Symbol head,Symbol tail,Theorem cover,Theorem cutAbsent,
    Theorem path,Theorem exception){
  const PathMap *m=&v->m;
  DefinitionState *s=m->s;
  Symbol w=term(require_list_cons(s),head,tail),g=v->g,op=require_map_clink_path(s),pathOp=require_list_path(s);
  ConsecutivePath p={.v=v,.head=head,.tail=tail,.w=w,.len=require_list_length(s),
    .list=require_to_list(s),.range=require_function_image(s),.succ=require_successor(s)};
  p.size=unary(p.len,w);p.sizeT=unary(p.len,tail);
  p.consNormal=apply(list_fact(s,"to-list-identity",w,Y,g),list_fact(s,"list-cons-valid",head,tail,g));
  Theorem pathDef=opened(op,v->h,w);
  Theorem expanded=opened(pathOp,w,four_color_clink_body(s,v->h));
  Symbol q=get_thm(expanded)->f,i=fol_witness(q,false),j=unary(p.succ,i),norm=unary(p.list,w);
  Symbol a=at(m,norm,i),b=at(m,norm,j),local=both(g,both(set_in(i,p.size),set_in(j,p.size)));
  Theorem adjacent=logic_and_right(logic_assume(local)),first=logic_and_left(adjacent),second=logic_and_right(adjacent);
  Theorem oldDef=opened(op,m->m,w),old=fol_rewrite(logic_weaken(local,path),oldDef);
  Theorem rows=fol_rewrite(old,opened(pathOp,w,four_color_clink_body(s,m->m)));
  Theorem link=apply(fol_all_eliminate(rows,i),adjacent);
  Symbol image=unary(p.range,norm);
  Theorem xIn=path_index(&p,w,i,first),yIn=path_index(&p,w,j,second);
  Theorem xLive=path_live(v,a,image,cover,xIn,cutAbsent),yLive=path_live(v,b,image,cover,yIn,cutAbsent);
  Theorem localData=bool_implications_conjoin(bool_implications_conjoin(xLive,yLive),link);
  if(v->kind!=EDGE){
    Theorem there=path_target_in_tail(&p,i,first,second);
    Symbol area=unary(p.range,unary(p.list,tail));
    Theorem deny=not_equal_outside(b,v->problem,area,there,logic_weaken(local,exception));
    localData=bool_implications_conjoin(localData,deny);
  }
  Theorem law=fact(s,clink_steps[v->kind],pair(m->m,v->cut),pair(a,b),local);
  Theorem row=apply(law,bool_implications_conjoin(logic_weaken(local,v->base),localData));
  Theorem all=fol_all_intro(q,logic_curry(row));
  return fol_rewrite_reverse(fol_rewrite_reverse(all,expanded),pathDef);
}

Theorem four_color_walkup_path(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool products=!strcmp(name,"map-rotation-products");
  bool inverse_face=!strcmp(name,"map-face-inverse-normalized");
  bool inverse=inverse_face||!strcmp(name,"map-node-inverse-normalized");
  bool nException=!strcmp(name,"map-walkup-n-path-predecessor"),fException=!strcmp(name,"map-walkup-f-path-bypass");
  bool nUnchanged=!strcmp(name,"map-walkup-n-path-unchanged");
  unsigned kind=products||inverse?EDGE:name[11]=='e'?EDGE:name[11]=='n'?NODE:FACE;
  bool normalized=!strcmp(name,normalized_values[kind]),point=!strcmp(name,clink_steps[kind]);
  bool path=!products&&!inverse&&!nException&&!fException&&!nUnchanged&&!normalized&&!point;
  if(products)(void)four_color_finitary_fact(s,"map-cycle-valid",X,Y);
  if(inverse)(void)four_color_finitary_fact(s,"map-inverse-values",X,Y);
  if(normalized)(void)four_color_finitary_fact(s,raw_values[kind],X,Y);
  if(point||nException||fException||nUnchanged){
    (void)four_color_finitary_fact(s,normalized_values[kind],X,Y);
    (void)four_color_finitary_fact(s,"delete-dart-carrier-member",X,Y);
    if(kind!=EDGE)(void)four_color_finitary_fact(s,"map-rotation-products",X,Y);
  }
  if(path){
    (void)four_color_finitary_fact(s,clink_steps[kind],X,Y);
    (void)four_color_finitary_fact(s,"delete-dart-carrier-member",X,Y);
    const char *laws[]={"to-list-valid","to-list-identity","list-length-normalized","list-length-valid",
      "list-cons-valid","list-cons-length","list-length-natural","list-cons-tail-value"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)list_truth(s,laws[i],X,Y);
    if(kind!=EDGE){
      (void)set_fact(s,"nat-member",X,Y,boolean.True);
      (void)set_fact(s,"ordinal-successor-comparison",X,Y,boolean.True);
      (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
    }
  }
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},
    {require_map_face(s),0,1},{require_graph_apply(s),0,2},{require_is_finite_map(s),0,1},
    {require_to_finite_map(s),0,1},{require_map_walkup_edge(s),0,2},{require_map_walkup_node(s),0,2},
    {require_map_walkup_face(s),0,2},{require_delete_dart_carrier(s),0,2},{require_map_cycle_once(s),0,1},
    {require_map_clink(s),0,2},{require_map_clink_path(s),0,2},{require_list_path(s),2,2},
    {require_list_cons(s),0,2},{require_to_list(s),0,1},{require_list_length(s),0,1},
    {require_natural(s),0,1},{require_successor(s),0,1},{require_natural_successor(s),0,1},{require_function_image(s),0,1},
    {require_inverse(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(law.x),out;
  if(products)out=rotation_products(s,input);
  else if(inverse)out=inverse_normalized(s,input,inverse_face);
  else{
    Theorem base=logic_and_left(input),data=logic_and_right(input);
    Symbol m=nException||path?X:p0(X),c=nException?Y:path?p0(Y):p1(X);
    PathWalkup w=path_walkup(s,m,c,kind,base);
    if(normalized)out=normalized_step_laws(&w,Y,data);
    else if(nException)out=exceptional_node(&w,logic_and_left(data),logic_and_right(data));
    else if(fException){
      Theorem orig=logic_and_left(data);
      out=exceptional_face(&w,Y,logic_and_left(orig),logic_and_right(orig),logic_and_right(data));
    }else if(nUnchanged){
      Theorem live=logic_and_left(data),tests=logic_and_right(data);
      Theorem member=logic_and_left(fol_rewrite(live,live_member_law(&w,Y)));
      Theorem ordinary=skip_exception_from_product(&w,Y,member,logic_and_left(tests),0);
      out=coupled_same(&w,Y,live,ordinary,logic_and_right(tests));
    }else if(point){
      Theorem old=kind==EDGE?data:logic_and_left(data);
      out=preserve_clink(&w,p0(Y),p1(Y),logic_and_left(old),logic_and_right(old),kind==EDGE?0:logic_and_right(data));
    }else{
      Theorem old=kind==EDGE?data:logic_and_left(data),checks=logic_and_right(old);
      out=preserve_path(&w,p0(p1(Y)),p1(p1(Y)),logic_and_left(old),logic_and_left(checks),logic_and_right(checks),
        kind==EDGE?0:logic_and_right(data));
    }
  }
  out=fol_align_conclusion(out,law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,out);
}
