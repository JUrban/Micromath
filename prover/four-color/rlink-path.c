#include "internal.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/arithmetic.h"
#include "definitions/functions.h"
#include "definitions/set-theory.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/basic.h"
#include "prover/sets/theorems.h"

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}
static Symbol neg(Symbol x){return unary(boolean.Not,x);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}
static Theorem exact(Symbol g,Theorem law){return truth(g,eq_introduce(law));}
static Theorem apply(Theorem law,Theorem in){
  return logic_apply(law,fol_align_conclusion(in,view(get_thm(law)->y,boolean.Impl).x));
}
static Theorem chain(Theorem a,Theorem b){
  ThmBody u=view(get_thm(a)->y,equality_axioms.Eq),v=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(u.y,v.y)));
}
static Theorem rewrite(Theorem proof,Theorem equal){
  return logic_eq_rewrite(fol_align_conclusion(proof,view(get_thm(equal)->y,equality_axioms.Eq).x),equal);
}
static Theorem move_point(Symbol set,Theorem member,Theorem equal){
  return rewrite(member,logic_eq_argument(sets.In,equal,set,false));
}
static Theorem move_set(Symbol point,Theorem member,Theorem equal){
  return rewrite(member,logic_eq_argument(sets.In,equal,point,true));
}
static Theorem list(DefinitionState *s,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,list_truth(s,name,a,b));
}
static Theorem set_law(DefinitionState *s,const char *name,Symbol a,Symbol b,Symbol g){
  const DefinitionChallenge *c=set_theory_challenge(name);
  Theorem t=proof_equation(require_set_theory_theorem(s,c)),meaning=opened(definition_require(s,&c->recipe),X,Y);
  return truth(g,proof_template_instantiate(proof_trans(t,meaning),a,b));
}

typedef struct {
  DefinitionState *s;
  Symbol map,darts,edge,orbit,at,range,link;
  Symbol tail,length,start[2],word[2];
  Theorem sourceRows,sourceRange,typed,sameFace;
} RlinkRetarget;

static Theorem rlink_retarget_cover(const RlinkRetarget *p,Symbol g){
  DefinitionState *s=p->s;
  Symbol range[]={unary(p->range,p->word[0]),unary(p->range,p->word[1])};
  Theorem old=exact(g,list_cons_image(s,p->start[0],p->tail));
  Theorem center=exact(g,list_cons_image(s,p->start[1],p->tail));
  ThmBody unionParts=view(view(get_thm(center)->y,equality_axioms.Eq).y,sets.Union2);
  Symbol witness=set_subset_witness(range[1],p->darts),h=both(g,set_in(witness,range[1]));
  Theorem in=logic_and_right(logic_assume(h));
  Theorem branches=fol_rewrite(move_set(witness,in,logic_weaken(h,center)),set_union2_membership(witness,unionParts.x,unionParts.y));
  ThmBody disj=view(get_thm(branches)->y,boolean.Or);
  Symbol yes=both(h,disj.x),no=both(h,disj.y),first=set_singleton(p->start[0]);
  Theorem equal=fol_rewrite(logic_and_right(logic_assume(yes)),set_singleton_membership(witness,p->start[1]));
  Theorem one=move_point(p->darts,logic_weaken(yes,p->typed),logic_eq_symmetry(equal));
  Theorem tail=logic_or_intro(logic_and_right(logic_assume(no)),set_in(witness,first),true);
  Theorem packed=fol_rewrite_reverse(tail,set_union2_membership(witness,first,unionParts.y));
  Theorem oldRange=move_set(witness,packed,logic_eq_symmetry(logic_weaken(no,old)));
  Theorem inclusion=apply(truth(no,set_subset_eliminate(witness,range[0],p->darts)),logic_weaken(no,p->sourceRange));
  Theorem two=apply(inclusion,oldRange);
  Theorem all=logic_or_cases(branches,one,two);
  return set_subset_intro(range[1],p->darts,logic_curry(fol_align_conclusion(all,set_in(witness,p->darts))));
}

static Theorem rlink_retarget_zero(const RlinkRetarget *p,Symbol i,Theorem row,Theorem zero){
  DefinitionState *s=p->s;
  Symbol g=get_thm(zero)->x,b=context.Bvar0,y=term(p->at,p->tail,i);
  Symbol a=term(p->at,p->word[0],i),c=term(p->at,p->word[1],i);
  Theorem head[2];
  for(unsigned j=0;j<2;++j){
    Theorem changed=fol_object_congruence(zero,term(p->at,ctx_lift(p->word[j]),b));
    head[j]=chain(changed,list(s,"list-cons-head",p->start[j],p->tail,g));
  }
  Theorem shown=fol_rewrite(row,opened(p->link,p->map,pair(a,y)));
  Symbol class=term(p->orbit,ctx_lift(p->map),term(p->at,ctx_lift(p->edge),b));
  Theorem same=chain(chain(fol_object_congruence(head[0],class),logic_weaken(g,p->sameFace)),
    logic_eq_symmetry(fol_object_congruence(head[1],class)));
  Theorem face=move_set(y,logic_and_right(shown),same);
  Theorem typed=move_point(p->darts,logic_weaken(g,p->typed),logic_eq_symmetry(head[1]));
  Theorem shape=opened(p->link,p->map,pair(c,y));
  return fol_rewrite_reverse(fol_align_conclusion(bool_implications_conjoin(typed,face),get_thm(shape)->f),shape);
}

static Theorem rlink_retarget_positive(const RlinkRetarget *p,Symbol i,Theorem on,Theorem row,Theorem positive){
  DefinitionState *s=p->s;Symbol g=get_thm(positive)->x,b=context.Bvar0,n=p->length,j=set_bigunion(i);
  Symbol natural=require_natural(s),ordinal=require_ordinal(s),successor=require_successor(s),succ=unary(successor,j);
  Theorem nNat=list(s,"list-length-natural",p->tail,Y,g);
  Theorem index=apply(set_law(s,"nat-member",n,i,g),bool_implications_conjoin(nNat,on));
  Theorem previous=apply(set_law(s,"nat-predecessor",i,Y,g),bool_implications_conjoin(index,positive));
  Theorem id=logic_and_right(previous);
  Theorem in=logic_or_intro(truth(g,eq_reflexive(j)),set_in(j,j),true);
  Theorem inSucc=rewrite(in,logic_eq_symmetry(set_law(s,"successor-membership",j,j,g)));
  Theorem ji=move_set(j,inSucc,id);
  Theorem nOrd=logic_and_left(fol_rewrite(nNat,opened(natural,n,n)));
  Theorem split=fol_rewrite(nOrd,opened(ordinal,n,n));
  Theorem transitive=fol_rewrite(logic_and_left(split),set_definition(sets.IsTransitiveSet,n,n));
  Theorem jIn=set_theory_transitive_member(n,i,j,transitive,on,ji);
  Theorem value[2];
  for(unsigned k=0;k<2;++k){
    Theorem read=apply(list(s,"list-cons-tail-value",pair(p->start[k],p->tail),j,g),jIn);
    Theorem move=fol_object_congruence(logic_eq_symmetry(id),term(p->at,ctx_lift(p->word[k]),b));
    move=fol_align_conclusion(move,eq_value(term(p->at,p->word[k],i),term(p->at,p->word[k],succ)));
    value[k]=chain(move,read);
  }
  Theorem equal=chain(value[0],logic_eq_symmetry(value[1]));
  Symbol body=term(p->link,ctx_lift(p->map),pair(b,ctx_lift(term(p->at,p->tail,i))));
  return rewrite(row,fol_object_congruence(equal,body));
}

static Theorem rlink_retarget_rows(const RlinkRetarget *p,Symbol all,Symbol g){
  Symbol i=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),test=eq_value(i,boolean.False),no=neg(test),a=both(h,test),b=both(h,no);
  Theorem on=logic_and_right(logic_assume(h)),old=apply(fol_all_eliminate(logic_weaken(h,p->sourceRows),i),on);
  Theorem cases=truth(h,proof_symm(boolean_equation(term(boolean.Or,test,no),boolean.True,1,&test)));
  Theorem head=rlink_retarget_zero(p,i,logic_weaken(a,old),logic_and_right(logic_assume(a)));
  Theorem tail=rlink_retarget_positive(p,i,logic_weaken(b,on),logic_weaken(b,old),logic_and_right(logic_assume(b)));
  head=fol_align_conclusion(head,row.y);tail=fol_align_conclusion(tail,row.y);
  return fol_all_intro(all,logic_curry(logic_or_cases(cases,head,tail)));
}

Theorem four_color_rlink_retarget(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const setsLaws[]={"nat-member","nat-predecessor","successor-membership"};
  const char *const listLaws[]={"list-cons-head","list-cons-tail-value","list-length-natural","to-list-idempotent"};
  for(unsigned i=0;i<sizeof(setsLaws)/sizeof(*setsLaws);++i)(void)set_law(s,setsLaws[i],X,Y,boolean.True);
  for(unsigned i=0;i<sizeof(listLaws)/sizeof(*listLaws);++i)(void)list_truth(s,listLaws[i],X,Y);
  (void)list_cons_image(s,X,Y);
  Symbol path=require_map_rlink_path(s),link=require_map_rlink(s),norm=require_to_list(s),len=require_list_length(s);
  FolOperator ops[]={{path,0,2},{link,0,2},{require_map_darts(s),0,1},{require_map_edge(s),0,1},
    {require_map_face_orbit(s),0,2},{require_graph_apply(s),0,2},{norm,0,1},{len,0,1},
    {require_list_cons(s),0,2},{require_function_image(s),0,1},{require_natural(s),0,1},
    {require_successor(s),0,1},{require_ordinal(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,m=p0(X),old=p0(p1(X)),new=p1(p1(X)),w=unary(norm,Y),cons=require_list_cons(s);
  Theorem given=logic_assume(g),tail=logic_and_right(given);
  Theorem before=fol_rewrite(logic_and_left(tail),opened(path,m,pair(old,Y)));
  RlinkRetarget p={.s=s,.map=m,.darts=unary(require_map_darts(s),m),.edge=unary(require_map_edge(s),m),
    .orbit=require_map_face_orbit(s),.at=require_graph_apply(s),.range=require_function_image(s),.link=link,
    .tail=w,.length=unary(len,w),.start={old,new},.word={term(cons,old,w),term(cons,new,w)},
    .sourceRows=logic_and_right(before),.sourceRange=logic_and_left(before),.typed=logic_and_left(given),.sameFace=logic_and_right(tail)};
  Theorem after=opened(path,m,pair(new,Y));
  ThmBody goal=view(get_thm(after)->f,boolean.And);
  Theorem range=rlink_retarget_cover(&p,g),rows=rlink_retarget_rows(&p,goal.y,g);
  Theorem result=fol_rewrite_reverse(fol_align_conclusion(bool_implications_conjoin(range,rows),goal.out),after);
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

typedef struct {
  DefinitionState *s;
  Symbol map,link,start,tail,word,length,size,at,successor;
  Theorem lengthNatural,sizeNatural,sizeSuccessor,normWord;
} RlinkLinear;

static Theorem linear_under(Symbol g,Theorem law){
  return truth(g,logic_close(law));
}

static Theorem linear_ordinal(const RlinkLinear *p,Symbol n,Theorem natural){
  return logic_and_left(fol_rewrite(natural,opened(require_natural(p->s),n,n)));
}

static Theorem linear_index(const RlinkLinear *p,Symbol i,Theorem natural){
  Symbol g=get_thm(natural)->x,b=context.Bvar0,j=unary(p->successor,i);
  Theorem both=bool_implications_conjoin(linear_ordinal(p,i,natural),
    linear_ordinal(p,p->length,linear_under(g,p->lengthNatural)));
  Theorem compare=apply(set_law(p->s,"ordinal-successor-comparison",i,p->length,g),both);
  Theorem size=fol_object_congruence(linear_under(g,p->sizeSuccessor),set_in(ctx_lift(j),b));
  return chain(size,compare);
}

static Theorem linear_first_bound(const RlinkLinear *p,Symbol i,Theorem second){
  DefinitionState *s=p->s;Symbol g=get_thm(second)->x,j=unary(p->successor,i);
  Theorem in=logic_or_intro(truth(g,eq_reflexive(i)),set_in(i,i),true);
  in=rewrite(in,logic_eq_symmetry(set_law(s,"successor-membership",i,i,g)));
  Theorem ordinal=linear_ordinal(p,p->size,linear_under(g,p->sizeNatural));
  Theorem split=fol_rewrite(ordinal,opened(require_ordinal(s),p->size,p->size));
  Theorem transitive=fol_rewrite(logic_and_left(split),set_definition(sets.IsTransitiveSet,p->size,p->size));
  return set_theory_transitive_member(p->size,j,i,transitive,second,in);
}

static Theorem linear_natural_member(const RlinkLinear *p,Symbol n,Symbol i,Theorem natural,Theorem bounded){
  Symbol g=get_thm(bounded)->x;
  return apply(set_law(p->s,"nat-member",n,i,g),bool_implications_conjoin(linear_under(g,natural),bounded));
}

/* At each admissible index, normalize the containing word and shift its second read. */
static Theorem linear_row(const RlinkLinear *p,Symbol i,Theorem bounded,Symbol row){
  DefinitionState *s=p->s;Symbol g=get_thm(bounded)->x,b=context.Bvar0,j=unary(p->successor,i);
  Theorem value=apply(list(s,"list-cons-tail-value",pair(p->start,p->tail),i,g),bounded);
  Symbol rawTail=view(p->tail,require_to_list(s)).x;
  Theorem tailFixed=list(s,"to-list-idempotent",rawTail,Y,g);
  value=chain(value,fol_object_congruence(tailFixed,term(p->at,b,ctx_lift(i))));
  Theorem first=fol_object_congruence(linear_under(g,p->normWord),term(p->at,b,ctx_lift(i)));
  Theorem next=fol_object_congruence(linear_under(g,p->normWord),term(p->at,b,ctx_lift(j)));
  next=chain(next,value);
  Symbol before=term(p->at,p->word,i),after=term(p->at,p->tail,i);
  Symbol predicate=term(p->link,p->map,pair(before,after));
  Theorem unfolded=fol_equal(row,
    term(p->link,p->map,pair(term(p->at,unary(require_to_list(s),p->word),i),term(p->at,unary(require_to_list(s),p->word),j))));
  Theorem equal=fol_object_congruence(first,term(p->link,ctx_lift(p->map),pair(b,ctx_lift(term(p->at,unary(require_to_list(s),p->word),j)))));
  Theorem finish=fol_object_congruence(next,term(p->link,ctx_lift(p->map),pair(ctx_lift(before),b)));
  return fol_align_conclusion(chain(chain(exact(g,unfolded),equal),finish),eq_value(row,predicate));
}

static Theorem linear_transfer(const RlinkLinear *p,Symbol oldRows,Symbol newRows,bool forward){
  Symbol g=both(boolean.True,oldRows),i=fol_witness(newRows,false);
  ThmBody goal=view(get_thm(fol_evaluate(i,fol_body(newRows,false)))->f,boolean.Impl);
  Symbol h=both(g,goal.x);
  Theorem given=logic_and_right(logic_assume(h)),tailBound,newBound;
  if(forward){
    Theorem first=logic_and_left(given),next=logic_and_right(given);
    Theorem natural=linear_natural_member(p,p->size,i,p->sizeNatural,first);
    tailBound=rewrite(next,linear_index(p,i,natural));
    newBound=tailBound;
  }else{
    tailBound=given;
    Theorem natural=linear_natural_member(p,p->length,i,p->lengthNatural,tailBound);
    Theorem next=rewrite(tailBound,logic_eq_symmetry(linear_index(p,i,natural)));
    newBound=bool_implications_conjoin(linear_first_bound(p,i,next),next);
  }
  Theorem source=apply(fol_all_eliminate(logic_extract(h,oldRows),i),newBound);
  Theorem equal=linear_row(p,i,tailBound,forward?goal.y:get_thm(source)->y);
  Theorem target=rewrite(source,forward?logic_eq_symmetry(equal):equal);
  return logic_curry(fol_all_intro(newRows,logic_curry(fol_align_conclusion(target,goal.y))));
}

Theorem four_color_rlink_linear(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"nat-member","ordinal-successor-comparison","successor-membership"};
  const char *const lists[]={"to-list-idempotent","to-list-identity","list-cons-tail-value","list-cons-length",
    "list-cons-valid","list-length-natural"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)set_law(s,laws[i],X,Y,boolean.True);
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  const DefinitionChallenge *toNat=arithmetic_challenge("to-nat-identity");
  Theorem arithmetic=proof_equation(require_arithmetic_theorem(s,toNat));
  arithmetic=proof_trans(arithmetic,opened(definition_require(s,&toNat->recipe),X,Y));
  Symbol path=require_map_rlink_path(s),linear=require_list_path(s),link=require_map_rlink(s),norm=require_to_list(s);
  Symbol len=require_list_length(s),cons=require_list_cons(s),successor=require_successor(s),next=require_natural_successor(s);
  FolOperator ops[]={{path,0,2},{linear,2,2},{link,0,2},{norm,0,1},{len,0,1},{cons,0,2},
    {successor,0,1},{next,0,1},{require_natural(s),0,1},{require_ordinal(s),0,1},{require_to_nat(s),0,1},
    {require_graph_apply(s),0,2},{require_map_darts(s),0,1},{require_function_image(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Symbol g=boolean.True,b=context.Bvar0,a=p0(Y),t=unary(norm,p1(Y)),n=unary(len,t),w=term(cons,a,t),size=unary(len,w);
  Theorem nNatural=list(s,"list-length-natural",t,Y,g),sizeNatural=list(s,"list-length-natural",w,Y,g);
  Theorem typed=list(s,"list-cons-valid",a,t,g);
  Theorem word=apply(list(s,"to-list-identity",w,Y,g),typed);
  Theorem normal=apply(truth(g,proof_template_instantiate(arithmetic,n,Y)),nNatural);
  Theorem succ=chain(exact(g,opened(next,n,n)),fol_object_congruence(normal,unary(successor,b)));
  Theorem sizeSuccessor=chain(list(s,"list-cons-length",a,t,g),succ);
  RlinkLinear p={.s=s,.map=X,.link=link,.start=a,.tail=t,.word=w,.length=n,.size=size,.at=require_graph_apply(s),
    .successor=successor,.lengthNatural=nNatural,.sizeNatural=sizeNatural,.sizeSuccessor=sizeSuccessor,.normWord=word};
  Theorem mapPath=opened(path,X,Y),listPath=opened(linear,w,term(link,ctx_lift(X),b));
  ThmBody mapFields=view(get_thm(mapPath)->f,boolean.And);
  Symbol linearRows=get_thm(listPath)->f;
  Theorem forward=linear_transfer(&p,mapFields.y,linearRows,true),backward=linear_transfer(&p,linearRows,mapFields.y,false);
  Theorem equal=logic_equivalence(forward,backward);
  Theorem compared=logic_close(fol_align_conclusion(equal,eq_value(mapFields.y,linearRows)));
  Theorem rowEquality=eq_eliminate(proof_as_application(compared,equality_axioms.Eq,mapFields.y,linearRows));
  Theorem fields=proof_congruence(boolean.And,proof_refl(mapFields.x),rowEquality);
  Theorem combined=proof_congruence(boolean.And,proof_refl(mapFields.x),proof_symm(listPath));
  Theorem result=proof_trans(proof_trans(mapPath,fields),combined);
  Symbol goal=get_thm(opened(target,X,Y))->f;
  Theorem aligned=logic_close(fol_align_conclusion(exact(g,result),goal));
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,aligned);
}
