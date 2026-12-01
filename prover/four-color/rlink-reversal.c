#include "internal.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/masks.h"
#include "definitions/functions.h"
#include "definitions/set-theory.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/sets/algebra.h"
#include "prover/sets/basic.h"
#include "prover/sets/theorems.h"

#include <string.h>

static Symbol pair(Symbol x,Symbol y){return term(boolean.Pair,x,y);}
static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}
static Theorem exact(Symbol g,Theorem law){return truth(g,eq_introduce(law));}
static Theorem use(Theorem law,Theorem data){return logic_apply(law,fol_align_conclusion(data,view(get_thm(law)->y,boolean.Impl).x));}
static Theorem chain(Theorem first,Theorem second){
  ThmBody a=view(get_thm(first)->y,equality_axioms.Eq),b=view(get_thm(second)->y,equality_axioms.Eq);
  return logic_eq_transitive(first,fol_align_conclusion(second,eq_value(a.y,b.y)));
}
static Theorem rewrite(Theorem data,Theorem eq){return logic_eq_rewrite(fol_align_conclusion(data,view(get_thm(eq)->y,equality_axioms.Eq).x),eq);}
static Theorem moved(Symbol x,Theorem in,Theorem set){return rewrite(in,logic_eq_argument(sets.In,set,x,true));}
static Theorem fact(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){return truth(g,four_color_finitary_fact(s,name,x,y));}
static Theorem list(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){return truth(g,list_truth(s,name,x,y));}
static Theorem set_law(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  const DefinitionChallenge *c=set_theory_challenge(name);
  Symbol op=definition_require(s,&c->recipe);
  Theorem rule=proof_template_instantiate(proof_equation(require_set_theory_theorem(s,c)),x,y);
  return fol_rewrite(truth(g,rule),opened(op,x,y));
}

static Theorem reverse_adjacent(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,n=X,i=Y,succ=require_successor(s),j=unary(succ,i),k=set_bigunion(n);
  Symbol rev=require_color_reverse_index(s),nat=require_natural(s),b=context.Bvar0;
  Theorem size=logic_and_left(input),positions=logic_and_right(input);
  Theorem nonzero=set_member_nonempty(n,i,logic_and_left(positions));
  Theorem numI=use(set_law(s,"nat-member",n,i,g),bool_implications_conjoin(size,logic_and_left(positions)));
  Theorem previous=use(set_law(s,"nat-predecessor",n,Y,g),bool_implications_conjoin(size,nonzero));
  Theorem sizeK=logic_and_left(previous),succN=logic_and_right(previous);
  Theorem iOrd=logic_and_left(fol_rewrite(numI,opened(nat,i,i)));
  Theorem kOrd=logic_and_left(fol_rewrite(sizeK,opened(nat,k,k)));
  Theorem known=use(set_law(s,"ordinal-successor-comparison",i,k,g),bool_implications_conjoin(iOrd,kOrd));
  Theorem iIn=rewrite(moved(j,logic_and_right(positions),logic_eq_symmetry(succN)),known);
  Theorem early=use(fact(s,"color-reverse-index-step",k,i,g),bool_implications_conjoin(sizeK,iIn));
  Theorem late=use(fact(s,"color-reverse-index-translate",k,i,g),bool_implications_conjoin(sizeK,numI));
  Theorem norm=logic_eq_symmetry(succN),moveI=fol_object_congruence(norm,term(rev,b,ctx_lift(i)));
  Theorem moveJ=fol_object_congruence(norm,term(rev,b,ctx_lift(j)));
  Theorem end=fol_object_congruence(logic_eq_symmetry(chain(moveJ,late)),unary(succ,b));
  return chain(chain(moveI,early),end);
}

typedef struct {
  DefinitionState *s;
  Symbol m,w,mirror,normal,n,d,edge,face,at,orbit,link,body,range,mirrorRange,reverse;
  Theorem plain,finite,perm,edgeClosed,cover,oldPath,natural,length,normalLength,mirrorIdentity;
} ReversePath;

static Theorem reverse_live(const ReversePath *p,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x;
  return use(use(truth(g,set_subset_eliminate(x,p->range,p->d)),logic_weaken(g,p->cover)),in);
}

static Theorem reverse_edge_live(const ReversePath *p,Symbol x,Theorem live){
  Symbol g=get_thm(live)->x;
  Theorem rows=fol_rewrite(logic_weaken(g,p->edgeClosed),opened(require_closed_under(p->s),p->d,p->edge));
  return use(fol_all_eliminate(rows,x),live);
}

static Theorem reverse_path_support(const ReversePath *p){
  DefinitionState *s=p->s;
  Symbol g=get_thm(p->cover)->x,b=context.Bvar0,point=set_subset_witness(p->mirrorRange,p->d),h=both(g,set_in(point,p->mirrorRange));
  Symbol image=require_function_image(s),body=term(p->at,ctx_lift(p->edge),b);
  Theorem normalize=fol_object_congruence(logic_weaken(h,p->mirrorIdentity),unary(image,b));
  Theorem range=chain(normalize,fact(s,"ring-mirror-range",p->m,p->w,h));
  Theorem has=moved(point,logic_and_right(logic_assume(h)),range);
  Theorem exists=fol_rewrite(has,set_image_membership(point,p->range,body));
  Symbol x=fol_witness(get_thm(exists)->y,true),e=term(p->at,p->edge,x);
  Theorem data=fol_exists_eliminate(exists),live=reverse_live(p,x,logic_and_left(data));
  Theorem same=fol_align_conclusion(logic_and_right(data),eq_value(point,e));
  Theorem member=rewrite(reverse_edge_live(p,x,live),logic_eq_argument(sets.In,logic_eq_symmetry(same),p->d,false));
  return set_subset_intro(p->mirrorRange,p->d,logic_curry(member));
}

static Theorem reverse_read(const ReversePath *p,Symbol i,Theorem in){
  DefinitionState *s=p->s;
  Symbol g=get_thm(in)->x,b=context.Bvar0;
  Theorem raw=use(fact(s,"ring-mirror-at",pair(p->m,p->w),i,g),in);
  Theorem normalize=fol_object_congruence(logic_weaken(g,p->mirrorIdentity),term(p->at,b,ctx_lift(i)));
  return chain(normalize,raw);
}

static Theorem reverse_step(const ReversePath *p,Symbol x,Symbol y,Theorem link){
  DefinitionState *s=p->s;
  Symbol g=get_thm(link)->x,b=context.Bvar0,m=p->m,e=p->edge,space=pair(p->d,p->face);
  Symbol ex=term(p->at,e,x),ey=term(p->at,e,y),F=require_map_face_orbit(s),fex=term(F,m,ex),fy=term(F,m,y);
  Theorem old=fol_rewrite(link,opened(p->link,m,pair(x,y))),xLive=logic_and_left(old),where=logic_and_right(old);
  Theorem exLive=reverse_edge_live(p,x,xLive);
  Theorem exFace=exact(g,opened(F,m,ex)),yFace=exact(g,opened(F,m,y));
  Theorem raw=moved(y,where,exFace),subset=fact(s,"orbit-subset",space,ex,g);
  Symbol source=term(p->orbit,space,ex);
  Theorem yLive=use(use(truth(g,set_subset_eliminate(y,source,p->d)),subset),raw);
  Theorem change=bool_implications_conjoin(logic_weaken(g,p->finite),bool_implications_conjoin(logic_weaken(g,p->perm),raw));
  Theorem faceSame=use(fact(s,"orbit-equal",space,pair(ex,y),g),change);
  Theorem named=fol_align_conclusion(chain(chain(exFace,faceSame),logic_eq_symmetry(yFace)),eq_value(fex,fy));
  Theorem plain=fol_rewrite(logic_weaken(g,p->plain),opened(require_map_plain(s),m,m));
  Theorem reflect=logic_and_left(use(fol_all_eliminate(plain,y),yLive));
  Theorem face=chain(fol_object_congruence(reflect,term(F,ctx_lift(m),b)),logic_eq_symmetry(named));
  Theorem data=bool_implications_conjoin(reverse_edge_live(p,y,yLive),bool_implications_conjoin(exLive,face));
  return use(fact(s,"map-rlink-ring-from-face-match",m,pair(ey,ex),g),data);
}

static Theorem reverse_path_rows(const ReversePath *p){
  DefinitionState *s=p->s;
  Symbol g=get_thm(p->cover)->x,b=context.Bvar0,path=require_list_path(s),succ=require_successor(s),n=p->n;
  Theorem target=opened(path,p->mirror,p->body),before=fol_rewrite(p->oldPath,opened(path,p->w,p->body));
  Symbol all=get_thm(target)->f,i=fol_witness(all,false),j=unary(succ,i);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),u=term(p->reverse,n,i),v=term(p->reverse,n,j),targetFirst=term(p->at,unary(require_to_list(s),p->mirror),i);
  Theorem supplied=logic_and_right(logic_assume(h)),nat=logic_weaken(h,p->natural),len=logic_weaken(h,p->length);
  Theorem iIn=moved(i,logic_and_left(supplied),len),jIn=moved(j,logic_and_right(supplied),len);
  Theorem uIn=logic_and_right(use(fact(s,"color-reverse-index-bound",n,i,h),bool_implications_conjoin(nat,iIn)));
  Theorem vIn=logic_and_right(use(fact(s,"color-reverse-index-bound",n,j,h),bool_implications_conjoin(nat,jIn)));
  Theorem adjacent=use(fact(s,"ring-reverse-adjacent-index",n,i,h),bool_implications_conjoin(nat,bool_implications_conjoin(iIn,jIn)));
  Theorem sourceLength=logic_weaken(h,p->normalLength);
  Theorem vBound=moved(v,vIn,sourceLength),uBound=moved(unary(succ,v),rewrite(uIn,logic_eq_argument(sets.In,adjacent,n,false)),sourceLength);
  Theorem source=use(fol_all_eliminate(logic_weaken(h,before),v),bool_implications_conjoin(vBound,uBound));
  Symbol x=term(p->at,p->normal,v),y=term(p->at,p->normal,u);
  Theorem read=fol_object_congruence(logic_eq_symmetry(adjacent),term(p->at,ctx_lift(p->normal),b));
  Theorem cast=fol_object_congruence(read,term(p->link,ctx_lift(p->m),pair(ctx_lift(x),b)));
  Theorem rev=reverse_step(p,x,y,rewrite(source,cast));
  Theorem first=logic_eq_symmetry(reverse_read(p,i,iIn)),second=logic_eq_symmetry(reverse_read(p,j,jIn));
  Symbol ex=term(p->at,p->edge,x);
  Theorem begin=fol_object_congruence(first,term(p->link,ctx_lift(p->m),pair(b,ctx_lift(ex))));
  Theorem end=fol_object_congruence(second,term(p->link,ctx_lift(p->m),pair(ctx_lift(targetFirst),b)));
  Theorem step=rewrite(rewrite(rev,begin),end);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(step,row.y))),target);
}

static Theorem reverse_path(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,m=p0(X),w=p1(X),norm=require_to_list(s),range=require_function_image(s),len=require_list_length(s);
  Symbol b=context.Bvar0,normal=unary(norm,w),edge=unary(require_map_edge(s),m),face=unary(require_map_face(s),m),link=require_map_rlink(s);
  Symbol d=unary(require_map_darts(s),m),mirror=term(require_map_mirror_ring(s),m,w);
  Theorem rest=logic_and_right(input),path=logic_and_right(rest),perms=fact(s,"map-permutations",m,Y,g),fields=logic_and_right(perms);
  Theorem shape=fact(s,"ring-mirror-shape",m,w,g);
  ReversePath p={.s=s,.m=m,.w=w,.mirror=mirror,.normal=normal,.n=unary(len,normal),.d=d,.edge=edge,.face=face,
    .at=require_graph_apply(s),.orbit=require_finite_orbit(s),.link=link,.body=term(link,ctx_lift(m),b),.range=unary(range,normal),
    .mirrorRange=unary(range,unary(norm,mirror)),.reverse=require_color_reverse_index(s),
    .plain=logic_and_left(rest),.finite=logic_and_left(perms),.perm=logic_and_right(logic_and_right(fields)),
    .edgeClosed=use(fact(s,"permutation-closed-carrier",d,edge,g),logic_and_left(fields)),.cover=logic_and_left(path),.oldPath=logic_and_right(path),
    .natural=list(s,"list-length-natural",normal,Y,g),.length=logic_and_right(shape),.normalLength=list(s,"list-length-normalized",w,Y,g),
    .mirrorIdentity=use(list(s,"to-list-identity",mirror,Y,g),logic_and_left(shape))};
  return bool_implications_conjoin(reverse_path_support(&p),reverse_path_rows(&p));
}

#include "rlink-mirror-word.inc"

Theorem four_color_rlink_reversal(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool adjacent=!strcmp(name,"ring-reverse-adjacent-index");
  bool append=!strcmp(name,"ring-mirror-snoc");
  if(append){
    const char *const facts[]={"ring-mirror-at","ring-mirror-shape","ring-reverse-index-involution","color-reverse-index-last",
      "color-reverse-index-bound","color-reverse-index-translate"};
    for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
    const char *const lists[]={"list-length-natural","list-length-normalized","to-list-identity","list-snoc-valid","list-snoc-length",
      "list-snoc-last","list-snoc-old-value","list-cons-valid","list-cons-length","list-cons-head","list-cons-tail-value"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    const char *const setNames[]={"nat-member","nat-predecessor","ordinal-successor-comparison","nat-successor","successor-membership"};
    for(unsigned i=0;i<sizeof(setNames)/sizeof(*setNames);++i)(void)require_set_theory_theorem(s,set_theory_challenge(setNames[i]));
    (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
  }else if(adjacent){
    const char *const facts[]={"color-reverse-index-step","color-reverse-index-translate"};
    for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
    const char *const rules[]={"nat-member","nat-predecessor","ordinal-successor-comparison"};
    for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)require_set_theory_theorem(s,set_theory_challenge(rules[i]));
  }else{
    const char *const facts[]={"ring-reverse-adjacent-index","ring-mirror-at","ring-mirror-range","ring-mirror-shape","color-reverse-index-bound",
      "map-rlink-ring-from-face-match","map-permutations","permutation-closed-carrier","orbit-equal","orbit-subset"};
    for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
    const char *const lists[]={"list-length-natural","list-length-normalized","to-list-identity"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  }
  FolOperator ops[]={{require_natural(s),0,1},{require_ordinal(s),0,1},{require_successor(s),0,1},
    {require_color_reverse_index(s),0,2},{require_is_finite_map(s),0,1},{require_map_plain(s),0,1},{require_map_darts(s),0,1},
    {require_map_edge(s),0,1},{require_map_face(s),0,1},{require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},
    {require_graph_apply(s),0,2},{require_map_rlink(s),0,2},{require_list_path(s),2,2},{require_map_mirror_ring(s),0,2},
    {require_to_list(s),0,1},{require_list_length(s),0,1},{require_is_list(s),0,1},{require_function_image(s),0,1},
    {require_finite(s),0,1},{require_permutation_on(s),0,2},{require_closed_under(s),0,2},
    {require_list_snoc(s),0,2},{require_list_cons(s),0,2},{require_natural_successor(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Symbol goal=get_thm(opened(target,X,Y))->f;
  Theorem result;
  if(append)result=logic_close(fol_align_conclusion(mirror_snoc(s),goal));
  else{
    ThmBody rule=view(goal,boolean.Impl);
    Theorem input=logic_assume(rule.x);
    result=fol_align_conclusion(adjacent?reverse_adjacent(s,input):reverse_path(s,input),rule.y);
  }
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
