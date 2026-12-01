#include <string.h>
#include "internal.h"
#include "definitions/arithmetic.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/snip.h"
#include "definitions/functions.h"
#include "definitions/auxiliary.h"
#include "definitions/set-theory.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/sets/algebra.h"
#include "prover/sets/basic.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"

typedef struct {
  DefinitionState *s;
  Symbol target,map,start,darts,orbit,edge,at,len,norm,range,cons,snoc,last,listPath,link,mapList;
  Symbol prefix,prefixOf,inj,body,faceBody,nat,succ;
} RlinkShortening;

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol neg(Symbol a){return unary(boolean.Not,a);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}
static Theorem exact(Symbol g,Theorem law){return truth(g,eq_introduce(law));}
static Theorem list(const RlinkShortening *v,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,list_truth(v->s,name,a,b));
}
static Theorem fact(const RlinkShortening *v,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,four_color_finitary_fact(v->s,name,a,b));
}
static Theorem set_law(const RlinkShortening *v,const char *name,Symbol a,Symbol b,Symbol g){
  const DefinitionChallenge *c=set_theory_challenge(name);
  Theorem t=proof_equation(require_set_theory_theorem(v->s,c));
  t=proof_trans(t,opened(definition_require(v->s,&c->recipe),X,Y));
  return truth(g,proof_template_instantiate(t,a,b));
}
static Theorem arithmetic(const RlinkShortening *v,const char *name,Symbol a,Symbol b,Symbol g){
  const DefinitionChallenge *c=arithmetic_challenge(name);
  Theorem t=proof_equation(require_arithmetic_theorem(v->s,c));
  t=proof_trans(t,opened(definition_require(v->s,&c->recipe),X,Y));
  return truth(g,proof_template_instantiate(t,a,b));
}
static Theorem apply(Theorem law,Theorem in){
  return logic_apply(law,fol_align_conclusion(in,view(get_thm(law)->y,boolean.Impl).x));
}
static Theorem chain(Theorem a,Theorem b){
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(x.y,y.y)));
}
static Theorem rewrite(Theorem proof,Theorem equal){
  return logic_eq_rewrite(fol_align_conclusion(proof,view(get_thm(equal)->y,equality_axioms.Eq).x),equal);
}
static Theorem move_set(Symbol x,Theorem proof,Theorem equal){
  return rewrite(proof,logic_eq_argument(sets.In,equal,x,true));
}
static Symbol word(const RlinkShortening *v,Symbol tail){return term(v->cons,v->start,tail);}
static Symbol image(const RlinkShortening *v,Symbol w){return unary(v->range,unary(v->norm,w));}
static Symbol classes(const RlinkShortening *v,Symbol w){return term(v->mapList,w,v->faceBody);}
static Symbol face(const RlinkShortening *v,Symbol x){return term(v->orbit,v->map,x);}
static Symbol last(const RlinkShortening *v,Symbol w){return term(v->last,w,v->start);}
static Symbol nonempty(const RlinkShortening *v,Symbol w){return set_in(boolean.False,unary(v->len,w));}

static Theorem subset_in(Symbol from,Symbol to,Symbol x,Theorem sub,Theorem in){
  Symbol g=get_thm(in)->x;
  return apply(apply(truth(g,set_subset_eliminate(x,from,to)),logic_weaken(g,sub)),in);
}
static Theorem subset_chain(Symbol from,Symbol middle,Symbol to,Theorem first,Theorem second){
  Symbol g=get_thm(first)->x;
  return apply(truth(g,set_subset_transitive(from,middle,to)),bool_implications_conjoin(first,logic_weaken(g,second)));
}
static Theorem word_normal(const RlinkShortening *v,Symbol w,Theorem typed){
  return apply(list(v,"to-list-identity",w,Y,get_thm(typed)->x),typed);
}
static Theorem short_equal_true(Symbol a,Symbol b,Theorem aTrue,Theorem bTrue){
  Symbol g=get_thm(aTrue)->x;
  Theorem first=logic_curry(fol_align_conclusion(logic_weaken(both(g,a),bTrue),b));
  Theorem second=logic_curry(fol_align_conclusion(logic_weaken(both(g,b),aTrue),a));
  return logic_equivalence(first,second);
}

static Theorem short_read_link(const RlinkShortening *v,Symbol x,Symbol y){
  Symbol args=pair(x,y);
  Theorem round=ite_round_definition(ctx_let(args,v->body)),actual=fol_evaluate(args,v->body);
  return proof_trans(proof_trans(round,fol_equal(get_thm(round)->f,get_thm(actual)->out)),actual);
}

static Theorem short_cons_nonzero(const RlinkShortening *v,Symbol p,Symbol g){
  Symbol z=boolean.False,next=require_natural_successor(v->s),n=unary(v->len,p),a=unary(v->len,word(v,p));
  Theorem size=list(v,"list-cons-length",v->start,p,g);
  Theorem after=truth(g,proof_symm(four_color_zero_successor_member(v->s,n)));
  after=fol_align_conclusion(after,set_in(z,unary(next,n)));
  Theorem member=move_set(z,after,logic_eq_symmetry(size));
  return set_member_nonempty(a,z,member);
}

static Theorem short_cons_size(const RlinkShortening *v,Symbol p,Symbol g){
  Symbol b=context.Bvar0,n=unary(v->len,p),op=require_natural_successor(v->s);
  Theorem nat=list(v,"list-length-natural",p,Y,g);
  Theorem fixed=apply(arithmetic(v,"to-nat-identity",n,Y,g),nat);
  Theorem step=chain(exact(g,opened(op,n,n)),fol_object_congruence(fixed,unary(v->succ,b)));
  return chain(list(v,"list-cons-length",v->start,p,g),step);
}

static Theorem short_image_snoc(const RlinkShortening *v,Symbol p,Symbol x,Symbol g){
  Symbol w=term(v->snoc,p,x),b=context.Bvar0;
  Theorem normal=word_normal(v,w,list(v,"list-snoc-valid",p,x,g));
  return chain(fol_object_congruence(normal,unary(v->range,b)),list(v,"list-snoc-image",p,x,g));
}

static Theorem short_snoc_range(const RlinkShortening *v,Symbol p,Symbol x,Symbol big,Theorem prefix,Theorem terminal){
  Symbol g=get_thm(prefix)->x,b=context.Bvar0,single=set_singleton(x);
  Theorem one=apply(truth(g,set_singleton_subset_member(x,big)),terminal);
  Theorem combined=apply(truth(g,set_union_subset(image(v,p),single,big)),bool_implications_conjoin(prefix,one));
  Theorem expanded=short_image_snoc(v,p,x,g);
  return rewrite(combined,fol_object_congruence(logic_eq_symmetry(expanded),set_subset(b,ctx_lift(big))));
}

static Theorem short_snoc_parts(const RlinkShortening *v,Symbol p,Symbol x,Theorem cover,Theorem *terminal){
  Symbol g=get_thm(cover)->x,b=context.Bvar0,big=v->darts;
  Symbol before=image(v,p),single=set_singleton(x),combined=set_union2(before,single);
  Theorem swapped=rewrite(cover,fol_object_congruence(short_image_snoc(v,p,x,g),set_subset(b,ctx_lift(big))));
  Theorem prefix=truth(g,set_union_inclusion(before,single,false)),end=truth(g,set_union_inclusion(before,single,true));
  Theorem contains=subset_chain(single,combined,big,end,swapped);
  Theorem self=fol_rewrite_reverse(truth(g,eq_reflexive(x)),set_singleton_membership(x,x));
  *terminal=subset_in(single,big,x,contains,self);
  return subset_chain(before,combined,big,prefix,swapped);
}

static Theorem short_word_cover(const RlinkShortening *v,Symbol tail,Theorem start,Theorem covered){
  Symbol g=get_thm(covered)->x,b=context.Bvar0,single=set_singleton(v->start),normal=unary(v->norm,tail);
  Theorem one=apply(truth(g,set_singleton_subset_member(v->start,v->darts)),start);
  Theorem all=apply(truth(g,set_union_subset(single,image(v,tail),v->darts)),bool_implications_conjoin(one,covered));
  Theorem data=exact(g,list_cons_image(v->s,v->start,normal));
  Theorem idempotent=list(v,"to-list-idempotent",tail,Y,g);
  data=chain(data,fol_object_congruence(idempotent,set_union2(ctx_lift(single),unary(v->range,b))));
  return rewrite(all,fol_object_congruence(logic_eq_symmetry(data),set_subset(b,ctx_lift(v->darts))));
}

typedef struct {
  Symbol w;
  Theorem typed,path,inj,range,last;
} Shortened;

static Shortened short_read_result(Theorem exists){
  Symbol q=fol_witness(get_thm(exists)->y,true);
  Theorem fields=fol_exists_eliminate(exists);
  Theorem a=logic_and_right(fields),b=logic_and_right(a),c=logic_and_right(b),d=logic_and_right(c);
  return (Shortened){.w=q,.typed=logic_and_left(fields),.path=logic_and_left(a),.inj=logic_and_left(b),
    .range=logic_and_left(c),.last=logic_and_left(d)};
}

static Theorem short_pack(Symbol goal,Shortened q,Theorem nonemptyEq){
  Theorem parts=bool_implications_conjoin(q.typed,bool_implications_conjoin(q.path,
    bool_implications_conjoin(q.inj,bool_implications_conjoin(q.range,bool_implications_conjoin(q.last,nonemptyEq)))));
  return fol_exists_intro(goal,q.w,parts);
}

static Theorem short_base(const RlinkShortening *v,Symbol goal){
  ThmBody rule=view(goal,boolean.Impl);Symbol z=boolean.False,g=both(boolean.True,rule.x),b=context.Bvar0;
  Theorem data=logic_and_right(logic_and_right(logic_assume(g))),typed=list(v,"list-empty",X,Y,g);
  Theorem mapEmpty=list(v,"list-map-empty",z,v->faceBody,g);
  Theorem mapped=apply(list(v,"to-list-identity",classes(v,z),Y,g),list(v,"list-map-valid",z,v->faceBody,g));
  Theorem move=chain(mapped,mapEmpty);
  FolFold raw[4];
  fol_unfold_begin(&raw[0],v->inj);
  fol_unfold_begin(&raw[1],require_function(v->s));
  fol_unfold_begin(&raw[2],require_relation(v->s));
  fol_unfold_begin(&raw[3],require_inverse(v->s));
  Theorem inj=fol_align_conclusion(logic_and_left(truth(g,fun_empty_properties())),unary(v->inj,z));
  for(unsigned i=4;i-->0;)fol_fold_end(&raw[i]);
  inj=rewrite(inj,fol_object_congruence(logic_eq_symmetry(move),unary(v->inj,b)));
  Theorem on=truth(g,set_subset_reflexive(image(v,z)));
  Theorem ends=truth(g,eq_reflexive(last(v,z))),size=truth(g,eq_reflexive(nonempty(v,z)));
  Theorem path=logic_and_right(data);
  return logic_curry(short_pack(rule.y,(Shortened){z,typed,path,inj,on,ends},size));
}

static Theorem short_move_path(const RlinkShortening *v,Theorem path,Theorem equality){
  Symbol body=ctx_comp(v->body,ctx_keep(context.Tail));
  return rewrite(path,fol_object_congruence(equality,term(v->listPath,context.Bvar0,body)));
}

static Theorem short_append_path(const RlinkShortening *v,Symbol p,Symbol z,Theorem path,Theorem link){
  Symbol g=get_thm(link)->x,b=context.Bvar0,whole=word(v,p),pLast=term(v->last,whole,boolean.False);
  Theorem lastOfCons=list(v,"list-last-or-cons",pair(v->start,p),boolean.False,g);
  Theorem close=fol_object_congruence(logic_eq_symmetry(lastOfCons),term(v->link,ctx_lift(v->map),pair(b,ctx_lift(z))));
  Theorem named=rewrite(link,close);
  Theorem openedLink=short_read_link(v,pLast,z);
  Theorem rounded=fol_rewrite_reverse(fol_align_conclusion(named,get_thm(openedLink)->f),openedLink);
  Theorem rule=list(v,"list-path-snoc",pair(whole,z),v->body,g);
  ThmBody input=view(view(get_thm(rule)->y,boolean.Impl).x,boolean.And),gate=view(input.y,boolean.Impl);
  Theorem row=logic_curry(fol_align_conclusion(logic_weaken(both(g,gate.x),rounded),gate.y));
  Theorem output=apply(rule,bool_implications_conjoin(path,row));
  return short_move_path(v,output,list(v,"list-snoc-cons",pair(v->start,p),z,g));
}

static Theorem short_prepend_injectivity(const RlinkShortening *v,Symbol p,Symbol z,Theorem unique,Theorem absent){
  Symbol s=get_thm(unique)->x,b=context.Bvar0,imp=term(v->snoc,classes(v,p),face(v,z));
  Theorem mapped=list(v,"list-map-snoc",pair(p,z),v->faceBody,s);
  mapped=fol_align_conclusion(mapped,eq_value(classes(v,term(v->snoc,p,z)),imp));
  Theorem inj=apply(list(v,"list-snoc-injective",classes(v,p),face(v,z),s),bool_implications_conjoin(unique,absent));
  return rewrite(inj,fol_object_congruence(logic_eq_symmetry(mapped),unary(v->inj,unary(v->norm,b))));
}

static Theorem short_appended_member(const RlinkShortening *v,Symbol p,Symbol x,Symbol g){
  Symbol a=image(v,p),one=set_singleton(x);
  Theorem member=fol_rewrite_reverse(truth(g,eq_reflexive(x)),set_singleton_membership(x,x));
  Theorem disj=logic_or_intro(member,set_in(x,a),true);
  Theorem unionMember=fol_rewrite_reverse(disj,set_union2_membership(x,a,one));
  return move_set(x,unionMember,logic_eq_symmetry(short_image_snoc(v,p,x,g)));
}

static Theorem short_snoc_nonempty(const RlinkShortening *v,Symbol p,Symbol x,Symbol g){
  Symbol z=boolean.False,n=unary(v->len,p),next=unary(require_natural_successor(v->s),n);
  Theorem known=truth(g,proof_symm(four_color_zero_successor_member(v->s,n)));
  known=fol_align_conclusion(known,set_in(z,next));
  return move_set(z,known,logic_eq_symmetry(list(v,"list-snoc-length",p,x,g)));
}

static Theorem short_append(const RlinkShortening *v,Symbol p,Symbol z,Symbol old,Symbol goal,
    Theorem oldPath,Theorem unique,Theorem absent,Theorem subset,Theorem link,Theorem extra){
  Symbol g=get_thm(link)->x,out=term(v->snoc,p,z);
  Theorem typed=list(v,"list-snoc-valid",p,z,g);
  Theorem path=short_append_path(v,p,z,oldPath,link);
  Theorem inj=short_prepend_injectivity(v,p,z,unique,absent);
  Theorem range=short_snoc_range(v,p,z,image(v,term(v->snoc,old,z)),subset,extra);
  Theorem end=chain(list(v,"list-last-or-snoc",pair(p,z),v->start,g),
    logic_eq_symmetry(list(v,"list-last-or-snoc",pair(old,z),v->start,g)));
  Theorem size=short_equal_true(nonempty(v,out),nonempty(v,term(v->snoc,old,z)),
    short_snoc_nonempty(v,p,z,g),short_snoc_nonempty(v,old,z,g));
  return short_pack(goal,(Shortened){out,typed,path,inj,range,end},size);
}

static Theorem short_bounded_natural(const RlinkShortening *v,Symbol w,Symbol i,Theorem bound){
  Symbol g=get_thm(bound)->x;
  return apply(set_law(v,"nat-member",unary(v->len,w),i,g),
    bool_implications_conjoin(list(v,"list-length-natural",w,Y,g),bound));
}

static Theorem short_map_prefix_size(const RlinkShortening *v,Symbol original,Theorem size){
  Symbol g=get_thm(size)->x;
  return chain(list(v,"list-map-length",original,v->faceBody,g),
    fol_align_conclusion(size,eq_value(unary(v->len,original),view(get_thm(size)->y,equality_axioms.Eq).y)));
}

static Theorem short_prefix_bound(const RlinkShortening *v,Symbol p,Symbol q,Symbol i,Theorem prefix,Theorem index){
  Symbol g=get_thm(index)->x;
  Theorem fields=fol_rewrite(logic_weaken(g,prefix),opened(v->prefixOf,p,q));
  return subset_in(unary(v->len,p),unary(v->len,q),i,logic_and_left(fields),index);
}

static Theorem short_prefix_value(const RlinkShortening *v,Symbol p,Symbol q,Symbol i,Theorem prefix,Theorem index){
  Symbol g=get_thm(index)->x;
  Theorem fields=fol_rewrite(logic_weaken(g,prefix),opened(v->prefixOf,p,q));
  return apply(fol_all_eliminate(logic_and_right(fields),i),index);
}

static Theorem short_injective_index(const RlinkShortening *v,Symbol w,Symbol x,Symbol y,Theorem inj,
    Theorem first,Theorem second,Theorem values){
  Symbol g=get_thm(values)->x,a=unary(v->norm,w);
  Theorem typed=list(v,"to-list-valid",w,Y,g);
  Theorem domain=apply(list(v,"list-length-valid",a,Y,g),typed);
  Theorem size=chain(logic_eq_symmetry(list(v,"list-length-normalized",w,Y,g)),domain);
  Theorem left=move_set(x,first,size),right=move_set(y,second,size);
  Theorem input=bool_implications_conjoin(inj,bool_implications_conjoin(bool_implications_conjoin(left,right),values));
  FolFold raw[6];
  fol_unfold_begin(&raw[0],v->at);
  fol_unfold_begin(&raw[1],require_function_domain(v->s));
  fol_unfold_begin(&raw[2],v->inj);
  fol_unfold_begin(&raw[3],require_function(v->s));
  fol_unfold_begin(&raw[4],require_inverse(v->s));
  fol_unfold_begin(&raw[5],require_relation(v->s));
  Theorem equal=apply(truth(g,fun_injective_values(a,x,y)),input);
  for(unsigned i=6;i-->0;)fol_fold_end(&raw[i]);
  return equal;
}

static Theorem short_range_index(const RlinkShortening *v,Symbol w,Symbol x,Theorem member,Symbol *i){
  FolFold raw;
  fol_unfold_begin(&raw,require_function_domain(v->s));
  Theorem found=list_range_witness(v->s,w,x,member,i);
  fol_fold_end(&raw);
  return found;
}

static Theorem short_cut_absent(const RlinkShortening *v,Symbol p,Symbol q,Symbol i,Symbol z,
    Theorem size,Theorem prefix,Theorem unique,Theorem hit){
  Symbol g=get_thm(hit)->x,a=classes(v,p),b=classes(v,q),value=face(v,z),test=set_in(value,image(v,a)),h=both(g,test);
  Theorem index=logic_and_left(hit),atI=logic_and_right(hit);
  Symbol j;
  Theorem found=short_range_index(v,a,value,logic_and_right(logic_assume(h)),&j);
  Theorem jIn=logic_and_left(found);
  Theorem there=short_prefix_bound(v,a,b,j,prefix,jIn);
  Theorem jq=short_prefix_value(v,a,b,j,prefix,jIn);
  Theorem values=chain(chain(logic_eq_symmetry(jq),logic_eq_symmetry(logic_and_right(found))),logic_weaken(h,atI));
  Theorem equal=short_injective_index(v,b,j,i,logic_weaken(h,unique),there,logic_weaken(h,index),values);
  Theorem jBefore=move_set(j,jIn,logic_weaken(h,size));
  Theorem iBefore=rewrite(jBefore,logic_eq_argument(sets.In,equal,i,false));
  Theorem fail=logic_contradiction(iBefore,set_law(v,"membership-irreflexive",i,Y,h),boolean.False);
  Theorem consequence=logic_curry(fail);
  return fol_rewrite(consequence,boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem short_take(const RlinkShortening *v,Symbol q,Symbol i,Theorem natural,Theorem bound){
  Symbol g=get_thm(bound)->x,n=unary(v->len,q);
  Theorem a=logic_and_left(fol_rewrite(natural,opened(v->nat,i,i)));
  Theorem m=list(v,"list-length-natural",q,Y,g);
  Theorem c=logic_and_left(fol_rewrite(m,opened(v->nat,n,n)));
  Theorem compare=apply(set_law(v,"ordinal-subset-order",i,n,g),bool_implications_conjoin(a,c));
  Theorem sub=logic_or_intro(bound,eq_value(i,n),false);
  sub=rewrite(sub,logic_eq_symmetry(compare));
  return apply(list(v,"list-prefix-take",q,i,g),bool_implications_conjoin(natural,sub));
}

static Theorem short_path_index(const RlinkShortening *v,Shortened q,Symbol i,Theorem start,Theorem cover,Theorem index){
  Symbol g=get_thm(index)->x,b=context.Bvar0,m=v->map,path=require_map_rlink_path(v->s);
  Symbol arg=pair(v->start,q.w),n=unary(v->norm,q.w),whole=word(v,q.w),full=word(v,n);
  Theorem normal=word_normal(v,q.w,q.typed);
  Theorem eq=fol_object_congruence(logic_eq_symmetry(normal),term(v->cons,ctx_lift(v->start),b));
  Theorem liner=short_move_path(v,q.path,eq);
  Theorem packed=bool_implications_conjoin(short_word_cover(v,q.w,start,cover),liner);
  Theorem conversion=fact(v,"map-rlink-path-linear",m,arg,g);
  Theorem mapPath=rewrite(packed,logic_eq_symmetry(conversion));
  Theorem data=fol_rewrite(mapPath,opened(path,m,arg));
  Theorem length=list(v,"list-length-normalized",q.w,Y,g);
  Theorem theIndex=move_set(i,index,logic_eq_symmetry(length));
  Theorem row=apply(fol_all_eliminate(logic_and_right(data),i),theIndex);
  Theorem argument=fol_object_congruence(logic_eq_symmetry(eq),term(v->at,b,ctx_lift(i)));
  argument=fol_align_conclusion(argument,eq_value(term(v->at,full,i),term(v->at,whole,i)));
  Symbol end=term(v->at,n,i);
  Symbol body=term(v->link,ctx_lift(m),pair(b,ctx_lift(end)));
  return rewrite(row,fol_object_congruence(argument,body));
}

static Theorem short_retarget_link(const RlinkShortening *v,Symbol a,Symbol y,Symbol z,Theorem step,
    Theorem zLive,Theorem sameClass){
  Symbol g=get_thm(step)->x,e=unary(v->edge,v->map),mate=term(v->at,e,a),f=unary(require_map_face(v->s),v->map);
  Symbol space=pair(v->darts,f),orbit=require_finite_orbit(v->s);
  Theorem parts=fol_rewrite(step,opened(v->link,v->map,pair(a,y)));
  Theorem fields=fact(v,"map-permutations",v->map,Y,g);
  Theorem member=fol_rewrite(logic_and_right(parts),proof_congruence(sets.In,proof_refl(y),opened(v->orbit,v->map,mate)));
  Theorem permutation=logic_and_right(logic_and_right(logic_and_right(fields)));
  Theorem rule=fact(v,"orbit-equal",space,pair(mate,y),g);
  Theorem premise=bool_implications_conjoin(logic_and_left(fields),bool_implications_conjoin(permutation,member));
  Theorem equality=apply(rule,premise);
  Symbol old=term(orbit,space,y);
  equality=fol_align_conclusion(equality,eq_value(term(orbit,space,mate),old));
  Theorem edgeFace=chain(chain(exact(g,opened(v->orbit,v->map,mate)),equality),exact(g,proof_symm(opened(v->orbit,v->map,y))));
  Theorem newFace=chain(edgeFace,sameClass);
  Symbol args=pair(a,z);
  Theorem input=bool_implications_conjoin(logic_and_left(parts),bool_implications_conjoin(zLive,newFace));
  return apply(fact(v,"map-rlink-ring-from-face-match",v->map,args,g),input);
}

static Theorem short_face_index(const RlinkShortening *v,Symbol q,Symbol i,Theorem hit,Theorem bound){
  Symbol g=get_thm(bound)->x,b=context.Bvar0,m=classes(v,q),d=term(v->at,unary(v->norm,q),i);
  Theorem norm=word_normal(v,m,list(v,"list-map-valid",q,v->faceBody,g));
  Theorem before=fol_object_congruence(norm,term(v->at,b,ctx_lift(i)));
  Theorem mapped=apply(list(v,"list-map-value",pair(q,i),v->faceBody,g),bound);
  mapped=chain(mapped,exact(g,fol_value(d,v->faceBody)));
  return logic_eq_symmetry(chain(chain(hit,before),mapped));
}

static Theorem short_prefix_terminal(const RlinkShortening *v,Symbol p,Symbol q,Symbol i,
    Theorem prefix,Theorem natural,Theorem length){
  Symbol g=get_thm(length)->x,b=context.Bvar0,whole=word(v,p),longWord=word(v,q);
  Theorem size=chain(short_cons_size(v,p,g),fol_object_congruence(length,unary(v->succ,b)));
  Theorem atI=apply(list(v,"list-last-at-index",pair(whole,i),boolean.False,g),bool_implications_conjoin(natural,size));
  Theorem yes=logic_or_intro(truth(g,eq_reflexive(i)),set_in(i,i),true);
  Theorem known=rewrite(yes,logic_eq_symmetry(set_law(v,"successor-membership",i,i,g)));
  Theorem bound=move_set(i,known,logic_eq_symmetry(size));
  Theorem atLong=short_prefix_value(v,whole,longWord,i,prefix,bound);
  Theorem longTyped=list(v,"list-cons-valid",v->start,q,g);
  Theorem unnorm=fol_object_congruence(word_normal(v,longWord,longTyped),term(v->at,b,ctx_lift(i)));
  Theorem edge=list(v,"list-last-or-cons",pair(v->start,p),boolean.False,g);
  Theorem result=chain(chain(chain(logic_eq_symmetry(edge),atI),atLong),unnorm);
  return fol_align_conclusion(result,eq_value(last(v,p),term(v->at,longWord,i)));
}

static Shortened short_weaken(Shortened q,Symbol g){
  return (Shortened){q.w,logic_weaken(g,q.typed),logic_weaken(g,q.path),logic_weaken(g,q.inj),
    logic_weaken(g,q.range),logic_weaken(g,q.last)};
}

static Theorem short_erase(const RlinkShortening *v,Shortened q,Symbol old,Symbol z,Symbol goal,
    Theorem start,Theorem cover,Theorem zLive,Theorem repeated,Theorem tailCover,Theorem extra){
  Symbol g=get_thm(repeated)->x,b=context.Bvar0,mapped=classes(v,q.w);
  Symbol i;
  Theorem hit=short_range_index(v,mapped,face(v,z),repeated,&i);
  Theorem length=list(v,"list-map-length",q.w,v->faceBody,g);
  Theorem index=move_set(i,logic_and_left(hit),length);
  Theorem natural=short_bounded_natural(v,q.w,i,index);
  Symbol p=term(v->prefix,q.w,i),qWord=word(v,q.w),pWord=word(v,p);
  Theorem cut=short_take(v,q.w,i,natural,index),fields=logic_and_right(cut);
  Theorem pLen=logic_and_left(fields),prefix=logic_and_right(fields);
  Theorem mapPrefix=apply(list(v,"list-map-prefix",pair(p,q.w),v->faceBody,g),prefix);
  Theorem absent=short_cut_absent(v,p,q.w,i,z,short_map_prefix_size(v,p,pLen),mapPrefix,q.inj,hit);
  Theorem unique=apply(list(v,"list-prefix-injective",classes(v,p),mapped,g),bool_implications_conjoin(mapPrefix,q.inj));
  Theorem wordPrefix=apply(list(v,"list-prefix-cons",pair(v->start,p),q.w,g),prefix);
  Theorem path=apply(list(v,"list-prefix-path",pair(pWord,qWord),v->body,g),bool_implications_conjoin(wordPrefix,q.path));
  Theorem qCover=subset_chain(image(v,q.w),image(v,old),v->darts,q.range,cover);
  Theorem toOld=short_path_index(v,q,i,start,qCover,index);
  Symbol before=term(v->at,qWord,i),y=term(v->at,unary(v->norm,q.w),i);
  Theorem same=short_face_index(v,q.w,i,logic_and_right(hit),index);
  Theorem newLink=short_retarget_link(v,before,y,z,toOld,zLive,same);
  Theorem lastValue=short_prefix_terminal(v,p,q.w,i,wordPrefix,natural,pLen);
  Theorem terminal=rewrite(newLink,fol_object_congruence(logic_eq_symmetry(lastValue),
    term(v->link,ctx_lift(v->map),pair(b,ctx_lift(z)))));
  Theorem within=apply(list(v,"list-prefix-range",p,q.w,g),prefix);
  Theorem subset=subset_chain(image(v,p),image(v,q.w),image(v,term(v->snoc,old,z)),within,tailCover);
  return short_append(v,p,z,old,goal,path,unique,absent,subset,terminal,extra);
}

static Theorem short_advance(const RlinkShortening *v,Symbol old,Symbol z,Theorem previous){
  Symbol g=get_thm(previous)->x,b=context.Bvar0,new=term(v->snoc,old,z);
  Theorem goal=opened(v->target,X,new);
  ThmBody rule=view(get_thm(goal)->f,boolean.Impl);
  Symbol h=both(g,rule.x);
  Theorem given=logic_and_right(logic_assume(h)),tail=logic_and_right(given),start=logic_and_left(given);
  Theorem fullCover=logic_and_left(tail),fullPath=logic_and_right(tail),zLive;
  Theorem priorCover=short_snoc_parts(v,old,z,fullCover,&zLive);
  Theorem combined=list(v,"list-snoc-cons",pair(v->start,old),z,h);
  Theorem extended=short_move_path(v,fullPath,logic_eq_symmetry(combined));
  Symbol whole=word(v,old);
  Theorem split=apply(list(v,"list-path-snoc-split",pair(whole,z),v->body,h),extended);
  Theorem path=logic_and_left(split);
  Theorem closing=apply(logic_and_right(split),short_cons_nonzero(v,old,h));
  Symbol wholeLast=term(v->last,whole,boolean.False);
  closing=fol_rewrite(closing,short_read_link(v,wholeLast,z));
  Theorem toOld=fol_object_congruence(list(v,"list-last-or-cons",pair(v->start,old),boolean.False,h),
    term(v->link,ctx_lift(v->map),pair(b,ctx_lift(z))));
  Theorem lastLink=rewrite(closing,toOld);
  Theorem prefix=bool_implications_conjoin(start,bool_implications_conjoin(priorCover,path));
  Theorem exists=apply(logic_weaken(h,previous),prefix);
  Shortened q=short_read_result(exists);

  Symbol a=image(v,old),one=set_singleton(z),full=image(v,new);
  Theorem extra=short_appended_member(v,old,z,h);
  Theorem inclusion=truth(h,set_union_inclusion(a,one,false));
  Theorem kept=rewrite(inclusion,fol_object_congruence(logic_eq_symmetry(short_image_snoc(v,old,z,h)),set_subset(ctx_lift(a),b)));
  Theorem tailCover=subset_chain(image(v,q.w),a,full,q.range,kept);
  Symbol test=set_in(face(v,z),image(v,classes(v,q.w))),hit=both(h,test),fresh=both(h,neg(test));
  Theorem cases=truth(h,proof_symm(boolean_equation(term(boolean.Or,test,neg(test)),boolean.True,1,&test)));
  Theorem same=fol_object_congruence(logic_eq_symmetry(logic_weaken(fresh,q.last)),
    term(v->link,ctx_lift(v->map),pair(b,ctx_lift(z))));
  Theorem link=rewrite(logic_weaken(fresh,lastLink),same);
  Theorem direct=short_append(v,q.w,z,old,rule.y,logic_weaken(fresh,q.path),logic_weaken(fresh,q.inj),
    logic_and_right(logic_assume(fresh)),logic_weaken(fresh,tailCover),link,logic_weaken(fresh,extra));
  Theorem erase=short_erase(v,short_weaken(q,hit),old,z,rule.y,logic_weaken(hit,start),logic_weaken(hit,priorCover),
    logic_weaken(hit,zLive),logic_and_right(logic_assume(hit)),logic_weaken(hit,tailCover),logic_weaken(hit,extra));
  return logic_curry(logic_or_cases(cases,erase,direct));
}

static Theorem short_claim_view(const RlinkShortening *v,Symbol predicate,Symbol w,Symbol actual){
  Theorem meaning=opened(v->target,X,w);
  Theorem named=fol_match(actual,get_thm(meaning)->f);
  if(named)return named;
  Theorem eval=fol_evaluate(w,predicate);
  Theorem unfold=ite_round_definition(ctx_let(w,predicate));
  Theorem shown=proof_trans(proof_trans(unfold,fol_equal(get_thm(unfold)->f,get_thm(eval)->out)),eval);
  Theorem known=fol_match(actual,get_thm(shown)->f);
  if(known)shown=known;
  else if(actual!=get_thm(shown)->out)shown=proof_trans(fol_equal(actual,get_thm(shown)->out),shown);
  return proof_trans(shown,fol_equal(get_thm(shown)->f,get_thm(meaning)->f));
}

static Theorem short_induct(const RlinkShortening *v){
  Symbol g=boolean.True,z=boolean.False,b=context.Bvar0,namedPredicate=term(v->target,ctx_lift(X),b);
  Symbol predicate=get_thm(opened(v->target,ctx_lift(X),b))->f;
  Theorem law=list(v,"list-snoc-induction",predicate,predicate,g);
  ThmBody rule=view(get_thm(law)->y,boolean.Impl),hyp=view(rule.x,boolean.And);
  Theorem baseView=short_claim_view(v,predicate,z,hyp.x);
  Theorem base=fol_rewrite_reverse(short_base(v,get_thm(baseView)->f),baseView);
  Symbol args=fol_witness(hyp.y,false),raw=p0(args),last=p1(args),old=unary(v->norm,raw);
  ThmBody stepRule=view(get_thm(fol_evaluate(args,fol_body(hyp.y,false)))->f,boolean.Impl);
  Symbol h=both(g,stepRule.x),out=term(v->snoc,old,last),direct=term(v->snoc,raw,last);
  Theorem previous=fol_rewrite(logic_and_right(logic_assume(h)),short_claim_view(v,predicate,old,stepRule.x));
  Theorem after=short_advance(v,old,last,previous);
  Theorem named=fol_rewrite_reverse(after,opened(v->target,X,out));
  Theorem normalize=list(v,"list-snoc-normalized",raw,last,h);
  Theorem move=fol_object_congruence(normalize,namedPredicate);
  Theorem shifted=rewrite(named,move);
  Theorem directDef=opened(v->target,X,direct);
  Theorem rawAfter=fol_rewrite(fol_align_conclusion(shifted,get_thm(directDef)->out),directDef);
  Theorem step=fol_rewrite_reverse(rawAfter,short_claim_view(v,predicate,direct,stepRule.y));
  Theorem all=apply(law,bool_implications_conjoin(base,fol_all_intro(hyp.y,logic_curry(step))));
  Theorem at=fol_all_eliminate(all,Y);
  Symbol normal=unary(v->norm,Y);
  Theorem read=fol_rewrite(at,short_claim_view(v,predicate,normal,get_thm(at)->y));
  Theorem namedRead=fol_rewrite_reverse(read,opened(v->target,X,normal));
  Symbol typed=unary(require_is_list(v->s),Y),local=both(g,typed);
  Theorem fixed=word_normal(v,Y,logic_and_right(logic_assume(local)));
  Theorem current=rewrite(logic_weaken(local,namedRead),fol_object_congruence(fixed,namedPredicate));
  return logic_curry(fol_align_conclusion(current,term(v->target,X,Y)));
}

#include "rlink-close.inc"
#include "rlink-cycle-from-tail.inc"
#include "rlink-path-construct.inc"
#include "rlink-face-attachment.inc"

Theorem four_color_rlink_list_step(DefinitionState *s,Symbol target,bool append){
  ScratchMark mark=theory_scratch_mark();
  if(append){
    const char *const deps[]={"list-path-snoc","list-snoc-cons","list-last-or-cons"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)list_truth(s,deps[i],X,Y);
  }else{
    const char *const deps[]={"map-permutations","orbit-equal","map-rlink-ring-from-face-match"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  }
  Symbol m=p0(X),x=p1(X),link=require_map_rlink(s);
  RlinkShortening v={.s=s,.map=m,.start=x,.link=link,.body=term(link,ctx_lift(m),context.Bvar0),
    .darts=unary(require_map_darts(s),m),.orbit=require_map_face_orbit(s),.edge=require_map_edge(s),
    .at=require_graph_apply(s),.last=require_list_last_or(s),.cons=require_list_cons(s),.snoc=require_list_snoc(s),
    .listPath=require_list_path(s)};
  FolOperator ops[]={{link,0,2},{require_map_darts(s),0,1},{v.orbit,0,2},{v.edge,0,1},{v.at,0,2},
    {v.last,0,2},{v.cons,0,2},{v.snoc,0,2},{v.listPath,2,2},{require_list_length(s),0,1},
    {require_map_face(s),0,1},{require_finite_orbit(s),0,2},{require_permutation_on(s),0,2},{require_finite(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem given=logic_assume(rule.x),rest=logic_and_right(given),result;
  if(append)result=short_append_path(&v,p0(Y),p1(Y),logic_and_left(given),rest);
  else result=short_retarget_link(&v,x,p0(Y),p1(Y),logic_and_left(given),logic_and_left(rest),logic_and_right(rest));
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

Theorem four_color_rlink_simplify(DefinitionState *s,Symbol target,bool close){
  ScratchMark mark=theory_scratch_mark();
  Symbol b=context.Bvar0,link=require_map_rlink(s),orbit=require_map_face_orbit(s),m=p0(X),x=p1(X);
  RlinkShortening v={.s=s,.target=require_map_rlink_simplification(s),.map=m,.start=x,.darts=unary(require_map_darts(s),m),
    .orbit=orbit,.edge=require_map_edge(s),.at=require_graph_apply(s),.len=require_list_length(s),.norm=require_to_list(s),
    .range=require_function_image(s),.cons=require_list_cons(s),.snoc=require_list_snoc(s),.last=require_list_last_or(s),
    .listPath=require_list_path(s),.link=link,.mapList=require_list_map(s),.prefix=require_list_prefix(s),
    .prefixOf=require_list_prefix_of(s),.inj=require_injective_function(s),.body=term(link,ctx_lift(m),b),
    .faceBody=term(orbit,ctx_lift(m),b),.nat=require_natural(s),.succ=require_successor(s)};
  const char *const lists[]={"list-empty","to-list-identity","list-map-empty","list-map-valid","list-snoc-valid","list-snoc-image",
    "list-snoc-length","list-snoc-normalized","list-length-normalized","list-length-natural","list-last-at-index","list-last-or-cons",
    "list-last-or-snoc","list-path-snoc","list-snoc-cons","list-path-snoc-split","list-snoc-induction","list-map-snoc",
    "list-snoc-injective","list-map-length","list-map-prefix","list-prefix-range","list-prefix-injective","list-prefix-path",
    "list-prefix-cons","list-prefix-take","list-map-value","to-list-valid","list-length-valid","list-cons-valid",
    "list-cons-length","to-list-idempotent"};
  const char *const maps[]={"map-rlink-path-linear","map-rlink-ring-from-face-match","map-permutations","orbit-equal"};
  const char *const setNames[]={"ordinal-subset-order","nat-member","membership-irreflexive","successor-membership"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  if(close){
    const char *const cycleLaws[]={"list-cycle-path","list-nonempty-snoc-decomposition","list-snoc-prefix",
      "list-cons-head","list-cons-normalized","list-map-cons","list-cons-injective"};
    for(unsigned i=0;i<sizeof(cycleLaws)/sizeof(*cycleLaws);++i)(void)list_truth(s,cycleLaws[i],X,Y);
  }
  for(unsigned i=0;i<sizeof(maps)/sizeof(*maps);++i)(void)four_color_finitary_fact(s,maps[i],X,Y);
  for(unsigned i=0;i<sizeof(setNames)/sizeof(*setNames);++i)(void)set_law(&v,setNames[i],X,Y,boolean.True);
  (void)arithmetic(&v,"to-nat-identity",X,Y,boolean.True);
  (void)list_cons_image(s,X,Y);(void)four_color_zero_successor_member(s,X);(void)fun_injective_values(X,X,Y);
  (void)fun_empty_properties();
  FolOperator ops[]={{v.target,0,2},{v.norm,0,1},{v.len,0,1},{v.range,0,1},{v.at,0,2},{v.cons,0,2},
    {v.snoc,0,2},{v.last,0,2},{v.listPath,2,2},{v.mapList,2,2},{v.prefix,0,2},{v.prefixOf,0,2},{v.inj,0,1},
    {require_map_darts(s),0,1},{v.orbit,0,2},{v.edge,0,1},{v.link,0,2},{require_map_rlink_path(s),0,2},
    {require_map_face(s),0,1},{require_finite_orbit(s),0,2},{v.nat,0,1},{v.succ,0,1},{require_ordinal(s),0,1},
    {require_natural_successor(s),0,1},{require_is_list(s),0,1},{require_finite(s),0,1},{require_permutation_on(s),0,2},
    {require_function_domain(s),0,1},{require_to_nat(s),0,1},{require_map_simple_rlink_ring(s),0,2},
    {require_list_cycle(s),2,2},{require_function_graph(s),2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Theorem result;
  if(close)result=short_close(&v,target);
  else result=logic_close(fol_align_conclusion(short_induct(&v),get_thm(opened(target,X,Y))->f));
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
