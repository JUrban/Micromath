/* Semantic mask actions. Constructor proofs belong here; the compiler keeps
 * using its native program equations until their equality is proved in M3.5. */
#include "internal.h"
#include "definitions/four-color/matching-code.h"
#include "definitions/functions.h"
#include "definitions/lists.h"
#include "prover/lists/theorems.h"
#include "prover/sets/algebra.h"
#include "definitions/four-color/color-bits.h"
#include "definitions/set-theory.h"
#include "definitions/arithmetic.h"
#include "definitions/cardinals.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/theorems.h"
#include "prover/sets/graphs.h"
#include "prover/arithmetic/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/core/library.h"
#include "prover/core/profile.h"
#include "prover/core/lemma-store.h"

static Theorem exact(Theorem t){
  t=proof_equation(t);ThmBody d=view(get_thm(t)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(t,equality_axioms.Eq,d.x,d.y));
}

static Theorem chain(Theorem a,Theorem b){
  if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem qchain(Theorem a,Theorem b){
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));
  return logic_eq_transitive(a,b);
}
static Theorem use(Theorem law,Theorem fact){
  law=proof_equation(law);ThmBody h=view(get_thm(law)->f,boolean.Impl);
  return logic_apply(logic_from_truth(get_thm(fact)->x,law),fol_align_conclusion(fact,h.x));
}
Theorem four_color_mask_action_bases(DefinitionState*s,bool shape){
  Symbol graph=require_function_graph(s),normal=require_to_list(s),len=require_list_length(s),valid=require_is_list(s);
  Theorem size=list_equation(s,"list-length-normalized",X,Y),number=0;
  if(shape){
    (void)list_truth(s,"list-graph-shape",X,Y);
    number=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",X,Y));
  }else size=chain(proof_equation(proof_template_instantiate(size,boolean.False,Y)),list_equation(s,"list-length-empty",X,Y));
  FolOperator ops[]={{graph,2,2},{normal,0,1},{len,0,1},{valid,0,1}};
  FolFold folds[4];fol_operators_begin(folds,4,ops);
  Theorem result=proof_refl(boolean.True);
  for(unsigned d=1;d<4;++d)for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b){
    unsigned p=(a<<2)|(b<<4)|((6-a-b)<<6);Symbol action=define_color_mask_action(s,d,p),word=shape?X:boolean.False;
    Theorem open=opened(action,word,Y);ThmBody call=view(get_thm(open)->f,graph);
    open=chain(open,proof_congruence(graph,size,proof_refl(call.y)));
    Theorem fact;
    if(shape){
      Symbol n=unary(len,X),value=term(action,X,Y);
      Theorem parts=use(list_truth(s,"list-graph-shape",n,call.y),number);
      Theorem list=fol_rewrite(logic_and_left(parts),proof_diagonal_congruence(valid,proof_symm(open)));
      Theorem length=qchain(under(boolean.True,proof_diagonal_congruence(len,open)),logic_and_right(parts));
      list=fol_align_conclusion(list,unary(valid,value));
      fact=logic_close(bool_implications_conjoin(list,length));
    }else{
      open=chain(open,opened(graph,boolean.False,call.y));ThmBody image=view(get_thm(open)->f,sets.Image);
      fact=proof_equation(eq_introduce(chain(open,set_image_empty(image.y))));
    }
    result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,result),logic_from_truth(boolean.True,fact)));
  }
  fol_operators_end(folds,4);return result;
}

typedef struct {
  DefinitionState*s;Symbol op,dir,rename,nz,xor,cons,tail,len,normal,at,graph,nc,succ,next,nat;
} Action;
static Symbol length(Action*c,Symbol w){return unary(c->len,w);}
static Symbol normalized(Action*c,Symbol w){return unary(c->normal,w);}
static Symbol letter(Action*c,Symbol w,Symbol i){return term(c->at,normalized(c,w),i);}
static Symbol active(Action*c,Symbol a){return both(set_in(a,c->nz),unary(boolean.Not,eq_value(a,c->dir)));}
static Symbol predicate(Action*c,Symbol w){return active(c,term(c->at,ctx_lift(normalized(c,w)),context.Bvar0));}
static Symbol selected(Action*c,Symbol w){return set_select(length(c,w),predicate(c,w));}
static Symbol rank_at(Action*c,Symbol w,Symbol i){return unary(c->nc,set_intersect2(selected(c,w),i));}
static Symbol bit_at(Action*c,Symbol m,Symbol i){return both(set_in(i,length(c,m)),eq_value(letter(c,m,i),boolean.True));}
static Symbol output(Action*c,Symbol a,Symbol bit){
  return ite(set_in(a,c->nz),unary(c->rename,ite(both(active(c,a),bit),term(c->xor,a,c->dir),a)),a);
}
static Theorem named(DefinitionState*s,const char*name,Symbol a,Symbol b,unsigned family){
  const DefinitionChallenge*q=family==0?set_theory_challenge(name):family==1?cardinal_challenge(name):arithmetic_challenge(name);
  Theorem t=family==0?require_set_theory_theorem(s,q):family==1?require_cardinal_theorem(s,q):require_arithmetic_theorem(s,q);
  t=chain(proof_equation(t),opened(definition_require(s,&q->recipe),X,Y));
  return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem truth_equal(Theorem fact){
  Symbol p=get_thm(fact)->y;
  Theorem t=proof_congruence(equality_axioms.Eq,logic_proposition(p),proof_refl(boolean.True));
  t=chain(chain(t,eq_round_true(p)),proof_symm(logic_proposition(p)));
  return fol_rewrite_reverse(fact,t);
}
static Theorem chosen(Theorem condition,Symbol c,Symbol a,Symbol b,bool yes){
  Symbol g=get_thm(condition)->x;Theorem equal=truth_equal(condition);
  if(!yes){
    equal=logic_eq_congruence(boolean.Not,equal,equal);
    equal=qchain(under(g,boolean_equation(c,unary(boolean.Not,unary(boolean.Not,c)),1,&c)),equal);
    equal=qchain(equal,under(g,bool_evaluate(unary(boolean.Not,boolean.True))));
  }
  Theorem branches=under(g,proof_refl(term(boolean.Pair,a,b)));
  return qchain(logic_eq_congruence(conditional.Ite,equal,branches),under(g,yes?ite_true(a,b):ite_false(a,b)));
}
/* Interpret a semantic body's value with one canonical selected prefix. The
 * proof uses selection membership and the explicit domain fact; no scan or
 * induction is repeated here. */
PROFILE_STATIC_PROOF(body_value,(Action*c,Symbol w,Symbol m,Symbol i,Symbol body,Theorem bound),(c,w,m,i,body,bound)){
  Symbol g=get_thm(bound)->x,a=letter(c,w,i),p=predicate(c,w),raw=set_select(length(c,normalized(c,w)),p),
    r=unary(c->nc,set_intersect2(raw,i)),member=set_in(i,raw);
  Theorem size=list_equation(c->s,"list-length-normalized",w,Y);
  Theorem setsame=proof_congruence(prover_select(),size,proof_refl(p));
  Theorem rank=proof_diagonal_congruence(c->nc,proof_congruence(prover_intersection(),setsame,proof_refl(i)));
  Theorem sel=chain(proof_congruence(sets.In,proof_refl(i),setsame),set_select_membership(i,length(c,w),p));
  Theorem evaluated=fol_value(i,p);evaluated=chain(evaluated,fol_equal(get_thm(evaluated)->f,active(c,a)));
  evaluated=logic_round_result(evaluated);
  sel=chain(sel,proof_congruence(boolean.And,proof_refl(set_in(i,length(c,w))),evaluated));
  Theorem selection=logic_eq_congruence(boolean.And,truth_equal(bound),under(g,proof_refl(active(c,a))));
  Symbol flag=active(c,a);
  selection=qchain(selection,under(g,boolean_equation(both(boolean.True,flag),flag,1,&flag)));
  selection=qchain(under(g,sel),selection);
  Symbol selected_body=ite(set_in(ctx_lift(a),c->nz),unary(c->rename,
    ite(both(context.Bvar0,ctx_lift(bit_at(c,m,r))),term(c->xor,ctx_lift(a),c->dir),ctx_lift(a))),ctx_lift(a));
  Theorem value=under(g,fol_value(i,body));
  Symbol rawvalue=ite(set_in(a,c->nz),unary(c->rename,ite(both(member,bit_at(c,m,r)),term(c->xor,a,c->dir),a)),a);
  value=qchain(value,under(g,fol_equal(view(get_thm(value)->y,equality_axioms.Eq).y,rawvalue)));
  value=qchain(value,fol_object_congruence(selection,selected_body));
  Symbol rankbody=output(c,ctx_lift(a),bit_at(c,ctx_lift(m),context.Bvar0));
  return qchain(value,fol_object_congruence(under(g,rank),rankbody));
}
/* Equality to true of bounded lookup is exactly the mask bit. Thus the list
 * tail theorem, including missing mask entries, supplies the bit shift. */
static Theorem bit_view(Action*c,Symbol m,Symbol i){
  Symbol guard=set_in(i,length(c,m)),v=letter(c,m,i),e=eq_value(v,boolean.True);
  Theorem zero=chain(proof_congruence(equality_axioms.Eq,logic_proposition(boolean.False),proof_refl(boolean.True)),eq_round_true(boolean.False));
  zero=chain(zero,proof_symm(logic_proposition(boolean.False)));
  Theorem t=fol_ite_argument(equality_axioms.Eq,guard,v,boolean.False,boolean.True,false);
  t=chain(t,ite_rewrite(proof_refl(guard),proof_refl(e),zero));
  t=chain(t,ite_boolean_and(guard,e));
  return chain(t,proof_congruence(boolean.And,proof_symm(logic_proposition(guard)),proof_refl(e)));
}
static Theorem bit_shift(Action*c,Symbol m,Symbol r,Theorem number){
  Symbol g=get_thm(number)->x,sr=unary(c->succ,r),tm=unary(c->tail,m);
  Theorem t=use(list_truth(c->s,"list-tail-bounded-value",m,r),number);
  t=logic_eq_argument(equality_axioms.Eq,t,boolean.True,false);
  t=qchain(under(g,proof_symm(bit_view(c,m,sr))),t);
  return qchain(t,under(g,bit_view(c,tm,r)));
}
static Theorem rank_zero(Action*c,Symbol w){
  Symbol a=selected(c,w);
  Theorem intersection=chain(set_lattice_commutative(false,a,boolean.False),
    exact(logic_close(use(proof_equation(set_lattice_selected(false,boolean.False,a)),
      logic_from_truth(boolean.True,proof_equation(set_empty_subset(a)))))));
  Theorem t=proof_diagonal_congruence(c->nc,intersection);
  t=chain(t,opened(c->nc,boolean.False,boolean.False));
  t=chain(t,proof_diagonal_congruence(require_to_nat(c->s),exact(named(c->s,"cardinality-empty",X,Y,1))));
  return chain(t,exact(logic_close(use(named(c->s,"to-nat-identity",boolean.False,Y,2),
    logic_from_truth(boolean.True,named(c->s,"nat-zero",X,Y,0))))));
}
static Theorem ordinal(Action*c,Theorem natural){
  Symbol v=view(get_thm(natural)->y,c->nat).x;
  return logic_and_left(fol_rewrite(natural,opened(c->nat,v,v)));
}
PROFILE_STATIC_PROOF(tail_values,(Action*c,Symbol branch,Theorem flag,bool yes,Symbol a,Symbol l,Symbol m,
                            Symbol original,Symbol leftbody,Symbol rightbody),(c,branch,flag,yes,a,l,m,original,leftbody,rightbody)){
  Symbol n=length(c,l),word=term(c->cons,a,l),tm=yes?unary(c->tail,m):m,
    all=term(quantifiers.AllImpl,set_in(context.Bvar0,ctx_lift(n)),eq_value(leftbody,rightbody)),
    i=fol_witness(all,false),g=both(branch,set_in(i,n)),si=unary(c->succ,i);
  Theorem bound=logic_and_right(logic_assume(g)),nn=logic_from_truth(g,list_truth(c->s,"list-length-natural",l,Y)),
    ni=use(named(c->s,"nat-member",n,i,0),bool_implications_conjoin(nn,bound));
  Theorem oi=ordinal(c,ni),on=ordinal(c,nn),orders=bool_implications_conjoin(oi,on);
  /* Keep the ordinal comparison conditional: its premises are available only
   * under the index guard, and must not be closed or asserted globally. */
  Theorem inclusion=use(named(c->s,"ordinal-subset-order",i,n,0),orders);
  Theorem subset=fol_eq_rewrite_bounded(logic_or_intro(bound,eq_value(i,n),false),logic_eq_symmetry(inclusion),NULL);
  Theorem comparison=use(named(c->s,"ordinal-successor-comparison",i,n,0),orders);
  Theorem upper=fol_eq_rewrite_bounded(bound,logic_eq_symmetry(comparison),NULL);
  Theorem normal=use(named(c->s,"to-nat-identity",n,Y,2),nn);
  Theorem size=qchain(under(g,chain(list_equation(c->s,"list-cons-length",a,l),opened(c->next,n,n))),
    fol_object_congruence(normal,unary(c->succ,context.Bvar0)));
  upper=fol_eq_rewrite_bounded(upper,logic_eq_argument(sets.In,logic_eq_symmetry(size),si,true),NULL);
  Theorem left=qchain(under(g,chain(fol_value(i,leftbody),proof_symm(fol_value(si,original)))),
    body_value(c,word,m,si,original,upper));
  Theorem right=body_value(c,l,tm,i,rightbody,bound);
  Theorem norm=exact(logic_close(use(list_truth(c->s,"to-list-identity",word,Y),
    logic_from_truth(boolean.True,list_truth(c->s,"list-cons-valid",a,l)))));
  Theorem headtail=qchain(under(g,proof_congruence(c->at,norm,proof_refl(si))),
    use(list_truth(c->s,"list-cons-tail-value",term(boolean.Pair,a,l),i),bound));
  Symbol oldrank=rank_at(c,word,si),r=rank_at(c,l,i),letterbody=output(c,context.Bvar0,ctx_lift(bit_at(c,m,oldrank)));
  left=qchain(left,fol_object_congruence(headtail,letterbody));
  Symbol pred=active(c,context.Bvar0);
  Theorem rank=use(list_truth(c->s,"list-prefix-rank-cons",term(boolean.Pair,a,l),term(boolean.Pair,i,pred)),bool_implications_conjoin(ni,subset));
  rank=fol_align_conclusion(rank,eq_value(oldrank,ite(active(c,a),unary(c->next,r),r)));
  rank=qchain(rank,chosen(logic_weaken(g,flag),active(c,a),unary(c->next,r),r,yes));
  Theorem rn=logic_from_truth(g,named(c->s,"nat-cardinality-natural",set_intersect2(selected(c,l),i),Y,1));
  if(yes){
    Theorem normalrank=use(named(c->s,"to-nat-identity",r,Y,2),rn);
    rank=qchain(rank,under(g,opened(c->next,r,r)));
    rank=qchain(rank,fol_object_congruence(normalrank,unary(c->succ,context.Bvar0)));
  }
  Theorem bits=fol_object_congruence(rank,bit_at(c,ctx_lift(m),context.Bvar0));
  if(yes)bits=qchain(bits,bit_shift(c,m,r,rn));
  left=qchain(left,fol_object_congruence(bits,output(c,ctx_lift(letter(c,l,i)),context.Bvar0)));
  Theorem equal=qchain(left,logic_eq_symmetry(right));
  equal=fol_align_conclusion(equal,eq_value(ctx_let(i,leftbody),ctx_let(i,rightbody)));
  Theorem allsame=fol_all_intro(all,logic_curry(equal));
  return use(proof_equation(fun_graph_congruence(c->s,n,leftbody,rightbody)),allsame);
}
PROFILE_STATIC_PROOF(action_cons,(Action*c),(c)){
  Symbol a=boolean.P0,l=boolean.P1,m=Y,word=term(c->cons,a,l),n=length(c,l),flag=active(c,a);
  Theorem number=logic_from_truth(boolean.True,list_truth(c->s,"list-length-natural",l,Y));
  Theorem size=chain(list_equation(c->s,"list-length-normalized",word,Y),list_equation(c->s,"list-cons-length",a,l));
  size=chain(size,opened(c->next,n,n));
  Theorem normal=exact(logic_close(use(named(c->s,"to-nat-identity",n,Y,2),number)));
  size=chain(size,proof_diagonal_congruence(c->succ,normal));
  Theorem start=opened(c->op,word,m);ThmBody graph=view(get_thm(start)->f,c->graph);
  start=chain(start,proof_congruence(c->graph,size,proof_refl(graph.y)));
  start=chain(start,exact(logic_close(use(list_truth(c->s,"list-graph-cons",n,graph.y),number))));
  ThmBody out=view(get_thm(start)->f,c->cons),leftgraph=view(out.y,c->graph);
  Theorem rawsize=chain(list_equation(c->s,"list-cons-length",a,l),opened(c->next,n,n));
  rawsize=chain(rawsize,proof_diagonal_congruence(c->succ,normal));
  Theorem zero=four_color_zero_successor_member(c->s,n);
  Theorem zero_succ=proof_congruence(sets.In,proof_refl(boolean.False),
    chain(opened(c->next,n,n),proof_diagonal_congruence(c->succ,normal)));
  zero=chain(proof_symm(zero_succ),zero);
  zero=chain(proof_congruence(sets.In,proof_refl(boolean.False),rawsize),zero);
  Theorem bound=logic_from_truth(boolean.True,proof_symm(zero));
  Theorem head=body_value(c,word,m,boolean.False,graph.y,bound);
  Theorem norm=exact(logic_close(use(list_truth(c->s,"to-list-identity",word,Y),
    logic_from_truth(boolean.True,list_truth(c->s,"list-cons-valid",a,l)))));
  Theorem headletter=chain(proof_congruence(c->at,norm,proof_refl(boolean.False)),list_equation(c->s,"list-cons-head",a,l));
  Symbol r=rank_at(c,word,boolean.False);
  head=qchain(head,fol_object_congruence(under(boolean.True,headletter),output(c,context.Bvar0,ctx_lift(bit_at(c,m,r)))));
  Theorem bitzero=fol_object_congruence(under(boolean.True,rank_zero(c,word)),bit_at(c,ctx_lift(m),context.Bvar0));
  head=qchain(head,fol_object_congruence(bitzero,output(c,ctx_lift(a),context.Bvar0)));
  Theorem headexact=exact(logic_close(head));
  Symbol h=output(c,a,bit_at(c,m,boolean.False)),yesvalue=term(c->op,l,unary(c->tail,m)),novalue=term(c->op,l,m),
    rest=ite(flag,yesvalue,novalue),target=term(c->cons,h,rest);
  Theorem branches[2];
  for(unsigned side=0;side<2;++side){
    bool yes=side==0;Symbol guard=both(boolean.True,yes?flag:unary(boolean.Not,flag)),tm=yes?unary(c->tail,m):m;
    Theorem condition=logic_and_right(logic_assume(guard));
    Theorem open=opened(c->op,l,tm);ThmBody right=view(get_thm(open)->f,c->graph);
    open=chain(open,proof_congruence(c->graph,list_equation(c->s,"list-length-normalized",l,Y),proof_refl(right.y)));
    Theorem tails=tail_values(c,guard,condition,yes,a,l,m,graph.y,leftgraph.y,right.y);
    tails=qchain(tails,under(guard,proof_symm(open)));
    tails=qchain(tails,logic_eq_symmetry(chosen(condition,flag,yesvalue,novalue,yes)));
    Theorem conshead=proof_congruence(c->cons,headexact,proof_refl(out.y));
    Theorem result=qchain(under(guard,chain(start,conshead)),
      fol_object_congruence(tails,term(c->cons,ctx_lift(h),context.Bvar0)));
    branches[side]=fol_align_conclusion(result,eq_value(term(c->op,word,m),target));
  }
  Theorem cases=logic_from_truth(boolean.True,proof_symm(bool_or_complement(flag)));
  return logic_close(logic_or_cases(cases,branches[0],branches[1]));
}
Theorem four_color_mask_action_cons(DefinitionState*s){
  Action c={.s=s,.nz=require_nonzero_colors(s),.xor=require_four_color_xor(s),.cons=require_list_cons(s),
    .tail=require_list_tail(s),.len=require_list_length(s),.normal=require_to_list(s),.at=require_graph_apply(s),
    .graph=require_function_graph(s),.nc=require_nat_cardinality(s),.succ=require_successor(s),
    .next=require_natural_successor(s),.nat=require_natural(s)};
  const char*listdeps[]={"list-length-normalized","list-cons-length","list-length-natural","list-graph-cons",
    "list-prefix-rank-cons","list-tail-bounded-value","to-list-identity","list-cons-valid","list-cons-head","list-cons-tail-value"};
  for(size_t k=0;k<sizeof(listdeps)/sizeof(*listdeps);++k)(void)list_truth(s,listdeps[k],X,Y);
  const char*setdeps[]={"nat-zero","nat-member","ordinal-subset-order","ordinal-successor-comparison"};
  for(size_t k=0;k<sizeof(setdeps)/sizeof(*setdeps);++k)(void)named(s,setdeps[k],X,Y,0);
  (void)named(s,"to-nat-identity",X,Y,2);(void)named(s,"cardinality-empty",X,Y,1);
  (void)named(s,"nat-cardinality-natural",X,Y,1);(void)fun_graph_congruence(s,X,Y,X);
  (void)four_color_zero_successor_member(s,X);
  FolOperator ops[]={{c.cons,0,2},{c.tail,0,1},{c.len,0,1},{c.normal,0,1},{c.at,0,2},{c.graph,2,2},
    {c.nc,0,1},{c.succ,0,1},{c.next,0,1},{c.nat,0,1},{require_to_nat(s),0,1},
    {prover_select(),2,2},{prover_intersection(),0,2},{c.xor,0,2}};
  FolFold folds[14];fol_operators_begin(folds,14,ops);
  FolFold data;fol_fold_function_data_begin(&data,prover_select());
  Theorem result=proof_refl(boolean.True);
  for(unsigned d=1;d<4;++d)for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b){
    unsigned p=(a<<2)|(b<<4)|((6-a-b)<<6);c.op=define_color_mask_action(s,d,p);c.dir=four_color_digit(s,d);c.rename=define_four_color_relabel(s,p);
    FolOperator op={c.rename,0,1};FolFold f;fol_operators_begin(&f,1,&op);
    Theorem fact=action_cons(&c);fol_operators_end(&f,1);
    result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,result),logic_from_truth(boolean.True,fact)));
  }
  fol_fold_end(&data);fol_operators_end(folds,14);return result;
}

/* Factor the action through its normalized word. The equality is a single
 * binder congruence from toList idempotence, not another rank induction. */
static Theorem action_normalized(void*data){
 Action*c=data;Symbol b=context.Bvar0,word=b,mask=ctx_lift(Y),
  letter=term(c->at,ctx_lift(word),b),
  ports=set_select(unary(c->len,word),active(c,letter)),
  rank=unary(c->nc,set_intersect2(ctx_lift(ports),b)),
  bit=both(set_in(rank,ctx_lift(unary(c->len,mask))),eq_value(term(c->at,ctx_lift(unary(c->normal,mask)),rank),boolean.True)),
  flipped=ite(both(set_in(b,ctx_lift(ports)),bit),term(c->xor,letter,c->dir),letter),
  body=term(c->graph,unary(c->len,word),ite(set_in(letter,c->nz),unary(c->rename,flipped),letter));
 Theorem normal=list_equation(c->s,"to-list-idempotent",X,Y);
 FolOperator ops[]={{c->normal,0,1},{c->len,0,1},{c->at,0,2},{c->graph,2,2},{prover_select(),2,2},{prover_intersection(),0,2},{c->nc,0,1},{c->xor,0,2},{c->rename,0,1}};
 FolFold folds[9];fol_operators_begin(folds,9,ops);
 Theorem result=exact(logic_close(fol_object_congruence(under(boolean.True,normal),body)));
 FolFold raw;fol_unfold_begin(&raw,c->op);
 result=chain(fol_equal(term(c->op,unary(c->normal,X),Y),get_thm(result)->out),result);
 result=chain(result,fol_equal(get_thm(result)->f,term(c->op,X,Y)));
 fol_fold_end(&raw);fol_operators_end(folds,9);return result;
}
Theorem four_color_mask_action_normalized(DefinitionState*s,unsigned d,unsigned p){
 Action c={.s=s,.op=define_color_mask_action(s,d,p),.dir=four_color_digit(s,d),.rename=define_four_color_relabel(s,p),
  .nz=require_nonzero_colors(s),.xor=require_four_color_xor(s),.len=require_list_length(s),.normal=require_to_list(s),
  .at=require_graph_apply(s),.graph=require_function_graph(s),.nc=require_nat_cardinality(s)};
 fol_prove_unary(c.normal);fol_prove_unary(c.len);fol_prove_unary(c.rename);fol_prove_unary(c.nc);
 char key[96];snprintf(key,sizeof(key),"four-color.mask-action-normalized.%u.%u.v1",d,p);
 return lemma_require(key,(ThmBody){term(c.op,unary(c.normal,X),Y),term(c.op,X,Y),X,Y},action_normalized,&c);
}
