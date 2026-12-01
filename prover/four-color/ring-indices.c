#include "internal.h"
#include "definitions/four-color/masks.h"
#include "definitions/four-color/structure.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/sets/theorems.h"
#include <string.h>

typedef struct {
  DefinitionState *s;
  Symbol n, reverse, successor, next, intSuccessor, natural, add, toInt;
} RingIndex;

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol neg(Symbol a){return unary(boolean.Not,a);}
static Theorem truth(Symbol guard,Theorem law){return logic_from_truth(guard,proof_equation(law));}

static Theorem apply(Theorem implication,Theorem premise){
  Symbol expected=view(get_thm(implication)->y,boolean.Impl).x;
  return logic_apply(implication,fol_align_conclusion(premise,expected));
}

static Theorem compose(Theorem premise,Theorem law){
  Symbol expected=get_thm(law)->x;
  return bool_implication_transitive(fol_align_conclusion(premise,expected),law);
}

static Theorem rewrite(Theorem premise,Theorem eq){
  Symbol expected=view(get_thm(eq)->y,equality_axioms.Eq).x;
  return logic_eq_rewrite(fol_align_conclusion(premise,expected),eq);
}

static Theorem named(const RingIndex *r,bool arithmetic,const char *name,Symbol x,Symbol y){
  DefinitionState *s=r->s;
  const DefinitionChallenge *c=arithmetic?arithmetic_challenge(name):set_theory_challenge(name);
  Theorem law=arithmetic?require_arithmetic_theorem(s,c):require_set_theory_theorem(s,c);
  Theorem description=opened(definition_require(s,&c->recipe),X,Y);
  law=proof_trans(proof_equation(law),description);
  return proof_template_instantiate(law,x,y);
}

static Symbol reverse(const RingIndex *r,Symbol i){return term(r->reverse,r->n,i);}
static Symbol successor(const RingIndex *r,Symbol i){return unary(r->successor,i);}
static Symbol next(const RingIndex *r,Symbol i){return unary(r->next,i);}
static Symbol add(const RingIndex *r,Symbol a,Symbol b){return term(r->add,a,b);}

static Theorem bound(const RingIndex *r,Symbol i,Theorem natural,Theorem member){
  Symbol guard=get_thm(member)->x,j=reverse(r,i);
  Theorem law=four_color_finitary_fact(r->s,"color-reverse-index-bound",r->n,i);
  Theorem result=apply(truth(guard,law),bool_implications_conjoin(natural,member));
  return fol_align_conclusion(result,both(unary(r->natural,j),set_in(j,r->n)));
}

static Theorem partition(const RingIndex *r,Symbol i,Theorem natural,Theorem member){
  Symbol guard=get_thm(member)->x;
  Theorem law=four_color_finitary_fact(r->s,"color-reverse-index-partition",r->n,i);
  Theorem result=apply(truth(guard,law),bool_implications_conjoin(natural,member));
  return fol_align_conclusion(result,eq_value(add(r,successor(r,i),reverse(r,i)),r->n));
}

static Theorem unary_eq(Symbol op,Theorem equality,Symbol a,Symbol b){
  Theorem result=fol_object_congruence(equality,unary(op,context.Bvar0));
  return fol_align_conclusion(result,eq_value(unary(op,a),unary(op,b)));
}

static Theorem binary_eq(Symbol op,Theorem equality,Symbol a,Symbol b,Symbol fixed,bool second){
  Symbol body=second?term(op,ctx_lift(fixed),context.Bvar0):term(op,context.Bvar0,ctx_lift(fixed));
  Symbol left=second?term(op,fixed,a):term(op,a,fixed),right=second?term(op,fixed,b):term(op,b,fixed);
  return fol_align_conclusion(fol_object_congruence(equality,body),eq_value(left,right));
}

static Theorem int_identity(const RingIndex *r,Symbol x,Theorem natural){
  Symbol guard=get_thm(natural)->x;
  Theorem integer=apply(truth(guard,named(r,true,"int-natural",x,Y)),natural);
  return fol_align_conclusion(apply(truth(guard,named(r,true,"to-int-identity",x,Y)),integer),
    eq_value(unary(r->toInt,x),x));
}

static Theorem cancel_prefix(const RingIndex *r,Symbol prefix,Symbol a,Symbol b,
    Theorem equality,Theorem na,Theorem nb){
  Symbol guard=get_thm(equality)->x;
  Theorem cancel=named(r,true,"int-add-cancel-left",pair(a,b),prefix);
  Theorem canceled=apply(truth(guard,cancel),equality);
  canceled=fol_align_conclusion(canceled,eq_value(unary(r->toInt,a),unary(r->toInt,b)));
  Theorem left=logic_eq_symmetry(int_identity(r,a,na)),right=int_identity(r,b,nb);
  return logic_eq_transitive(logic_eq_transitive(left,canceled),right);
}

static Theorem successor_move(const RingIndex *r,Symbol a,Symbol b,Theorem na,Theorem nb){
  Symbol g=get_thm(na)->x,sa=successor(r,a),sb=successor(r,b),
    ia=unary(r->intSuccessor,a),ib=unary(r->intSuccessor,b);
  Theorem an=apply(truth(g,named(r,true,"int-succ-natural",a,Y)),na);
  Theorem bn=apply(truth(g,named(r,true,"int-succ-natural",b,Y)),nb);
  an=fol_align_conclusion(an,eq_value(ia,sa));bn=fol_align_conclusion(bn,eq_value(ib,sb));
  Theorem left=binary_eq(r->add,logic_eq_symmetry(an),sa,ia,b,false);
  Theorem right=binary_eq(r->add,bn,ib,sb,a,true);
  Theorem stepL=truth(g,named(r,true,"int-add-succ-left",a,b));
  Theorem stepR=truth(g,named(r,true,"int-add-succ-right",a,b));
  stepL=fol_align_conclusion(stepL,eq_value(add(r,ia,b),unary(r->intSuccessor,add(r,a,b))));
  stepR=fol_align_conclusion(stepR,eq_value(add(r,a,ib),unary(r->intSuccessor,add(r,a,b))));
  Theorem same=logic_eq_transitive(stepL,logic_eq_symmetry(stepR));
  return logic_eq_transitive(logic_eq_transitive(left,same),right);
}

static Theorem index_natural(const RingIndex *r,Symbol i,Theorem natural,Theorem member){
  return apply(truth(get_thm(member)->x,named(r,false,"nat-member",r->n,i)),
    bool_implications_conjoin(natural,member));
}

static Theorem ordinal_successor(const RingIndex *r,Symbol i,Theorem natural){
  Symbol guard=get_thm(natural)->x,normal=unary(require_to_nat(r->s),i);
  Theorem value=apply(truth(guard,named(r,true,"to-nat-identity",i,Y)),natural);
  value=fol_align_conclusion(value,eq_value(normal,i));
  Theorem congruence=unary_eq(r->successor,value,normal,i);
  Theorem unfolded=truth(guard,eq_introduce(opened(r->next,i,i)));
  unfolded=fol_align_conclusion(unfolded,eq_value(next(r,i),successor(r,normal)));
  return logic_eq_transitive(unfolded,congruence);
}

static Theorem twice_reversed(const RingIndex *r,Symbol guard){
  Symbol i=Y,j=reverse(r,i),k=reverse(r,j);
  Theorem given=logic_assume(guard),natural=logic_and_left(given),member=logic_and_right(given);
  Theorem ni=index_natural(r,i,natural,member),jinfo=bound(r,i,natural,member),nj=logic_and_left(jinfo);
  Theorem jMember=logic_and_right(jinfo),nk=logic_and_left(bound(r,j,natural,jMember));
  Theorem atI=partition(r,i,natural,member),atJ=partition(r,j,natural,jMember);
  Theorem commute=truth(guard,named(r,true,"int-add-comm",successor(r,i),j));
  commute=fol_align_conclusion(commute,eq_value(add(r,successor(r,i),j),add(r,j,successor(r,i))));
  Theorem moved=successor_move(r,j,i,nj,ni);
  Theorem other=logic_eq_transitive(logic_eq_transitive(moved,logic_eq_symmetry(commute)),atI);
  Theorem sums=logic_eq_transitive(atJ,logic_eq_symmetry(other));
  return cancel_prefix(r,successor(r,j),k,i,sums,nk,ni);
}

/* The native subtraction reads the same reversed index as the semantic ring. */
static Theorem native_reverse(const RingIndex *r,Symbol guard,Symbol sub){
  Symbol i=Y,j=reverse(r,i),prefix=successor(r,i),nativePrefix=next(r,i);
  Theorem given=logic_assume(guard),natural=logic_and_left(given),member=logic_and_right(given);
  Theorem ni=index_natural(r,i,natural,member);
  Theorem prefixNatural=apply(truth(guard,named(r,false,"nat-successor",i,Y)),ni);
  Theorem remaining=logic_and_left(bound(r,i,natural,member));
  Theorem partitionEq=partition(r,i,natural,member);
  Theorem endpoint=binary_eq(sub,logic_eq_symmetry(partitionEq),r->n,add(r,prefix,j),prefix,false);
  Theorem step=ordinal_successor(r,i,ni);
  Theorem prefixEq=binary_eq(sub,step,nativePrefix,prefix,r->n,true);
  Theorem difference=apply(truth(guard,four_color_subtract_sum(r->s,prefix,j)),
    bool_implications_conjoin(remaining,prefixNatural));
  difference=fol_align_conclusion(difference,eq_value(term(sub,add(r,prefix,j),prefix),j));
  return logic_eq_transitive(logic_eq_transitive(prefixEq,endpoint),difference);
}

static Theorem select_rule(Symbol c,Symbol a,Symbol b,bool yes){
  Symbol guard=yes?c:neg(c);
  Theorem result;
  if(yes)result=proof_trans(ite_same_then(c,a,b,a),ite_diagonal(c,a));
  else{
    Theorem swapped=ite_rewrite(proof_refl(guard),proof_symm(ite_swap(c,b,a)),proof_refl(b));
    result=proof_trans(swapped,ite_same_then(guard,b,a,b));
    result=proof_trans(result,ite_diagonal(guard,b));
  }
  return conditional_predicate_with_round(conditional_selection(guard,ite(c,a,b),yes?a:b,result),
    logic_proposition(guard));
}

static Theorem index_distinct(const RingIndex *r,Symbol j,Theorem member){
  Symbol g=get_thm(member)->x,eq=eq_value(j,r->n),local=both(g,eq);
  Theorem change=logic_eq_argument(sets.In,logic_and_right(logic_assume(local)),r->n,false);
  Theorem self=rewrite(logic_weaken(local,member),change);
  Theorem irreflexive=truth(local,named(r,false,"membership-irreflexive",r->n,Y));
  irreflexive=fol_align_conclusion(irreflexive,neg(set_in(r->n,r->n)));
  Theorem no=logic_curry(logic_contradiction(self,irreflexive,boolean.False));
  Symbol implication=term(boolean.Impl,eq,boolean.False),atoms[]={eq};
  return fol_rewrite(no,boolean_equation(implication,neg(eq),1,atoms));
}

static Theorem reverse_cyclic_case(const RingIndex *r,Symbol guard,Theorem natural,
    Theorem member,Theorem cyclicMember,bool last){
  Symbol i=Y,si=successor(r,i),ni=next(r,i),condition=eq_value(ni,r->n),ri=reverse(r,i);
  Symbol j=ite(condition,boolean.False,ni),outer=reverse(r,j),step=next(r,outer);
  Symbol local=both(guard,last?condition:neg(condition));
  natural=logic_weaken(local,natural);member=logic_weaken(local,member);
  cyclicMember=logic_weaken(local,cyclicMember);
  Theorem index=index_natural(r,i,natural,member),normal=ordinal_successor(r,i,index);
  Theorem jEq=compose(logic_and_right(logic_assume(local)),select_rule(condition,boolean.False,ni,last));
  Symbol k=last?boolean.False:si;
  if(!last)jEq=logic_eq_transitive(jEq,normal);
  Theorem kMember=rewrite(cyclicMember,logic_eq_argument(sets.In,jEq,r->n,false));
  Theorem reverseEq=binary_eq(r->reverse,jEq,j,k,r->n,true);
  Symbol rk=reverse(r,k);
  Theorem rkNatural=logic_and_left(bound(r,k,natural,kMember));
  Theorem outsideStep=logic_eq_transitive(unary_eq(r->next,reverseEq,outer,rk),ordinal_successor(r,rk,rkNatural));
  Symbol finishCondition=eq_value(step,r->n);
  if(last){
    Theorem end=logic_eq_transitive(logic_eq_symmetry(normal),logic_and_right(logic_assume(local)));
    Theorem lastValue=four_color_finitary_fact(r->s,"color-reverse-index-last",i,Y);
    lastValue=apply(truth(local,lastValue),index);
    lastValue=fol_align_conclusion(lastValue,eq_value(term(r->reverse,si,i),boolean.False));
    Theorem riZero=logic_eq_transitive(binary_eq(r->reverse,logic_eq_symmetry(end),r->n,si,i,false),lastValue);
    Theorem part=partition(r,k,natural,kMember);
    Theorem zeroSuccessor=truth(local,eq_introduce(arithmetic_successor_zero(r->s)));
    zeroSuccessor=fol_align_conclusion(zeroSuccessor,eq_value(successor(r,boolean.False),boolean.True));
    Theorem onePlus=logic_eq_transitive(logic_eq_symmetry(binary_eq(r->add,zeroSuccessor,
      successor(r,boolean.False),boolean.True,rk,false)),part);
    Theorem comm=truth(local,named(r,true,"int-add-comm",rk,boolean.True));
    comm=fol_align_conclusion(comm,eq_value(add(r,rk,boolean.True),add(r,boolean.True,rk)));
    Theorem successorSum=arithmetic_natural_successor_add(r->s,rkNatural);
    successorSum=fol_align_conclusion(successorSum,eq_value(successor(r,rk),add(r,rk,boolean.True)));
    Theorem wraps=logic_eq_transitive(logic_eq_transitive(logic_eq_transitive(outsideStep,successorSum),comm),onePlus);
    Theorem selected=compose(fol_align_conclusion(wraps,finishCondition),select_rule(finishCondition,boolean.False,step,true));
    return logic_eq_transitive(selected,logic_eq_symmetry(riZero));
  }

  Theorem siNatural=index_natural(r,si,natural,kMember);
  Theorem partI=partition(r,i,natural,member),partK=partition(r,si,natural,kMember);
  Theorem moved=successor_move(r,si,rk,siNatural,rkNatural);
  Theorem sum=logic_eq_transitive(logic_eq_symmetry(moved),partK);
  Theorem sizes=logic_eq_transitive(sum,logic_eq_symmetry(partI));
  Theorem nextNatural=apply(truth(local,named(r,false,"nat-successor",rk,Y)),rkNatural);
  Theorem riInfo=bound(r,i,natural,member);
  Theorem same=cancel_prefix(r,si,successor(r,rk),ri,sizes,nextNatural,logic_and_left(riInfo));
  outsideStep=logic_eq_transitive(outsideStep,same);
  Theorem stepMember=rewrite(logic_and_right(riInfo),
    logic_eq_argument(sets.In,logic_eq_symmetry(outsideStep),r->n,false));
  Theorem nowrap=index_distinct(r,step,stepMember);
  Theorem selected=compose(nowrap,select_rule(finishCondition,boolean.False,step,false));
  return logic_eq_transitive(selected,outsideStep);
}

static Theorem reverse_cyclic(const RingIndex *r,Symbol guard){
  Theorem member=logic_assume(guard);
  Theorem natural=truth(guard,list_truth(r->s,"list-length-natural",X,Y));
  Theorem cyclicMember=apply(truth(guard,list_truth(r->s,"list-cyclic-index",X,Y)),member);
  Symbol i=Y,si=next(r,i),condition=eq_value(si,r->n),j=ite(condition,boolean.False,si);
  cyclicMember=fol_align_conclusion(cyclicMember,set_in(j,r->n));
  Theorem yes=reverse_cyclic_case(r,guard,natural,member,cyclicMember,true);
  Theorem no=reverse_cyclic_case(r,guard,natural,member,cyclicMember,false);
  Theorem cases=truth(guard,proof_symm(bool_or_complement(condition)));
  return logic_or_cases(cases,yes,no);
}

static Symbol cyclic_next(const RingIndex *r,Symbol i){
  Symbol j=next(r,i);
  return ite(eq_value(j,r->n),boolean.False,j);
}

static Theorem cyclic_inverse(const RingIndex *r,Symbol guard){
  DefinitionState *s=r->s;Symbol i=Y,ri=reverse(r,i),sri=cyclic_next(r,ri),bi=reverse(r,sri),
    si=cyclic_next(r,i),rsi=reverse(r,si),srsi=cyclic_next(r,rsi);
  Theorem member=logic_assume(guard),natural=truth(guard,list_truth(s,"list-length-natural",X,Y));
  Theorem riBound=logic_and_right(bound(r,i,natural,member));
  Theorem sriBound=apply(truth(guard,list_truth(s,"list-cyclic-index",X,ri)),riBound);
  sriBound=fol_align_conclusion(sriBound,set_in(sri,r->n));
  Theorem biBound=logic_and_right(bound(r,sri,natural,sriBound));
  Theorem twice=four_color_finitary_fact(s,"ring-reverse-index-involution",r->n,i);
  twice=apply(truth(guard,twice),bool_implications_conjoin(natural,member));
  twice=fol_align_conclusion(twice,eq_value(reverse(r,ri),i));
  Theorem law=four_color_finitary_fact(s,"ring-reverse-cyclic-index",X,ri);
  Theorem left=apply(truth(guard,law),riBound);
  left=fol_align_conclusion(left,eq_value(cyclic_next(r,bi),reverse(r,ri)));
  left=logic_eq_transitive(left,twice);
  law=four_color_finitary_fact(s,"ring-reverse-cyclic-index",X,i);
  Theorem right=apply(truth(guard,law),member);
  right=fol_align_conclusion(right,eq_value(srsi,ri));
  right=binary_eq(r->reverse,right,srsi,ri,r->n,true);
  right=logic_eq_transitive(right,twice);
  return bool_implications_conjoin(biBound,bool_implications_conjoin(left,right));
}

Theorem four_color_ring_index(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  bool inverse=!strcmp(name,"ring-cyclic-inverse"),cyclic=!strcmp(name,"ring-reverse-cyclic-index");
  bool native=!strcmp(name,"reflection-reverse-index");
  bool fromList=inverse||cyclic;
  RingIndex r={s,fromList?unary(require_list_length(s),X):X,require_color_reverse_index(s),
    require_successor(s),require_natural_successor(s),require_integer_successor(s),require_natural(s),
    require_integer_add(s),require_to_int(s)};
  const char *reversal[]={"color-reverse-index-bound","color-reverse-index-partition","color-reverse-index-last"};
  for(unsigned i=0;i<3;++i)(void)four_color_finitary_fact(s,reversal[i],X,Y);
  const char *arithmetic[]={"int-add-succ-left","int-add-succ-right","int-add-comm",
    "int-succ-natural","int-natural","to-int-identity","int-add-cancel-left","to-nat-identity"};
  for(unsigned i=0;i<sizeof(arithmetic)/sizeof(*arithmetic);++i)(void)named(&r,true,arithmetic[i],X,Y);
  (void)named(&r,false,"nat-member",X,Y);
  if(fromList){
    (void)list_truth(s,"list-length-natural",X,Y);(void)list_truth(s,"list-cyclic-index",X,Y);
    (void)named(&r,false,"membership-irreflexive",X,Y);(void)named(&r,false,"nat-successor",X,Y);
  }
  if(inverse){
    (void)four_color_finitary_fact(s,"ring-reverse-index-involution",X,Y);
    (void)four_color_finitary_fact(s,"ring-reverse-cyclic-index",X,Y);
  }
  Symbol sub=native?four_color_structure_require(s,SC_SUB):0;
  if(native){
    (void)four_color_subtract_sum(s,X,Y);
    (void)named(&r,false,"nat-successor",X,Y);
  }
  FolOperator operators[]={{r.add,0,2},{r.natural,0,1},{r.reverse,0,2},
    {r.next,0,1},{r.intSuccessor,0,1},{r.toInt,0,1},{require_to_nat(s),0,1}};
  FolFold folds[7];fol_operators_begin(folds,7,operators);
  FolFold nativeFold;
  if(native)fol_fold_begin(&nativeFold,sub);
  Theorem result=inverse?cyclic_inverse(&r,statement.x):cyclic?reverse_cyclic(&r,statement.x):
    native?native_reverse(&r,statement.x,sub):twice_reversed(&r,statement.x);
  if(native)fol_fold_end(&nativeFold);
  fol_operators_end(folds,7);
  return theory_scratch_return(mark,fol_align_conclusion(result,statement.y));
}
