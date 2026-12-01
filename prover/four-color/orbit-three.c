#include "internal.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "definitions/set-theory.h"
#include "prover/arithmetic/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"

typedef struct {
  DefinitionState *s;
  Symbol g,d,p,orbit,space,at,closed,card,succ,two,three,number;
  Symbol x[4],sets[3];
  Theorem typed[4],in[4],finite,closes,nativeCard,domain,injective;
} OrbitThree;

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol neg(Symbol a){return unary(boolean.Not,a);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}
static Theorem exact(Symbol g,Theorem equation){return truth(g,eq_introduce(equation));}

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

static Theorem rewrite(Theorem input,Theorem equal){
  return logic_eq_rewrite(fol_align_conclusion(input,view(get_thm(equal)->y,equality_axioms.Eq).x),equal);
}

static Theorem reject(Symbol test,Theorem failure){
  return fol_rewrite(logic_curry(failure),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem contradict(Theorem positive,Theorem negative,Symbol out){
  return logic_contradiction(positive,fol_align_conclusion(negative,neg(get_thm(positive)->y)),out);
}

static Theorem fact(const OrbitThree *v,const char *name,Symbol data,Symbol g){
  return truth(g,four_color_finitary_fact(v->s,name,v->space,data));
}

static Theorem set_fact(DefinitionState *s,const char *name,Symbol a,Symbol b,Symbol g){
  const SetTheoryChallenge *c=set_theory_challenge(name);
  Theorem t=require_set_theory_theorem(s,c);
  t=proof_trans(proof_equation(t),opened(require_set_theory_challenge(s,c),X,Y));
  return truth(g,proof_template_instantiate(t,a,b));
}

static Theorem card_fact(const OrbitThree *v,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,cardinal_truth(v->s,name,a,b));
}

static Symbol step(const OrbitThree *v,Symbol x){return term(v->at,v->p,x);}

static Theorem change_set(Theorem member,Symbol x,Theorem equal){
  Theorem move=fol_object_congruence(equal,set_in(ctx_lift(x),context.Bvar0));
  return rewrite(member,move);
}

static Theorem change_point(Theorem member,Symbol set,Theorem equal){
  Theorem move=fol_object_congruence(equal,set_in(context.Bvar0,ctx_lift(set)));
  return rewrite(member,move);
}

static Theorem to_cardinal(const OrbitThree *v,Symbol set,Theorem finite){
  return apply(card_fact(v,"finite-cardinality",set,Y,get_thm(finite)->x),finite);
}

static OrbitThree orbit_data(DefinitionState *s,Theorem given,bool triple){
  Symbol g=get_thm(given)->x,d=unary(boolean.P0,X),p=unary(boolean.P1,X),space=pair(d,p);
  Symbol orbit=term(require_finite_orbit(s),space,Y);
  Symbol succ=require_successor(s),two=sets.Two;
  OrbitThree v={.s=s,.g=g,.d=d,.p=p,.orbit=orbit,.space=space,.at=require_graph_apply(s),.closed=require_closed_under(s),
    .succ=succ,.card=require_cardinality(s),.two=two,.three=unary(succ,two),
    .number=triple?unary(succ,two):two,.x={Y}};
  Theorem input=logic_and_left(given),finite=logic_and_left(input),rest=logic_and_right(input);
  Theorem perm=logic_and_left(rest);
  v.typed[0]=logic_and_right(rest);
  for(unsigned i=1;i<4;++i)v.x[i]=step(&v,v.x[i-1]);
  v.sets[0]=set_singleton(Y);
  for(unsigned i=1;i<3;++i)v.sets[i]=set_union2(v.sets[i-1],set_singleton(v.x[i]));
  v.finite=apply(fact(&v,"orbit-finite",Y,g),finite);
  v.nativeCard=chain(logic_eq_symmetry(to_cardinal(&v,orbit,v.finite)),logic_and_right(given));
  Theorem carrier=four_color_finitary_fact(s,"permutation-closed-carrier",d,p);
  v.closes=apply(truth(g,carrier),perm);
  Theorem closed=apply(fact(&v,"orbit-closed",Y,g),v.closes);
  Theorem each=fol_rewrite(closed,opened(v.closed,orbit,p));
  v.in[0]=apply(fact(&v,"orbit-self",Y,g),v.typed[0]);
  Theorem subset=fact(&v,"orbit-subset",Y,g);
  for(unsigned i=1;i<(triple?4u:3u);++i){
    v.in[i]=apply(fol_all_eliminate(each,v.x[i-1]),v.in[i-1]);
    v.in[i]=fol_align_conclusion(v.in[i],set_in(v.x[i],orbit));
    Theorem path=apply(truth(g,set_subset_eliminate(v.x[i],orbit,d)),subset);
    v.typed[i]=apply(path,v.in[i]);
  }
  Theorem properties=fol_rewrite(perm,opened(require_permutation_on(s),d,p));
  v.injective=fol_align_conclusion(logic_and_left(properties),fun_injective(p));
  v.domain=fol_align_conclusion(logic_and_left(logic_and_right(properties)),eq_value(fun_domain(p),d));
  return v;
}

static Theorem cancel(const OrbitThree *v,unsigned i,unsigned j,Theorem equal){
  Symbol g=get_thm(equal)->x,a=v->x[i],b=v->x[j];
  Theorem domain=logic_eq_symmetry(logic_weaken(g,v->domain));
  Theorem x=change_set(logic_weaken(g,v->typed[i]),a,domain);
  Theorem y=change_set(logic_weaken(g,v->typed[j]),b,domain);
  Theorem premise=bool_implications_conjoin(logic_weaken(g,v->injective),bool_implications_conjoin(
    bool_implications_conjoin(x,y),equal));
  FolFold raw;fol_unfold_begin(&raw,v->at);
  Theorem result=compose(premise,fun_injective_values(v->p,a,b));
  result=fol_align_conclusion(result,eq_value(a,b));
  fol_fold_end(&raw);
  return result;
}

static Theorem successor_member(const OrbitThree *v,Symbol set,Symbol element,Theorem member,bool inBase){
  Symbol g=get_thm(member)->x,test=set_in(element,set),eq=eq_value(element,set);
  Theorem rule=set_fact(v->s,"successor-membership",set,element,g);
  rule=fol_align_conclusion(rule,eq_value(set_in(element,unary(v->succ,set)),term(boolean.Or,test,eq)));
  Theorem data=logic_or_intro(member,inBase?eq:test,!inBase);
  return rewrite(data,logic_eq_symmetry(rule));
}

static Theorem size_conflict(const OrbitThree *v,Theorem same,bool one,Symbol goal){
  Symbol g=get_thm(same)->x,small=one?boolean.True:v->two;
  Theorem member;
  if(one){
    Theorem equal=truth(g,eq_reflexive(small));
    member=successor_member(v,small,small,equal,false);
    member=fol_rewrite(member,proof_congruence(sets.In,proof_refl(small),arithmetic_successor_one(v->s)));
    if(v->number==v->three)member=successor_member(v,v->two,small,member,true);
  }else member=successor_member(v,v->two,v->two,truth(g,eq_reflexive(v->two)),false);
  Theorem impossible=change_set(member,small,fol_align_conclusion(same,eq_value(v->number,small)));
  return contradict(impossible,set_fact(v->s,"membership-irreflexive",small,Y,g),goal);
}

static Theorem first_distinct(const OrbitThree *v){
  Symbol test=eq_value(v->x[1],v->x[0]),g=both(v->g,test);
  Theorem law=apply(fact(v,"orbit-fixed-singleton",Y,g),bool_implications_conjoin(
    logic_weaken(g,v->closes),logic_weaken(g,v->typed[0])));
  Theorem singleton=rewrite(logic_and_right(logic_assume(g)),logic_eq_symmetry(law));
  Theorem size=fol_object_congruence(singleton,unary(v->card,context.Bvar0));
  Theorem one=card_fact(v,"cardinality-singleton",Y,X,g);
  Theorem same=chain(chain(logic_eq_symmetry(logic_weaken(g,v->nativeCard)),size),one);
  return reject(test,size_conflict(v,same,true,boolean.False));
}

static Theorem subset_add(const OrbitThree *v,Symbol prefix,unsigned i,Theorem subset){
  Symbol g=get_thm(subset)->x;
  Theorem pieces=bool_implications_conjoin(subset,logic_weaken(g,v->in[i]));
  return fol_rewrite_reverse(pieces,set_insert_subset(prefix,v->x[i],v->orbit));
}

static Theorem pair_closed(const OrbitThree *v,Theorem second){
  Symbol g=get_thm(second)->x,a=v->x[0],b=v->x[1],set=v->sets[1];
  Theorem d=opened(v->closed,set,v->p);
  Symbol q=get_thm(d)->f,x=fol_witness(q,false),local=both(g,set_in(x,set));
  Theorem in=fol_rewrite(logic_and_right(logic_assume(local)),set_insert_membership(x,v->sets[0],b));
  ThmBody alternatives=view(get_thm(in)->y,boolean.Or);
  Symbol cases[]={alternatives.x,alternatives.y},values[]={a,b},targets[]={b,a};
  Theorem rows[2];
  for(unsigned i=0;i<2;++i){
    Symbol guard=both(local,cases[i]);
    Theorem given=logic_and_right(logic_assume(guard));
    if(i==0)given=fol_rewrite(given,set_singleton_membership(x,a));
    given=fol_align_conclusion(given,eq_value(x,values[i]));
    Theorem next=fol_object_congruence(given,term(v->at,ctx_lift(v->p),context.Bvar0));
    if(i!=0)next=chain(next,logic_weaken(guard,second));
    Theorem same=truth(guard,eq_reflexive(targets[i]));
    if(i!=0)same=fol_rewrite_reverse(same,set_singleton_membership(targets[i],a));
    Theorem present=logic_or_intro(same,i!=0?eq_value(a,b):set_in(b,v->sets[0]),i==0);
    present=fol_rewrite_reverse(present,set_insert_membership(targets[i],v->sets[0],b));
    rows[i]=change_point(present,set,logic_eq_symmetry(next));
  }
  Theorem result=logic_or_cases(in,rows[0],rows[1]);
  return fol_rewrite_reverse(fol_all_intro(q,logic_curry(result)),d);
}

static Theorem pair_is_orbit(const OrbitThree *v,Theorem equation,Theorem subset){
  Symbol g=get_thm(equation)->x,a=v->x[0],b=v->x[1],set=v->sets[1];
  Theorem closed=pair_closed(v,equation);
  Theorem root=fol_rewrite_reverse(truth(g,eq_reflexive(a)),set_singleton_membership(a,a));
  Theorem there=fol_rewrite_reverse(logic_or_intro(root,eq_value(a,b),false),set_insert_membership(a,v->sets[0],b));
  Theorem carrier=fact(v,"orbit-subset",Y,g);
  Symbol gsub=both(set_subset(set,v->orbit),set_subset(v->orbit,v->d));
  Theorem bothSub=bool_implications_conjoin(logic_weaken(g,subset),carrier);
  Theorem sub=apply(truth(g,set_subset_transitive(set,v->orbit,v->d)),fol_align_conclusion(bothSub,gsub));
  Theorem least=apply(fact(v,"orbit-least",pair(a,set),g),bool_implications_conjoin(sub,bool_implications_conjoin(there,closed)));
  return fol_rewrite(bool_implications_conjoin(least,logic_weaken(g,subset)),set_extensionality(v->orbit,set));
}

static Theorem second_distinct(const OrbitThree *v,Theorem first,Theorem subset,Theorem pairSize){
  Symbol a=v->x[0],z=v->x[2],test=eq_value(z,a),g=both(v->g,test),b=v->x[1];
  Theorem same=pair_is_orbit(v,logic_and_right(logic_assume(g)),subset);
  Theorem size=fol_object_congruence(same,unary(v->card,context.Bvar0));
  size=chain(chain(logic_eq_symmetry(logic_weaken(g,v->nativeCard)),size),logic_weaken(g,pairSize));
  Theorem notA=reject(test,size_conflict(v,size,false,boolean.False));

  test=eq_value(z,b);g=both(v->g,test);
  Theorem notB=reject(test,contradict(cancel(v,1,0,logic_and_right(logic_assume(g))),
    logic_weaken(g,first),boolean.False));
  return bool_implications_conjoin(notA,notB);
}

static Theorem triple_is_orbit(const OrbitThree *v,Theorem subset,Theorem size){
  Symbol g=v->g,a=v->sets[2],b=v->orbit,test=eq_value(a,b),no=both(g,neg(test));
  Theorem absent=logic_and_right(logic_assume(no));
  Theorem shape=bool_implications_conjoin(logic_weaken(no,v->finite),bool_implications_conjoin(logic_weaken(no,subset),absent));
  Theorem strictly=apply(card_fact(v,"finite-proper-subset-cardinality",a,b,no),shape);
  strictly=change_point(strictly,unary(v->card,b),logic_weaken(no,size));
  strictly=change_set(strictly,v->three,logic_weaken(no,v->nativeCard));
  Theorem impossible=contradict(strictly,set_fact(v->s,"membership-irreflexive",v->three,Y,no),test);
  Theorem yes=logic_and_right(logic_assume(both(g,test)));
  return logic_eq_symmetry(logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),yes,impossible));
}

static Theorem fourth_is_first(const OrbitThree *v,Theorem classes,Theorem notA,Theorem notB){
  Symbol g=v->g,w=v->x[3],a=v->x[0],b=v->x[1],c=v->x[2],aim=eq_value(w,a);
  Theorem member=change_set(v->in[3],w,classes);
  Theorem unionParts=fol_rewrite(member,set_insert_membership(w,v->sets[1],c));
  Symbol local=both(g,set_in(w,v->sets[1])),last=both(g,eq_value(w,c));
  Theorem firstTwo=fol_rewrite(logic_and_right(logic_assume(local)),set_insert_membership(w,v->sets[0],b));
  Symbol first=both(local,set_in(w,v->sets[0])),second=both(local,eq_value(w,b));
  Theorem atFirst=fol_rewrite(logic_and_right(logic_assume(first)),set_singleton_membership(w,a));
  atFirst=fol_align_conclusion(atFirst,aim);
  Theorem atSecond=contradict(cancel(v,2,0,logic_and_right(logic_assume(second))),logic_weaken(second,notA),aim);
  Theorem atLast=contradict(cancel(v,2,1,logic_and_right(logic_assume(last))),logic_weaken(last,notB),aim);
  return logic_or_cases(unionParts,logic_or_cases(firstTwo,atFirst,atSecond),atLast);
}

static Theorem pair_cardinality(const OrbitThree *v,Theorem first,Theorem *finite){
  Symbol g=v->g,a=v->sets[0];
  Theorem fresh=fol_rewrite_reverse(first,proof_diagonal_congruence(boolean.Not,set_singleton_membership(v->x[1],v->x[0])));
  Theorem singleton=card_fact(v,"finite-singleton",Y,X,g);
  Theorem size1=apply(card_fact(v,"finite-insert",a,v->x[1],g),bool_implications_conjoin(singleton,fresh));
  *finite=logic_and_left(size1);
  Theorem one=card_fact(v,"cardinality-singleton",Y,X,g);
  Theorem toTwo=fol_object_congruence(one,unary(v->succ,context.Bvar0));
  return chain(chain(logic_and_right(size1),toTwo),exact(g,arithmetic_successor_one(v->s)));
}

static Theorem triple_cardinality(const OrbitThree *v,Theorem finite,Theorem pairSize,Theorem notA,Theorem notB){
  Symbol g=get_thm(notA)->x,a=v->sets[0],b=v->sets[1],c=v->x[2];
  Theorem r=proof_diagonal_congruence(boolean.Not,set_singleton_membership(c,v->x[0]));
  Theorem missing=fol_rewrite_reverse(notA,r);
  Symbol tests[]={set_in(c,a),eq_value(c,v->x[1])};
  Symbol deny=neg(term(boolean.Or,tests[0],tests[1]));
  Theorem off=fol_rewrite(bool_implications_conjoin(missing,notB),
    boolean_equation(both(neg(tests[0]),neg(tests[1])),deny,2,tests));
  off=fol_rewrite_reverse(off,proof_diagonal_congruence(boolean.Not,set_insert_membership(c,a,v->x[1])));
  Theorem insertion=apply(card_fact(v,"finite-insert",b,c,g),bool_implications_conjoin(finite,off));
  return chain(logic_and_right(insertion),fol_object_congruence(pairSize,unary(v->succ,context.Bvar0)));
}

static Theorem pair_subset(const OrbitThree *v){
  Symbol a=v->sets[0],g=v->g;
  Theorem sub0=subset_add(v,boolean.False,0,truth(g,set_empty_subset(v->orbit)));
  sub0=fol_rewrite(sub0,proof_congruence(sets.Subset,set_union_empty(a),proof_refl(v->orbit)));
  return subset_add(v,a,1,sub0);
}

static Theorem orbit_three(const OrbitThree *v){
  Theorem first=first_distinct(v),sub1=pair_subset(v),sub2=subset_add(v,v->sets[1],2,sub1);
  Theorem finite,pairSize=pair_cardinality(v,first,&finite);
  Theorem second=second_distinct(v,first,sub1,pairSize);
  Theorem notA=logic_and_left(second),notB=logic_and_right(second);
  Theorem tripleSize=triple_cardinality(v,finite,pairSize,notA,notB);
  Theorem classes=triple_is_orbit(v,sub2,tripleSize);
  Theorem closes=fourth_is_first(v,classes,notA,notB);
  return bool_implications_conjoin(closes,bool_implications_conjoin(bool_implications_conjoin(first,second),classes));
}

static Theorem orbit_two(const OrbitThree *v){
  Symbol g=v->g,x=v->x[0],z=v->x[2],y=v->x[1],test=eq_value(z,x),no=both(g,neg(test));
  Theorem first=first_distinct(v),sub1=pair_subset(v),sub2=subset_add(v,v->sets[1],2,sub1);
  Theorem finite,pairSize=pair_cardinality(v,first,&finite);
  Symbol dy=eq_value(z,y),dyYes=both(no,dy);
  Theorem cancelY=cancel(v,1,0,logic_and_right(logic_assume(dyYes)));
  Theorem notY=reject(dy,contradict(cancelY,logic_weaken(dyYes,first),boolean.False));
  Theorem size=triple_cardinality(v,logic_weaken(no,finite),logic_weaken(no,pairSize),
    logic_and_right(logic_assume(no)),notY);
  Theorem monotone=apply(card_fact(v,"finite-subset-cardinality",v->sets[2],v->orbit,no),
    bool_implications_conjoin(logic_weaken(no,v->finite),logic_weaken(no,sub2)));
  Theorem member=successor_member(v,v->two,v->two,truth(no,eq_reflexive(v->two)),false);
  member=change_set(member,v->two,logic_eq_symmetry(size));
  Symbol small=unary(v->card,v->sets[2]),large=unary(v->card,v->orbit);
  Theorem bounds=apply(truth(no,set_subset_eliminate(v->two,small,large)),monotone);
  Theorem impossible=change_set(apply(bounds,member),v->two,logic_weaken(no,v->nativeCard));
  Theorem refute=contradict(impossible,set_fact(v->s,"membership-irreflexive",v->two,Y,no),test);
  Theorem yes=logic_and_right(logic_assume(both(g,test)));
  Theorem cycle=logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),yes,refute);
  Theorem exactPair=pair_is_orbit(v,cycle,sub1);
  return bool_implications_conjoin(cycle,bool_implications_conjoin(first,exactPair));
}

Theorem four_color_short_orbit(DefinitionState *s,Symbol target,bool triple){
  ScratchMark mark=theory_scratch_mark();
  const char *deps[]={"orbit-finite","orbit-closed","orbit-self","orbit-subset","orbit-least","orbit-fixed-singleton",
    "permutation-closed-carrier"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  const char *cards[]={"finite-cardinality","finite-singleton","finite-insert","cardinality-singleton",
    "finite-proper-subset-cardinality"};
  for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
  if(!triple)(void)cardinal_truth(s,"finite-subset-cardinality",X,Y);
  (void)set_fact(s,"successor-membership",X,Y,boolean.True);
  (void)set_fact(s,"membership-irreflexive",X,Y,boolean.True);
  (void)arithmetic_successor_one(s);
  (void)fun_injective_values(X,X,Y);
  FolOperator ops[]={{require_finite_orbit(s),0,2},{require_closed_under(s),0,2},{require_permutation_on(s),0,2},
    {require_graph_apply(s),0,2},{require_cardinality(s),0,1},{require_nat_cardinality(s),0,1},
    {require_finite(s),0,1},{require_successor(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  OrbitThree v=orbit_data(s,logic_assume(law.x),triple);
  Theorem result=fol_align_conclusion(triple?orbit_three(&v):orbit_two(&v),law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

Theorem four_color_orbit_period_two(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"orbit-self","orbit-subset","orbit-closed","orbit-least"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const cards[]={"finite-cardinality","finite-singleton","finite-insert","cardinality-singleton"};
  for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
  (void)arithmetic_successor_one(s);
  FolOperator ops[]={{require_finite_orbit(s),0,2},{require_graph_apply(s),0,2},{require_closed_under(s),0,2},
    {require_cardinality(s),0,1},{require_nat_cardinality(s),0,1},{require_finite(s),0,1},{require_successor(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=law.x,d=unary(boolean.P0,X),p=unary(boolean.P1,X),space=pair(d,p);
  Symbol card=require_cardinality(s),orbit=term(require_finite_orbit(s),space,Y);
  OrbitThree v={.s=s,.g=g,.d=d,.p=p,.space=space,.orbit=orbit,.at=require_graph_apply(s),
    .closed=require_closed_under(s),.succ=require_successor(s),.card=card,.two=sets.Two,.x={Y}};
  v.x[1]=step(&v,Y);v.sets[0]=set_singleton(Y);v.sets[1]=set_union2(v.sets[0],set_singleton(v.x[1]));
  Theorem input=logic_assume(g),fields=logic_and_right(input),returns=logic_and_right(fields);
  v.in[0]=apply(fact(&v,"orbit-self",Y,g),logic_and_left(fields));
  Theorem closed=apply(fact(&v,"orbit-closed",Y,g),logic_and_left(input));
  Theorem rows=fol_rewrite(closed,opened(v.closed,orbit,p));
  v.in[1]=apply(fol_all_eliminate(rows,Y),v.in[0]);
  Theorem shape=pair_is_orbit(&v,logic_and_left(returns),pair_subset(&v));
  Theorem finite;
  Theorem size=pair_cardinality(&v,logic_and_right(returns),&finite);
  Theorem form=fol_object_congruence(shape,unary(require_nat_cardinality(s),context.Bvar0));
  Theorem result=chain(chain(form,to_cardinal(&v,v.sets[1],finite)),size);
  result=fol_align_conclusion(result,law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
