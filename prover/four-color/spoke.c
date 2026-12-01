#include "internal.h"
#include "definitions/auxiliary.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/masks.h"
#include "definitions/four-color/patch.h"
#include "definitions/four-color/replacements.h"
#include "definitions/four-color/snip.h"
#include "definitions/four-color/spoke.h"
#include "definitions/four-color/walkup.h"
#include "definitions/graphs.h"
#include "definitions/set-theory.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite.h"
#include "prover/sets/algebra.h"
#include "prover/sets/basic.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"

#include <string.h>

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol z){return unary(boolean.P0,z);}
static Symbol p1(Symbol z){return unary(boolean.P1,z);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}
static Theorem exact(Symbol g,Theorem equal){return truth(g,eq_introduce(equal));}
static Theorem fact(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  return truth(g,four_color_finitary_fact(s,name,x,y));
}
static Theorem list(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  return truth(g,list_truth(s,name,x,y));
}
static Theorem apply(Theorem law,Theorem argument){
  return logic_apply(law,fol_align_conclusion(argument,view(get_thm(law)->y,boolean.Impl).x));
}
static Theorem chain(Theorem first,Theorem second){
  ThmBody a=view(get_thm(first)->y,equality_axioms.Eq),b=view(get_thm(second)->y,equality_axioms.Eq);
  return logic_eq_transitive(first,fol_align_conclusion(second,eq_value(a.y,b.y)));
}
static Theorem rewrite(Theorem proof,Theorem equal){
  ThmBody row=view(get_thm(equal)->y,equality_axioms.Eq);
  return logic_eq_rewrite(fol_align_conclusion(proof,row.x),equal);
}

typedef struct {
  DefinitionState *s;
  Symbol g,d,f,space,start,end,word,normal,size,area,body,at;
  Theorem finite,permutation,startLive,closed;
  Theorem typed,nonempty,injective,head,last,path,returns,range;
} OrbitCycleProof;

static Theorem cycle_choice_equation(Symbol op,Symbol x,Symbol y,Symbol chosen){
  Theorem definition=opened(op,x,y);
  FolFold raw;
  fol_unfold_begin(&raw,op);
  Theorem equation=proof_trans(definition,fol_equal(get_thm(definition)->f,chosen));
  fol_fold_end(&raw);
  return equation;
}

static void orbit_cycle_choose(OrbitCycleProof *v,Theorem input){
  DefinitionState *s=v->s;
  Symbol g=get_thm(input)->x,b=context.Bvar0;
  v->g=g;v->d=p0(X);v->f=p1(X);v->start=Y;
  v->space=pair(v->d,v->f);
  Symbol predecessor=require_orbit_cycle_predecessor(s),wordOp=require_orbit_cycle_word(s),orbit=require_finite_orbit(s),
    normalize=require_to_list(s),len=require_list_length(s),pathOp=require_finite_orbit_path(s),fn=require_graph_apply(s);
  v->at=fn;
  v->area=term(orbit,v->space,Y);v->end=term(predecessor,X,Y);v->word=term(wordOp,X,Y);
  v->normal=unary(normalize,v->word);v->size=unary(len,v->word);
  v->body=eq_value(term(fn,ctx_lift(v->f),p0(b)),p1(b));
  Theorem rest=logic_and_right(input);
  v->finite=logic_and_left(input);v->permutation=logic_and_left(rest);v->startLive=logic_and_right(rest);
  v->closed=apply(fact(s,"permutation-closed-carrier",v->d,v->f,g),v->permutation);
  Theorem self=apply(fact(s,"orbit-self",v->space,Y,g),v->startLive);
  Theorem options=apply(fact(s,"orbit-predecessor",v->space,pair(Y,Y),g),
    bool_implications_conjoin(v->finite,bool_implications_conjoin(v->permutation,self)));
  Theorem pred=cycle_choice_equation(predecessor,X,Y,fol_witness(get_thm(options)->y,true));
  Theorem found=fol_exists_eliminate(options),asEnd=exact(g,proof_symm(pred));
  Theorem origin=fol_object_congruence(asEnd,set_in(b,ctx_lift(v->area)));
  Theorem endIn= rewrite(logic_and_left(found),origin);
  Theorem successor=fol_object_congruence(asEnd,eq_value(term(fn,ctx_lift(v->f),b),ctx_lift(Y)));
  v->returns=rewrite(logic_and_right(found),successor);

  Theorem geometry=bool_implications_conjoin(v->closed,bool_implications_conjoin(v->startLive,endIn));
  Theorem exists=apply(fact(s,"orbit-simple-path",v->space,pair(Y,v->end),g),geometry);
  Symbol selected=fol_witness(get_thm(exists)->y,true);
  Theorem name=cycle_choice_equation(wordOp,X,Y,selected);
  Symbol pathBody=term(pathOp,ctx_lift(v->space),pair(ctx_lift(Y),pair(ctx_lift(v->end),b)));
  Theorem change=fol_object_congruence(exact(g,proof_symm(name)),pathBody);
  v->path=rewrite(logic_and_left(fol_exists_eliminate(exists)),change);
  Theorem shape=fol_rewrite(v->path,opened(pathOp,v->space,pair(Y,pair(v->end,v->word))));
  Theorem tail=logic_and_right(shape),known=logic_and_right(tail),samples=logic_and_right(logic_and_right(known));
  v->typed=logic_and_left(shape);v->nonempty=logic_and_left(tail);v->injective=logic_and_left(known);
  v->head=logic_and_left(samples);v->last=logic_and_left(logic_and_right(samples));
  Symbol witness=pair(Y,pair(v->end,v->word));
  Theorem cycleGuard=bool_implications_conjoin(v->closed,bool_implications_conjoin(v->path,v->returns));
  v->range=apply(fact(s,"orbit-simple-cycle-range",v->space,witness,g),cycleGuard);
}

static Theorem orbit_cycle_rows(const OrbitCycleProof *v){
  DefinitionState *s=v->s;
  Symbol b=context.Bvar0,head=term(v->at,v->normal,boolean.False),last=term(require_list_last_or(s),v->word,boolean.False);
  Theorem law=list(s,"list-cycle-path",v->word,v->body,v->g);
  ThmBody shape=view(view(get_thm(law)->y,equality_axioms.Eq).y,boolean.And);
  ThmBody close=view(shape.y,boolean.Impl);
  Theorem paths=fol_rewrite(v->path,opened(require_finite_orbit_path(s),v->space,pair(Y,pair(v->end,v->word))));
  for(unsigned i=0;i<6;++i)paths=logic_and_right(paths);
  Theorem values=fol_object_congruence(v->last,term(v->at,ctx_lift(v->f),b));
  Theorem fixed=chain(chain(values,v->returns),logic_eq_symmetry(v->head));
  Theorem evaluate=fol_evaluate(pair(last,head),v->body);
  Theorem closes=fol_rewrite_reverse(fixed,evaluate);
  Symbol h=both(v->g,close.x);
  Symbol round=definition_symbol(s,"ite.RoundBool"),argument=view(close.y,round).x;
  Theorem displayed=fol_rewrite_reverse(closes,opened(round,argument,argument));
  Theorem known=logic_curry(fol_align_conclusion(logic_weaken(h,displayed),close.y));
  Theorem proof=bool_implications_conjoin(paths,known);
  return rewrite(proof,logic_eq_symmetry(law));
}

static Theorem orbit_cycle_count(const OrbitCycleProof *v){
  DefinitionState *s=v->s;Symbol g=v->g;
  Theorem normalized=apply(list(s,"to-list-identity",v->word,Y,g),v->typed);
  Theorem domain=apply(list(s,"list-length-valid",v->word,Y,g),v->typed);
  Symbol fn=require_function_domain(s),card=require_cardinality(s);
  Theorem change=fol_object_congruence(normalized,unary(fn,context.Bvar0));
  Theorem dom=chain(change,logic_eq_symmetry(domain));
  Theorem points=bool_implications_conjoin(v->injective,bool_implications_conjoin(dom,v->range));
  FolFold raw[3];
  fol_unfold_begin(&raw[0],require_injective_function(s));
  fol_unfold_begin(&raw[1],require_function_domain(s));
  fol_unfold_begin(&raw[2],require_function_image(s));
  Theorem ordinary=apply(truth(g,cardinal_bijection_cardinality(s,v->size,v->area,v->normal)),points);
  for(unsigned i=3;i-->0;)fol_fold_end(&raw[i]);
  Theorem lenNatural=list(s,"list-length-natural",v->word,Y,g);
  Theorem count=apply(truth(g,cardinal_natural_value(s,v->size)),lenNatural);
  count=fol_align_conclusion(count,eq_value(unary(card,v->size),v->size));
  Theorem orbitFinite=apply(fact(s,"orbit-finite",v->space,Y,g),v->finite);
  Theorem asNatural=apply(truth(g,cardinal_truth(s,"finite-cardinality",v->area,Y)),orbitFinite);
  return chain(chain(logic_eq_symmetry(count),ordinary),logic_eq_symmetry(asNatural));
}

static Theorem orbit_cycle_word_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"permutation-closed-carrier","orbit-self","orbit-predecessor","orbit-simple-path",
    "orbit-simple-cycle-range","orbit-finite"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"list-cycle-path","list-length-valid","list-length-natural","to-list-identity"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)cardinal_bijection_cardinality(s,X,Y,X);
  (void)cardinal_natural_value(s,X);
  (void)cardinal_truth(s,"finite-cardinality",X,Y);
  FolOperator ops[]={{require_finite_orbit(s),0,2},{require_finite_orbit_path(s),0,2},{require_permutation_on(s),0,2},
    {require_closed_under(s),0,2},{require_finite(s),0,1},{require_graph_apply(s),0,2},{require_list_length(s),0,1},
    {require_is_list(s),0,1},{require_to_list(s),0,1},{require_list_last_or(s),0,2},{require_list_path(s),2,2},
    {require_list_cycle(s),2,2},{require_injective_function(s),0,1},{require_function_image(s),0,1},
    {require_function_domain(s),0,1},{require_cardinality(s),0,1},{require_nat_cardinality(s),0,1},
    {require_orbit_cycle_predecessor(s),0,2},{require_orbit_cycle_word(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  OrbitCycleProof cycle={.s=s};
  orbit_cycle_choose(&cycle,logic_assume(rule.x));
  Theorem rows=orbit_cycle_rows(&cycle),length=orbit_cycle_count(&cycle);
  Theorem shape=bool_implications_conjoin(cycle.typed,bool_implications_conjoin(cycle.nonempty,
    bool_implications_conjoin(cycle.injective,cycle.head)));
  Theorem facts=bool_implications_conjoin(rows,bool_implications_conjoin(cycle.range,length));
  Theorem result=fol_align_conclusion(bool_implications_conjoin(shape,facts),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

#include "spoke-word.inc"

Theorem four_color_spoke_theorem(DefinitionState *s,const char *name,Symbol target){
  if(!strcmp(name,"orbit-cycle-word"))return orbit_cycle_word_theorem(s,target);
  return spoke_word_theorem(s,target,name);
}
