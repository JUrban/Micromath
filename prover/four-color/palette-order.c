#include "internal.h"
#include "walkup-proof.h"
#include "definitions/arithmetic.h"
#include "definitions/auxiliary.h"
#include "definitions/four-color/color-constraints.h"
#include "definitions/four-color/replacements.h"
#include "definitions/four-color/semantic-input.h"
#include "definitions/four-color/structure.h"
#include "definitions/functions.h"
#include "definitions/graphs.h"
#include "definitions/lists.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include "prover/sets/basic.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"
#include <string.h>

static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}
static Symbol pair(Symbol x,Symbol y){return term(boolean.Pair,x,y);}
static Symbol neg(Symbol x){return unary(boolean.Not,x);}
static Symbol either(Symbol x,Symbol y){return term(boolean.Or,x,y);}
static Theorem truth(Symbol g,Theorem proof){return logic_from_truth(g,proof_equation(proof));}
static Theorem exact(Symbol g,Theorem proof){return truth(g,eq_introduce(proof));}

static Theorem palette_apply(Theorem rule,Theorem given){
  return logic_apply(rule,fol_align_conclusion(given,view(get_thm(rule)->y,boolean.Impl).x));
}

static Theorem palette_rewrite(Theorem evidence,Theorem eq){
  return logic_eq_rewrite(fol_align_conclusion(evidence,view(get_thm(eq)->y,equality_axioms.Eq).x),eq);
}

static Theorem palette_move_set(Symbol x,Theorem evidence,Theorem eq){
  return palette_rewrite(evidence,logic_eq_argument(sets.In,eq,x,true));
}

static Theorem palette_move_point(Symbol set,Theorem evidence,Theorem eq){
  return palette_rewrite(evidence,logic_eq_argument(sets.In,eq,set,false));
}

static Theorem palette_set(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  const SetTheoryChallenge *c=set_theory_challenge(name);
  Symbol op=definition_require(s,&c->recipe);
  Theorem proof=proof_template_instantiate(proof_equation(require_set_theory_theorem(s,c)),x,y);
  return fol_rewrite(truth(g,proof),opened(op,x,y));
}

static Theorem palette_arithmetic(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  const DefinitionChallenge *c=arithmetic_challenge(name);
  Symbol op=definition_require(s,&c->recipe);
  Theorem proof=proof_template_instantiate(proof_equation(require_arithmetic_theorem(s,c)),x,y);
  return fol_rewrite(truth(g,proof),opened(op,x,y));
}

static Theorem palette_nat_member(DefinitionState *s,Symbol n,Symbol i,Theorem natural,Theorem in){
  Symbol g=get_thm(in)->x;
  return palette_apply(palette_set(s,"nat-member",n,i,g),bool_implications_conjoin(logic_weaken(g,natural),in));
}

static Theorem palette_ordinal(DefinitionState *s,Symbol n,Theorem natural){
  return logic_and_left(fol_rewrite(natural,opened(require_natural(s),n,n)));
}

typedef struct {
  DefinitionState *s;
  Symbol word,colors,n,first,predicate,present,min,sum,read,clamp;
  Theorem length,raw;
} PaletteFirstKey;

static Symbol palette_observation(const PaletteFirstKey *v,Symbol i){
  return unary(v->clamp,term(v->read,v->colors,term(v->read,v->word,i)));
}

static Theorem palette_first_choice(const PaletteFirstKey *v,Theorem test,bool present){
  Symbol g=get_thm(test)->x,goal=present?v->min:v->sum;
  Theorem selected=four_color_walkup_choose(v->present,v->min,v->sum,present,test);
  Theorem a=logic_weaken(g,v->raw);
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq);
  Theorem b=fol_align_conclusion(selected,eq_value(x.y,goal));
  return logic_eq_transitive(a,b);
}

static Theorem palette_first_missing(const PaletteFirstKey *v,Theorem natural,Theorem colorNat){
  DefinitionState *s=v->s;
  Symbol g=get_thm(natural)->x,b=context.Bvar0,succ=require_successor(s),next=unary(succ,Y);
  Symbol add=require_integer_add(s),body=term(add,ctx_lift(v->n),b),shift=set_image(next,body);
  Theorem successor=palette_apply(palette_set(s,"nat-successor",Y,X,g),colorNat);
  Theorem split=palette_apply(palette_arithmetic(s,"natural-add-interval",v->n,next,g),
    bool_implications_conjoin(natural,successor));
  Theorem valid=palette_set(s,"successor-membership",Y,Y,g);
  Theorem eq=truth(g,eq_reflexive(Y));
  Theorem limit=palette_rewrite(logic_or_intro(eq,set_in(Y,Y),true),logic_eq_symmetry(valid));
  Theorem shape=set_image_membership(v->sum,next,body);
  Theorem read=exact(g,proof_symm(fol_value(Y,body)));
  Theorem in=fol_rewrite_reverse(fol_exists_intro(get_thm(shape)->f,Y,bool_implications_conjoin(limit,read)),shape);
  Theorem dis=logic_and_right(logic_and_right(split));
  Theorem swap=exact(g,set_disjoint_symmetric(v->n,shift));
  return set_disjoint_member(shift,v->n,v->sum,palette_rewrite(dis,swap),in);
}

static Theorem palette_order_resolution(Symbol g,Symbol a,Symbol b,Theorem compare,Theorem no){
  Symbol lt=set_in(a,b),eq=eq_value(a,b),gt=set_in(b,a);
  Symbol formula=term(boolean.Impl,both(either(lt,either(eq,gt)),neg(gt)),either(lt,eq));
  Symbol atoms[]={lt,eq,gt};
  Theorem law=truth(g,proof_symm(boolean_equation(formula,boolean.True,3,atoms)));
  return palette_apply(law,bool_implications_conjoin(compare,no));
}

static Theorem palette_first_minimal(const PaletteFirstKey *v,Symbol all,Theorem keyNat,Theorem test,
    Theorem chosen,Theorem below){
  DefinitionState *s=v->s;
  Symbol g=get_thm(test)->x,i=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  ThmBody reads=view(row.y,boolean.Impl);
  Symbol g1=both(g,row.x),g2=both(g1,reads.x);
  Theorem in=fol_align_conclusion(logic_extract(g2,row.x),set_in(i,v->n));
  Theorem color=fol_align_conclusion(logic_and_right(logic_assume(g2)),eq_value(palette_observation(v,i),Y));
  Theorem result;
  if(below){
    Theorem iNat=palette_nat_member(s,v->n,i,v->length,in);
    Theorem ordI=palette_ordinal(s,i,iNat),ordK=palette_ordinal(s,v->first,logic_weaken(g2,keyNat));
    Theorem compare=palette_apply(palette_set(s,"ordinal-comparison",v->first,i,g2),bool_implications_conjoin(ordK,ordI));
    Symbol smaller=set_in(i,v->first),h=both(g2,smaller);
    Theorem before=palette_move_set(i,logic_and_right(logic_assume(h)),logic_weaken(h,chosen));
    Theorem no=palette_apply(fol_all_eliminate(logic_weaken(h,below),i),before);
    Theorem yes=bool_implications_conjoin(logic_weaken(h,in),logic_weaken(h,color));
    Symbol negation=neg(get_thm(yes)->y);
    Theorem contradiction=logic_contradiction(yes,fol_align_conclusion(no,negation),boolean.False);
    Theorem deny=fol_rewrite(logic_curry(contradiction),boolean_equation(term(boolean.Impl,smaller,boolean.False),neg(smaller),1,&smaller));
    result=palette_order_resolution(g2,v->first,i,compare,deny);
  }else{
    Theorem yes=fol_exists_intro(v->present,i,bool_implications_conjoin(in,color));
    Theorem no=logic_weaken(g2,test);
    result=logic_contradiction(yes,no,reads.y);
  }
  return fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(result,reads.y))));
}

static Theorem palette_key_facts(DefinitionState *s,Symbol target){
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,op=require_palette_first_key(s),n=unary(require_list_length(s),p0(X));
  Symbol k=term(op,X,Y),nat=require_natural(s),at=require_graph_apply(s),clamp=require_to_four_color(s);
  Symbol word=unary(require_to_list(s),p0(X)),test=set_in(k,n),b=context.Bvar0;
  Theorem def=opened(op,X,Y);
  ThmBody call=view(get_thm(def)->f,conditional.Ite),branches=view(call.y,boolean.Pair);
  Symbol p=call.x,minimum=branches.x,sum=branches.y;
  Symbol pred=view(p,quantifiers.Exists).x;
  Theorem length=truth(g,list_truth(s,"list-length-natural",p0(X),Y));
  PaletteFirstKey v={.s=s,.word=word,.colors=p1(X),.n=n,.first=k,.predicate=pred,.present=p,.min=minimum,.sum=sum,
    .read=at,.clamp=clamp,.length=length,.raw=exact(g,def)};
  ThmBody goal=view(rule.y,boolean.And),row1=view(goal.y,boolean.And),row2=view(row1.y,boolean.And);
  Symbol plus=both(g,p),minus=both(g,neg(p));
  Theorem yes=logic_and_right(logic_assume(plus)),no=logic_and_right(logic_assume(minus));
  Theorem selected=palette_first_choice(&v,yes,true),absent=palette_first_choice(&v,no,false);
  Theorem law=palette_apply(palette_set(s,"membership-minimum",pred,pred,plus),yes);
  Symbol point=ctx_let(minimum,pred);
  Theorem evaluate=proof_trans(ite_round_definition(point),fol_evaluate(minimum,pred));
  Theorem position=fol_rewrite(fol_align_conclusion(logic_and_left(law),get_thm(evaluate)->out),evaluate);
  Theorem mIn=fol_align_conclusion(logic_and_left(position),set_in(minimum,n));
  Theorem mNat=palette_nat_member(s,n,minimum,length,mIn);
  Theorem kIn=palette_move_point(n,mIn,logic_eq_symmetry(selected));
  Theorem kNat=palette_rewrite(mNat,fol_object_congruence(logic_eq_symmetry(selected),unary(nat,b)));
  Symbol readBody=unary(clamp,term(at,ctx_lift(v.colors),term(at,ctx_lift(word),b)));
  Theorem pointColor=fol_align_conclusion(logic_and_right(position),eq_value(palette_observation(&v,minimum),Y));
  Theorem read=fol_object_congruence(selected,readBody);
  Theorem kColor=logic_eq_transitive(read,fol_align_conclusion(pointColor,eq_value(palette_observation(&v,minimum),Y)));
  Symbol was=both(plus,test),notSeen=both(plus,neg(test));
  Theorem known=logic_curry(logic_weaken(was,kColor));
  Theorem impossible=logic_contradiction(logic_weaken(notSeen,kIn),logic_and_right(logic_assume(notSeen)),eq_value(k,sum));
  Theorem min=palette_first_minimal(&v,row2.y,kNat,yes,selected,logic_and_right(law));
  Theorem positive=bool_implications_conjoin(kNat,bool_implications_conjoin(known,bool_implications_conjoin(logic_curry(impossible),min)));

  Symbol four=require_four_colors(s);
  Theorem fourNat=truth(minus,four_color_ordinal_literal_natural(s,4));
  Theorem cNat=palette_nat_member(s,four,Y,fourNat,logic_extract(minus,g));
  Theorem size=logic_weaken(minus,length);
  Theorem sumProperties=palette_apply(palette_arithmetic(s,"natural-add-interval",n,Y,minus),bool_implications_conjoin(size,cNat));
  Theorem natural=logic_and_left(sumProperties);
  Theorem absentNat=palette_rewrite(natural,fol_object_congruence(logic_eq_symmetry(absent),unary(nat,b)));
  Theorem outside=palette_first_missing(&v,size,cNat);
  Theorem notIn=palette_rewrite(outside,fol_object_congruence(logic_eq_symmetry(absent),neg(set_in(b,ctx_lift(n)))));
  Symbol claimed=both(minus,test),missing=both(minus,neg(test));
  Theorem vacuous=logic_contradiction(logic_and_right(logic_assume(claimed)),logic_weaken(claimed,notIn),eq_value(palette_observation(&v,k),Y));
  Theorem least=palette_first_minimal(&v,row2.y,absentNat,no,absent,0);
  Theorem negative=bool_implications_conjoin(absentNat,bool_implications_conjoin(logic_curry(vacuous),
    bool_implications_conjoin(logic_curry(logic_weaken(missing,absent)),least)));
  Theorem split=truth(g,proof_symm(bool_or_complement(p)));
  return logic_or_cases(split,fol_align_conclusion(positive,rule.y),fol_align_conclusion(negative,rule.y));
}

#include "palette-ranks.inc"
#include "palette-order-coloring.inc"
#include "palette-interval.inc"

Theorem four_color_palette_order(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool key=!strcmp(name,"palette-first-key-facts"),injective=!strcmp(name,"palette-first-key-injective");
  bool order=!strcmp(name,"palette-key-rank-order"),permutation=!strcmp(name,"palette-first-permutation");
  bool coloring=!strcmp(name,"palette-order-coloring-normal");
  const char *const laws[]={"nat-member","ordinal-comparison"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)require_set_theory_theorem(s,set_theory_challenge(laws[i]));
  if(key){
    const char *const keyLaws[]={"nat-successor","membership-minimum","successor-membership"};
    for(unsigned i=0;i<sizeof(keyLaws)/sizeof(*keyLaws);++i)(void)require_set_theory_theorem(s,set_theory_challenge(keyLaws[i]));
    (void)require_arithmetic_theorem(s,arithmetic_challenge("natural-add-interval"));
  }else{
    (void)four_color_finitary_fact(s,"palette-first-key-facts",X,Y);
    if(injective){
      const char *const addLaws[]={"int-natural","to-int-identity","int-add-cancel-left"};
      for(unsigned i=0;i<sizeof(addLaws)/sizeof(*addLaws);++i)(void)require_arithmetic_theorem(s,arithmetic_challenge(addLaws[i]));
    }else if(!coloring){
      (void)four_color_finitary_fact(s,"palette-first-key-injective",X,Y);
      (void)require_set_theory_theorem(s,set_theory_challenge("membership-irreflexive"));
      (void)require_set_theory_theorem(s,set_theory_challenge("membership-asymmetric"));
      const char *const cards[]={"finite-subset","finite-cardinality","finite-proper-subset-cardinality"};
      for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
      (void)cardinal_natural_value(s,require_four_colors(s));
    }
  }
  if(permutation){
    (void)cardinal_truth(s,"finite-injective-endomorphism",X,Y);
    (void)fun_graph_domain(s,X,Y);(void)fun_graph_value(s,X,Y,X);
    (void)fun_graph_range_subset(s,X,Y,X);(void)fun_graph_injective(s,X,Y);
  }
  if(coloring){
    const char *const deps[]={"palette-first-permutation","palette-key-rank-order","permutation-closed-carrier","color-member","to-color-identity"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
    (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
    const char *const lists[]={"list-length-normalized","to-list-valid","list-length-valid"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    (void)fun_apply_range(X,Y);
    (void)fun_graph_value(s,X,Y,X);
    for(unsigned i=0;i<3;++i){
      (void)four_color_ordinal_literal_member(s,i,4);
      (void)four_color_ordinal_literal_member(s,i,i+1);
    }
  }
  (void)list_truth(s,"list-length-natural",X,Y);
  (void)four_color_ordinal_literal_natural(s,4);
  FolOperator ops[]={{require_palette_first_key(s),0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},
    {require_graph_apply(s),0,2},{require_to_four_color(s),0,1},{require_natural(s),0,1},{require_ordinal(s),0,1},
    {require_successor(s),0,1},{require_integer_add(s),0,2},{require_membership_minimum(s),1,1},{sets.Image,2,2},
    {require_palette_key_rank(s),0,2},{require_nat_cardinality(s),0,1},{require_cardinality(s),0,1},{require_finite(s),0,1},
    {require_select(s),2,2},{require_to_int(s),0,1},{require_palette_first_permutation(s),0,1},{require_permutation_on(s),0,2},
    {require_function_graph(s),2,2},{require_function_domain(s),0,1},{require_function_image(s),0,1},{require_injective_function(s),0,1},
    {require_palette_order_coloring(s),0,2},{require_palette_normal(s),0,2},{require_palette_prefix(s),0,2},
    {require_palette_seen_before(s),0,2},{require_to_nat(s),0,1},{require_closed_under(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Theorem result;
  if(key)result=palette_key_facts(s,target);
  else if(injective)result=palette_key_injective(s,target);
  else if(order)result=palette_rank_order(s,target);
  else if(permutation)result=palette_permutation(s,target);
  else result=palette_order_coloring(s,target);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
