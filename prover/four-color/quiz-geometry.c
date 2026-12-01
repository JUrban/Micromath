#include "internal.h"
#include "definitions/four-color/quiz-geometry.h"
#include "definitions/four-color/quiz-support.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/contracts.h"
#include "definitions/functions.h"
#include "definitions/auxiliary.h"
#include "definitions/set-theory.h"
#include "definitions/four-color/spoke.h"
#include "definitions/lists.h"
#include "definitions/arithmetic.h"
#include "definitions/cardinals.h"
#include "prover/sets/graphs.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/core/lemma-store.h"
#include "prover/logic/ite.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/arithmetic/theorems.h"
#include "definitions/four-color/replacements.h"
#include <stdio.h>
#include <string.h>

static Theorem apply(Theorem law,Theorem premise){
 return logic_apply(law,fol_align_conclusion(premise,view(get_thm(law)->y,boolean.Impl).x));
}
static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}
static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Theorem fact(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol guard){
 return logic_from_truth(guard,four_color_finitary_fact(s,name,x,y));
}
static Theorem at_argument(Symbol at,Symbol graph,Theorem equality){
 ThmBody endpoints=view(get_thm(equality)->y,equality_axioms.Eq);
 Theorem result=fol_object_congruence(equality,term(at,ctx_lift(graph),context.Bvar0));
 return fol_align_conclusion(result,eq_value(term(at,graph,endpoints.x),term(at,graph,endpoints.y)));
}
static Theorem permutation_laws(DefinitionState *s,Symbol target){
 const char *deps[]={"map-closed-carrier","map-minimal-cubic","minimal-map-eligible","map-node-face-edge"};
 for(unsigned i=0;i<4;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Symbol darts=require_map_darts(s),node=require_map_node(s),face=require_map_face(s),edge=require_map_edge(s),
  at=require_graph_apply(s),valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
  plain=require_map_plain(s),eligible=require_map_eligible(s),closed=require_map_closed(s),under=require_closed_under(s);
 FolOperator ops[]={{darts,0,1},{node,0,1},{face,0,1},{edge,0,1},{at,0,2},{valid,0,1},
  {minimal,0,1},{plain,0,1},{eligible,0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,n=unary(node,X),f=unary(face,X),e=unary(edge,X),fx=term(at,f,Y);
 Theorem input=logic_assume(g),isvalid=logic_and_left(input),rest=logic_and_right(input),
  isminimal=logic_and_left(rest),live=logic_and_right(rest);
 Theorem properties=apply(fact(s,"minimal-map-eligible",X,Y,g),isminimal);
 properties=fol_rewrite(properties,opened(eligible,X,X));
 Theorem isplain=logic_and_left(logic_and_right(logic_and_right(properties)));
 Theorem plainrow=fol_rewrite(isplain,opened(plain,X,X));
 Theorem ee=logic_and_left(apply(fol_all_eliminate(plainrow,Y),live));
 Theorem cubic=apply(fact(s,"map-minimal-cubic",X,Y,g),rest);
 Theorem nnn=logic_and_left(logic_and_right(cubic));
 Theorem carrier=fol_rewrite(fact(s,"map-closed-carrier",X,Y,g),opened(closed,X,unary(darts,X)));
 Theorem fc=fol_rewrite(logic_and_right(logic_and_right(carrier)),opened(under,unary(darts,X),f));
 Theorem flive=apply(fol_all_eliminate(fc,Y),live);
 Theorem fcubic=apply(fact(s,"map-minimal-cubic",X,fx,g),bool_implications_conjoin(isminimal,flive));
 Theorem fthird=logic_and_left(logic_and_right(fcubic));
 Theorem nf=apply(fact(s,"map-node-face-edge",X,Y,g),
  bool_implications_conjoin(bool_implications_conjoin(isvalid,isplain),live));
 nf=fol_align_conclusion(nf,eq_value(term(at,n,fx),term(at,e,Y)));
 fthird=fol_align_conclusion(fthird,eq_value(term(at,n,term(at,n,term(at,n,fx))),fx));
 Theorem nnf=at_argument(at,n,nf),nnnf=at_argument(at,n,nnf);
 Theorem converted=logic_eq_transitive(logic_eq_symmetry(fthird),nnnf);
 Theorem result=fol_align_conclusion(bool_implications_conjoin(ee,bool_implications_conjoin(nnn,converted)),goal.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}
static Theorem cycle_step(DefinitionState *s,Symbol target,bool start){
 (void)four_color_finitary_fact(s,"map-permutations",X,Y);
 (void)four_color_finitary_fact(s,"orbit-cycle-word",X,Y);
 Symbol darts=require_map_darts(s),face=require_map_face(s),cycle=require_map_face_cycle(s),
   orbit=require_map_face_orbit(s),length=require_list_length(s),normal=require_to_list(s),
   nat=require_to_nat(s),at=require_graph_apply(s),card=require_nat_cardinality(s),
   succ=require_natural_successor(s),listcycle=require_list_cycle(s);
 FolOperator ops[]={{darts,0,1},{face,0,1},{cycle,0,2},{orbit,0,2},{length,0,1},
   {normal,0,1},{nat,0,1},{at,0,2},{card,0,1},{succ,0,1},{listcycle,2,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,anchor=start?Y:p0(Y),D=unary(darts,X),F=unary(face,X),
   word=term(cycle,X,anchor),graph=unary(normal,word),O=term(orbit,X,anchor);
 Theorem given=logic_assume(g),perms=fact(s,"map-permutations",X,Y,g);
 Theorem cyclic=apply(fact(s,"orbit-cycle-word",pair(D,F),anchor,g),
  bool_implications_conjoin(logic_and_left(perms),bool_implications_conjoin(
   logic_and_right(logic_and_right(logic_and_right(perms))),start?given:logic_and_left(given))));
 Theorem result;
 FolFold raw[2];fol_unfold_begin(&raw[0],cycle);fol_unfold_begin(&raw[1],orbit);
 if(start){
  result=logic_and_right(logic_and_right(logic_and_right(logic_and_left(cyclic))));
  result=fol_align_conclusion(result,goal.y);
  fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
 }else{
  Symbol index=unary(nat,p1(Y)),next=unary(succ,index),value=term(at,graph,index),
    fvalue=term(at,F,value);
  Theorem size=logic_and_right(logic_and_right(logic_and_right(cyclic)));
  size=fol_align_conclusion(size,eq_value(unary(length,word),unary(card,O)));
  fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
  Theorem position=logic_eq_rewrite(logic_and_right(given),
    logic_eq_argument(sets.In,logic_eq_symmetry(size),index,true));
  Theorem rows=logic_and_left(logic_and_right(cyclic));
  ThmBody description=view(get_thm(rows)->y,listcycle);
  rows=fol_rewrite_reverse(rows,proof_congruence(listcycle,opened(cycle,X,anchor),proof_refl(description.y)));
  rows=fol_rewrite(rows,opened(listcycle,word,description.y));
  result=apply(fol_all_eliminate(rows,index),position);
  Symbol body=eq_value(ctx_lift(fvalue),term(at,ctx_lift(graph),
    ite(eq_value(ctx_lift(next),context.Bvar0),boolean.False,ctx_lift(next))));
  Theorem update=fol_object_congruence(size,body);
  result=fol_align_conclusion(result,view(get_thm(update)->y,equality_axioms.Eq).x);
  result=logic_eq_rewrite(result,update);
  result=fol_align_conclusion(result,goal.y);
 }
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}
static Theorem cycle_value(DefinitionState *s,Symbol target){
 const char *deps[]={"map-permutations","orbit-cycle-word","orbit-subset","orbit-equal"};
 for(size_t i=0;i<4;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)list_truth(s,"to-list-valid",X,Y);(void)fun_apply_range(X,Y);
 Symbol darts=require_map_darts(s),face=require_map_face(s),cycle=require_map_face_cycle(s),
   orbit=require_map_face_orbit(s),length=require_list_length(s),normal=require_to_list(s),
   nat=require_to_nat(s),at=require_graph_apply(s),image=require_function_image(s),
   islist=require_is_list(s),card=require_nat_cardinality(s);
 FolOperator ops[]={{darts,0,1},{face,0,1},{cycle,0,2},{orbit,0,2},{length,0,1},
   {normal,0,1},{nat,0,1},{at,0,2},{image,0,1},{islist,0,1},{card,0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,anchor=p0(Y),index=unary(nat,p1(Y)),D=unary(darts,X),F=unary(face,X),
   word=term(cycle,X,anchor),graph=unary(normal,word),value=term(at,graph,index),O=term(orbit,X,anchor);
 Theorem given=logic_assume(g),perms=fact(s,"map-permutations",X,Y,g);
 Theorem cyclic=apply(fact(s,"orbit-cycle-word",pair(D,F),anchor,g),
  bool_implications_conjoin(logic_and_left(perms),bool_implications_conjoin(
   logic_and_right(logic_and_right(logic_and_right(perms))),logic_and_left(given))));
 Theorem range=logic_and_left(logic_and_right(logic_and_right(cyclic))),
   size=logic_and_right(logic_and_right(logic_and_right(cyclic)));
 FolFold raw[2];fol_unfold_begin(&raw[0],cycle);fol_unfold_begin(&raw[1],orbit);
 range=fol_align_conclusion(range,eq_value(unary(image,graph),O));
 size=fol_align_conclusion(size,eq_value(unary(length,word),unary(card,O)));
 fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
 Theorem position=logic_eq_rewrite(logic_and_right(given),
  logic_eq_argument(sets.In,logic_eq_symmetry(size),index,true));
 position=fol_rewrite(position,proof_congruence(sets.In,proof_refl(index),opened(length,word,word)));
 Theorem typed=logic_from_truth(g,list_truth(s,"to-list-valid",word,Y));
 typed=logic_and_left(fol_rewrite(typed,opened(islist,graph,graph)));
 Theorem member=apply(logic_from_truth(g,proof_equation(fun_apply_range(graph,index))),bool_implications_conjoin(typed,position));
 member=fol_rewrite_reverse(member,proof_congruence(sets.In,opened(at,graph,index),opened(image,graph,graph)));
 member=fol_align_conclusion(member,set_in(value,unary(image,graph)));
 member=logic_eq_rewrite(member,logic_eq_argument(sets.In,range,value,true));
 fol_unfold_begin(&raw[0],orbit);
 Theorem same=apply(fact(s,"orbit-equal",pair(D,F),pair(anchor,value),g),
  bool_implications_conjoin(logic_and_left(perms),bool_implications_conjoin(
   logic_and_right(logic_and_right(logic_and_right(perms))),member)));
 same=fol_align_conclusion(same,eq_value(O,term(orbit,X,value)));
 fol_fold_end(&raw[0]);
 same=fol_object_congruence(logic_eq_symmetry(same),unary(card,context.Bvar0));
 Theorem result=fol_align_conclusion(bool_implications_conjoin(member,same),goal.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}
static Theorem cycle_coordinate(DefinitionState *s,Symbol target,bool from_dart){
 (void)four_color_finitary_fact(s,"map-permutations",X,Y);
 (void)four_color_finitary_fact(s,"orbit-cycle-word",X,Y);
 if(from_dart)(void)fun_inverse_readback(X,Y);else (void)fun_inverse_value(X,Y);
 Symbol darts=require_map_darts(s),face=require_map_face(s),cycle=require_map_face_cycle(s),
   orbit=require_map_face_orbit(s),len=require_list_length(s),normal=require_to_list(s),
   at=require_graph_apply(s),image=require_function_image(s),card=require_nat_cardinality(s),
   inverse=require_inverse(s),inj=require_injective_function(s),domain=require_function_domain(s);
 FolOperator ops[]={{darts,0,1},{face,0,1},{cycle,0,2},{orbit,0,2},{len,0,1},
   {normal,0,1},{at,0,2},{image,0,1},{card,0,1},{inverse,0,1},{inj,0,1},{domain,0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,anchor=p0(Y),point=p1(Y),D=unary(darts,X),F=unary(face,X),b=context.Bvar0,
   word=term(cycle,X,anchor),graph=unary(normal,word),O=term(orbit,X,anchor),arity=unary(card,O);
 Theorem given=logic_assume(g),perms=fact(s,"map-permutations",X,Y,g);
 Theorem cycle_law=apply(fact(s,"orbit-cycle-word",pair(D,F),anchor,g),
   bool_implications_conjoin(logic_and_left(perms),bool_implications_conjoin(
     logic_and_right(logic_and_right(logic_and_right(perms))),logic_and_left(given))));
 Theorem shape=logic_and_left(cycle_law),tail=logic_and_right(cycle_law);
 Theorem injective=logic_and_left(logic_and_right(logic_and_right(shape)));
 Theorem range=logic_and_left(logic_and_right(tail)),size=logic_and_right(logic_and_right(tail));
 FolFold raw[2];fol_unfold_begin(&raw[0],cycle);fol_unfold_begin(&raw[1],orbit);
 injective=fol_align_conclusion(injective,unary(inj,graph));
 range=fol_align_conclusion(range,eq_value(unary(image,graph),O));
 size=fol_align_conclusion(size,eq_value(unary(len,word),arity));
 fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
 Theorem length=logic_from_truth(g,proof_equation(eq_introduce(opened(len,word,word))));
 Theorem carrier=logic_eq_transitive(logic_eq_symmetry(length),size),result;
 if(from_dart){
  Theorem inside=logic_eq_rewrite(logic_and_right(given),logic_eq_argument(sets.In,logic_eq_symmetry(range),point,true));
  FolFold expanded[3];fol_unfold_begin(&expanded[0],inj);fol_unfold_begin(&expanded[1],image);fol_unfold_begin(&expanded[2],at);
  result=apply(logic_from_truth(g,proof_equation(fun_inverse_readback(graph,point))),bool_implications_conjoin(injective,inside));
  fol_fold_end(&expanded[2]);fol_fold_end(&expanded[1]);fol_fold_end(&expanded[0]);
  Symbol index=term(at,unary(inverse,graph),point);
  Theorem position=fol_object_congruence(carrier,set_in(ctx_lift(index),b));
  FolFold read_scope;fol_unfold_begin(&read_scope,at);
  Theorem used=fol_align_conclusion(logic_and_left(result),view(get_thm(position)->y,equality_axioms.Eq).x);
  fol_fold_end(&read_scope);
  result=bool_implications_conjoin(logic_eq_rewrite(used,position),logic_and_right(result));
 }else{
  Theorem inside=logic_eq_rewrite(logic_and_right(given),logic_eq_argument(sets.In,logic_eq_symmetry(carrier),point,true));
  FolFold expanded[3];fol_unfold_begin(&expanded[0],inj);fol_unfold_begin(&expanded[1],domain);fol_unfold_begin(&expanded[2],at);
  result=apply(logic_from_truth(g,proof_equation(fun_inverse_value(graph,point))),bool_implications_conjoin(injective,inside));
  fol_fold_end(&expanded[2]);fol_fold_end(&expanded[1]);fol_fold_end(&expanded[0]);
 }
 FolFold expanded[2];fol_unfold_begin(&expanded[0],inverse);fol_unfold_begin(&expanded[1],at);
 result=fol_align_conclusion(result,goal.y);
 fol_fold_end(&expanded[1]);fol_fold_end(&expanded[0]);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}
static Theorem location_live(DefinitionState *s,Symbol target){
 const char *deps[]={"map-face-cycle-value","map-quiz-move-live","orbit-subset"};
 for(size_t i=0;i<3;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Symbol darts=require_map_darts(s),face=require_map_face(s),cycle=require_map_face_cycle(s),
   orbit=require_map_face_orbit(s),normal=require_to_list(s),nat=require_to_nat(s),
   at=require_graph_apply(s),location=require_map_quiz_location(s),move=require_map_quiz_move(s);
 FolOperator ops[]={{darts,0,1},{face,0,1},{cycle,0,2},{orbit,0,2},{normal,0,1},{nat,0,1},
   {at,0,2},{location,0,2},{move,0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,anchor=p0(Y),index=unary(nat,p1(p1(Y))),D=unary(darts,X),F=unary(face,X),
   word=term(cycle,X,anchor),value=term(at,unary(normal,word),index),O=term(orbit,X,anchor);
 Theorem member=logic_and_left(apply(fact(s,"map-face-cycle-value",X,pair(anchor,p1(p1(Y))),g),logic_assume(g)));
 Theorem subset=fact(s,"orbit-subset",pair(D,F),anchor,g);FolFold raw;
 fol_unfold_begin(&raw,orbit);subset=fol_align_conclusion(subset,set_subset(O,D));fol_fold_end(&raw);
 member=apply(apply(logic_from_truth(g,proof_equation(set_subset_eliminate(value,O,D))),subset),member);
 Theorem moved=apply(fact(s,"map-quiz-move-live",X,pair(p0(p1(Y)),value),g),member);
 moved=fol_rewrite_reverse(moved,proof_congruence(sets.In,opened(location,X,Y),proof_refl(D)));
 moved=fol_align_conclusion(moved,goal.y);fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return moved;
}
typedef struct {
 Symbol guard,darts,start,at,fields[3];Theorem closed[3],live;
 struct {Symbol value;Theorem proof;} memo[512];size_t count;
} Moves;

static unsigned move_permutation(const Moves *m,Symbol graph,Theorem *alias){
 for(unsigned i=0;i<3;++i)if(m->fields[i]==graph)return i;
 Theorem definition=theory_node(graph).definition;
 if(definition){
  ThmBody selector=*get_thm(definition);
  for(unsigned i=0;i<3;++i)if(selector.f==m->fields[i]&&selector.x==X&&selector.y==X){
   *alias=proof_equation(definition);
   return i;
  }
 }
 return 3;
}

/* Propagate the three carrier-closure laws through this fixed family of
 * map permutations. Shared subexpressions are visited only once. No rule
 * matching or concrete quiz table is scanned by this proof. */
static Theorem move_live(Moves *m,Symbol value){
 if(value==m->start)return m->live;
 for(size_t i=0;i<m->count;++i)if(m->memo[i].value==value)return m->memo[i].proof;
 Theorem d=theory_node(value).definition;
 theory_require(d,"quiz move has a defined carrier expression");
 ThmBody v=*get_thm(d);Theorem result;
 if(v.f==m->at){
  Theorem alias=0;
  unsigned k=move_permutation(m,v.x,&alias);
  theory_require(k<3,"quiz move uses an ambient permutation");
  result=apply(fol_all_eliminate(m->closed[k],v.y),move_live(m,v.y));
  if(alias){
   Theorem move=proof_congruence(m->at,alias,proof_refl(v.y));
   result=fol_rewrite_reverse(result,proof_congruence(sets.In,move,proof_refl(m->darts)));
  }
 }else{
  theory_require(v.f==conditional.Ite,"quiz move constructor");
  ThmBody branches=view(v.y,boolean.Pair);
  Theorem yes=move_live(m,branches.x),no=move_live(m,branches.y);
  Symbol a=get_thm(yes)->y,b=get_thm(no)->y,atoms[]={ite_round(v.x),a,b};
  Theorem selected=ite_boolean_selection(v.x,a,b);
  Theorem law=boolean_tautology(term(boolean.Impl,both(a,b),get_thm(selected)->f),3,atoms);
  result=apply(logic_from_truth(m->guard,law),bool_implications_conjoin(yes,no));
  result=fol_rewrite_reverse(result,selected);
  result=fol_rewrite_reverse(result,fol_ite_argument(sets.In,v.x,branches.x,branches.y,m->darts,false));
 }
 theory_require(m->count<sizeof m->memo/sizeof m->memo[0],"fixed quiz move DAG capacity");
 m->memo[m->count].value=value;m->memo[m->count++].proof=result;return result;
}

typedef struct {DefinitionState *s;unsigned kind;} Kind;
static Theorem kind_normal(DefinitionState *,unsigned);
static Theorem kind_build(void *arg){
 Kind *k=arg;if(!k->kind)return proof_refl(boolean.False);
 Theorem prev=kind_normal(k->s,k->kind-1);
 return proof_trans(proof_diagonal_congruence(require_natural_successor(k->s),prev),
  four_color_ordinal_literal_next(k->s,k->kind-1));
}
static Theorem kind_normal(DefinitionState *s,unsigned k){
 char key[80];snprintf(key,sizeof key,"four-color.quiz-kind-normal.%u.v1",k);
 Kind request={s,k};Symbol raw=four_color_map_quiz_kind(s,k),value=four_color_replacement_ordinal(s,k);
 return lemma_require(key,(ThmBody){raw,value,X,Y},kind_build,&request);
}
static Theorem move_case_build(void *arg){
 Kind *k=arg;DefinitionState *s=k->s;
 Symbol op=require_map_quiz_move(s),rawkind=four_color_map_quiz_kind(s,k->kind);
 Theorem result=opened(op,X,pair(rawkind,Y));
 /* Specialize only the fixed kind selector. No geometric expression is
  * unfolded or evaluated by this constructor conversion. */
 for(unsigned i=2;i<20;++i){
  ThmBody split=view(get_thm(result)->f,conditional.Ite),values=view(split.y,boolean.Pair);
  Theorem decision=proof_trans(proof_congruence(equality_axioms.Eq,kind_normal(s,k->kind),kind_normal(s,i)),
   four_color_ordinal_literal_equal(s,k->kind,i));
  Theorem step=proof_congruence(conditional.Ite,decision,proof_refl(split.y));
  step=proof_trans(step,k->kind==i?ite_true(values.x,values.y):ite_false(values.x,values.y));
  result=proof_trans(result,step);if(k->kind==i)break;
 }
 Symbol expected=four_color_map_quiz_move_value(s,k->kind,X,Y);
 if(get_thm(result)->f!=expected){
  Theorem alias=fol_match(get_thm(result)->f,expected);
  if(alias)result=proof_trans(result,alias);
 }
 if(get_thm(result)->f!=expected)theory_diagnose_terms("quiz move constructor endpoint",get_thm(result)->f,expected);
 theory_require(get_thm(result)->f==expected,"quiz move constructor endpoint");return result;
}
static Theorem move_case(DefinitionState *s,unsigned k){
 char key[80];snprintf(key,sizeof key,"four-color.quiz-move-case.%u.v1",k);
 Kind request={s,k};Symbol op=require_map_quiz_move(s),kind=four_color_map_quiz_kind(s,k);
 Symbol lhs=term(op,X,pair(kind,Y)),rhs=four_color_map_quiz_move_value(s,k,X,Y);
 return lemma_require(key,(ThmBody){lhs,rhs,X,Y},move_case_build,&request);
}
Theorem four_color_quiz_move_case(DefinitionState *s,unsigned kind,Symbol map,Symbol dart){
 return proof_equation(proof_template_instantiate(move_case(s,kind),map,dart));
}
static Theorem move_at(DefinitionState *s,unsigned k,Symbol dart){
 Theorem result=proof_equation(proof_template_instantiate(move_case(s,k),X,dart));
 Symbol raw=four_color_map_quiz_move_value(s,k,X,dart);
 if(get_thm(result)->f!=raw){
  Theorem alias=fol_match(get_thm(result)->f,raw);
  theory_require(alias!=0,"quiz move instance constructor view");result=proof_trans(result,alias);
 }
 return result;
}
static Theorem root_edges(DefinitionState *s,Symbol target){
 (void)four_color_finitary_fact(s,"map-node-face-edge",X,Y);
 (void)four_color_finitary_fact(s,"minimal-map-eligible",X,Y);
 unsigned kinds[]={1,2,3,5};for(unsigned i=0;i<4;++i)(void)move_case(s,kinds[i]);
 Symbol darts=require_map_darts(s),node=require_map_node(s),face=require_map_face(s),edge=require_map_edge(s),
  at=require_graph_apply(s),valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
  eligible=require_map_eligible(s),plain=require_map_plain(s),move=require_map_quiz_move(s);
 FolOperator ops[]={{darts,0,1},{node,0,1},{face,0,1},{edge,0,1},{at,0,2},{valid,0,1},
  {minimal,0,1},{eligible,0,1},{plain,0,1},{move,0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=goal.x,e=unary(edge,X),fx=term(at,unary(face,X),Y);
 Theorem input=logic_assume(g),rest=logic_and_right(input),properties=apply(fact(s,"minimal-map-eligible",X,Y,g),logic_and_left(rest));
 properties=fol_rewrite(properties,opened(eligible,X,X));
 Theorem isplain=logic_and_left(logic_and_right(logic_and_right(properties)));
 Theorem nf=apply(fact(s,"map-node-face-edge",X,Y,g),
  bool_implications_conjoin(bool_implications_conjoin(logic_and_left(input),isplain),logic_and_right(rest)));
 Theorem left=proof_congruence(at,proof_refl(e),move_at(s,1,Y)),right=move_at(s,2,fx),
  conversion=proof_congruence(equality_axioms.Eq,left,right);
 Theorem first=fol_rewrite_reverse(fol_align_conclusion(logic_eq_symmetry(nf),get_thm(conversion)->f),conversion);
 Theorem edge_hat=proof_congruence(at,proof_refl(e),move_at(s,3,Y));
 edge_hat=proof_trans(edge_hat,proof_symm(move_at(s,5,Y)));
 Theorem second=logic_from_truth(g,proof_equation(eq_introduce(edge_hat)));
 Theorem result=fol_align_conclusion(bool_implications_conjoin(first,second),goal.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}
static Theorem literal_nat_build(void *arg){
 Kind *k=arg;DefinitionState *s=k->s;Symbol value=four_color_replacement_ordinal(s,k->kind),nat=require_to_nat(s);
 const DefinitionChallenge *c=arithmetic_challenge("to-nat-identity");
 Theorem law=require_arithmetic_theorem(s,c);Symbol op=definition_require(s,&c->recipe);
 law=proof_trans(proof_equation(law),opened(op,X,Y));
 law=proof_equation(proof_template_instantiate(law,value,Y));
 Theorem premise=four_color_ordinal_literal_natural(s,k->kind);
 Theorem result=apply(logic_from_truth(boolean.True,law),logic_from_truth(boolean.True,proof_equation(premise)));
 result=fol_align_conclusion(result,eq_value(unary(nat,value),value));
 return eq_eliminate(proof_as_application(logic_close(result),equality_axioms.Eq,unary(nat,value),value));
}
static Theorem literal_nat(DefinitionState *s,unsigned k){
 Kind request={s,k};char key[80];snprintf(key,sizeof key,"four-color.quiz-literal-to-nat.%u.v1",k);
 Symbol value=four_color_replacement_ordinal(s,k);
 return lemma_require(key,(ThmBody){unary(require_to_nat(s),value),value,X,Y},literal_nat_build,&request);
}

static Theorem small_face_period(DefinitionState *s,Symbol target,unsigned size){
 const char *deps[]={"map-face-cycle-start","map-face-cycle-step"};
 for(unsigned i=0;i<2;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 for(unsigned i=0;i<size;++i)(void)literal_nat(s,i);
 Symbol darts=require_map_darts(s),face=require_map_face(s),orbit=require_map_face_orbit(s),
  card=require_nat_cardinality(s),cycle=require_map_face_cycle(s),normal=require_to_list(s),
  nat=require_to_nat(s),succ=require_natural_successor(s),at=require_graph_apply(s);
 FolOperator ops[]={{darts,0,1},{face,0,1},{orbit,0,2},{card,0,1},{cycle,0,2},{normal,0,1},
  {nat,0,1},{succ,0,1},{at,0,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=goal.x;
 Theorem input=logic_assume(g),live=logic_and_left(input),length=logic_and_right(input);
 Symbol word=unary(normal,term(cycle,X,Y)),F=unary(face,X),n=four_color_replacement_ordinal(s,size),
  count=unary(card,term(orbit,X,Y)),zero=term(at,word,boolean.False);
 Theorem initial=apply(fact(s,"map-face-cycle-start",X,Y,g),live);
 initial=fol_align_conclusion(initial,eq_value(zero,Y));Theorem current=logic_eq_symmetry(initial);
 for(unsigned i=0;i<size;++i){
  Symbol j=four_color_replacement_ordinal(s,i),nj=unary(nat,j),next=unary(succ,nj),
   here=term(at,word,nj),left=term(at,F,here);
  Theorem normalized=literal_nat(s,i);
  Theorem member=logic_from_truth(g,proof_equation(four_color_ordinal_literal_member(s,i,size)));
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(length),j,true));
  member=fol_rewrite_reverse(member,proof_congruence(sets.In,normalized,proof_refl(count)));
  Theorem step=apply(fact(s,"map-face-cycle-step",X,pair(Y,j),g),bool_implications_conjoin(live,member));
  Symbol body=eq_value(ctx_lift(left),term(at,ctx_lift(word),
   ite(eq_value(ctx_lift(next),context.Bvar0),boolean.False,ctx_lift(next))));
  Theorem change=fol_object_congruence(length,body);
  step=fol_align_conclusion(step,view(get_thm(change)->y,equality_axioms.Eq).x);
  step=logic_eq_rewrite(step,change);
  Theorem successor=proof_trans(proof_diagonal_congruence(succ,normalized),four_color_ordinal_literal_next(s,i));
  Theorem decision=proof_trans(proof_congruence(equality_axioms.Eq,successor,proof_refl(n)),
   four_color_ordinal_literal_equal(s,i+1,size));
  Symbol jnext=four_color_replacement_ordinal(s,i+1);
  Theorem branch=ite_rewrite(decision,proof_refl(boolean.False),successor);
  branch=proof_trans(branch,i+1==size?ite_true(boolean.False,jnext):ite_false(boolean.False,jnext));
  Theorem leftEq=proof_congruence(at,proof_refl(F),proof_congruence(at,proof_refl(word),normalized)),
   rightEq=proof_congruence(at,proof_refl(word),branch),equation=proof_congruence(equality_axioms.Eq,leftEq,rightEq);
  step=fol_align_conclusion(step,get_thm(equation)->out);step=fol_rewrite(step,equation);
  Theorem advanced=at_argument(at,F,current);current=logic_eq_transitive(advanced,step);
 }
 Theorem result=fol_align_conclusion(logic_eq_transitive(current,initial),goal.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

typedef struct {
 DefinitionState *s;Moves live;Symbol move,orbit;Theorem valid,minimal,raw_darts;
 struct {Symbol value;Theorem proof;} memo[512],rules[256];size_t count,rule_count;
} Rotation;
static Theorem rotation_rules(Rotation *r,Symbol x){
 for(size_t i=0;i<r->rule_count;++i)if(r->rules[i].value==x)return r->rules[i].proof;
 Theorem live=move_live(&r->live,x),premise=bool_implications_conjoin(r->valid,bool_implications_conjoin(r->minimal,live));
 Theorem result=apply(fact(r->s,"map-quiz-permutation-laws",X,x,r->live.guard),premise);
 Symbol at=r->live.at,e=r->live.fields[0],n=r->live.fields[1],f=r->live.fields[2],ex=term(at,e,x);
 Symbol expected=both(eq_value(term(at,e,ex),x),both(
  eq_value(term(at,n,term(at,n,term(at,n,x))),x),
  eq_value(term(at,f,x),term(at,n,term(at,n,ex)))));
 result=fol_align_conclusion(result,expected);
 theory_require(r->rule_count<sizeof r->rules/sizeof *r->rules,"quiz rotation rules capacity");
 r->rules[r->rule_count].value=x;r->rules[r->rule_count++].proof=result;return result;
}
/* Normal forms in the two finite rotations: F=N^2 E, E^2=1, N^3=1.
 * Each rewrite is an ordinary semantic equation at a proved live dart.
 * This bounded DAG helper handles only the fixed quiz expressions; it does
 * not create or verify a separate permutation execution trace. */
static Theorem rotation_normal(Rotation *r,Symbol value){
 for(size_t i=0;i<r->count;++i)if(r->memo[i].value==value)return r->memo[i].proof;
 Symbol g=r->live.guard;Theorem result;
 if(value==Y)result=logic_from_truth(g,proof_equation(eq_reflexive(Y)));
 else{
  ThmBody shape=*get_thm(theory_node(value).definition);
  if(shape.f==r->move){
   ThmBody args=view(shape.y,boolean.Pair);unsigned k=0;
   while(k<20&&args.x!=four_color_map_quiz_kind(r->s,k))++k;
   theory_require(k<20&&shape.x==X,"fixed semantic quiz move");
   Theorem convert=move_at(r->s,k,args.y);
   Theorem raw=logic_from_truth(g,proof_equation(eq_introduce(convert)));
   result=logic_eq_transitive(raw,rotation_normal(r,get_thm(convert)->f));
  }else{
   theory_require(shape.f==r->live.at,"quiz permutation application");
   /* A saved expression can retain selector(X,X) from before the unary
    * convention was prepared. Cast that application before identifying N/E/F. */
   Theorem alias=0;
   unsigned k=move_permutation(&r->live,shape.x,&alias);
   theory_require(k<3,"fixed rotation uses an ambient permutation");
   if(alias)shape.x=get_thm(alias)->f;
   Theorem inner=rotation_normal(r,shape.y);
   result=at_argument(shape.f,shape.x,inner);
   if(alias){
    Theorem eq=proof_congruence(shape.f,alias,proof_refl(shape.y));
    result=logic_eq_transitive(logic_from_truth(g,proof_equation(eq_introduce(eq))),result);
   }
   Symbol argument=view(get_thm(inner)->y,equality_axioms.Eq).y;
   Theorem reduction=0;
   if(shape.x==r->live.fields[2])reduction=logic_and_right(logic_and_right(rotation_rules(r,argument)));
   else if(argument!=Y){
    ThmBody one=view(argument,r->live.at);
    if(shape.x==r->live.fields[0]&&one.x==shape.x)reduction=logic_and_left(rotation_rules(r,one.y));
    if(shape.x==r->live.fields[1]&&one.x==shape.x&&one.y!=Y){
     ThmBody two=view(one.y,r->live.at);
     if(two.x==shape.x)reduction=logic_and_left(logic_and_right(rotation_rules(r,two.y)));
    }
   }
   if(reduction){
    result=logic_eq_transitive(result,reduction);
    result=logic_eq_transitive(result,rotation_normal(r,view(get_thm(reduction)->y,equality_axioms.Eq).y));
   }
  }
 }
 theory_require(r->count<sizeof r->memo/sizeof *r->memo,"quiz rotation normal form capacity");
 r->memo[r->count].value=value;r->memo[r->count++].proof=result;return result;
}
static Theorem transitions_body(Rotation *r,Symbol goal){
 Theorem d=theory_node(goal).definition;ThmBody body=*get_thm(d);
 if(body.f==boolean.And)return bool_implications_conjoin(transitions_body(r,body.x),transitions_body(r,body.y));
 theory_require(body.f==equality_axioms.Eq,"quiz transition equation");
 Theorem lhs=rotation_normal(r,body.x),rhs=rotation_normal(r,body.y);
 ThmBody a=view(get_thm(lhs)->y,equality_axioms.Eq),b=view(get_thm(rhs)->y,equality_axioms.Eq);
 if(a.y!=b.y)theory_diagnose_terms("quiz transition normal forms",a.y,b.y);
 theory_require(a.y==b.y,"quiz transition normal forms");return logic_eq_transitive(lhs,logic_eq_symmetry(rhs));
}
static Theorem face_orbit_next(Rotation *r,Symbol x){
 Symbol g=r->live.guard,fx=term(r->live.at,r->live.fields[2],x);
 Theorem live=logic_eq_rewrite(move_live(&r->live,x),logic_eq_argument(sets.In,r->raw_darts,x,true));
 Theorem step=apply(fact(r->s,"map-face-orbit-step",X,x,g),
  bool_implications_conjoin(r->valid,live));
 return fol_align_conclusion(step,eq_value(term(r->orbit,X,fx),term(r->orbit,X,x)));
}
static Theorem orbit_argument(Rotation *r,Theorem equal){
 ThmBody ends=view(get_thm(equal)->y,equality_axioms.Eq);
 Theorem result=fol_object_congruence(equal,term(r->orbit,ctx_lift(X),context.Bvar0));
 return fol_align_conclusion(result,eq_value(term(r->orbit,X,ends.x),term(r->orbit,X,ends.y)));
}
static Theorem faces_body(Rotation *r,Symbol goal){
 ThmBody body=*get_thm(theory_node(goal).definition);
 if(body.f==boolean.And)return bool_implications_conjoin(faces_body(r,body.x),faces_body(r,body.y));
 theory_require(body.f==equality_axioms.Eq,"quiz face equation");
 ThmBody lhs=view(body.x,r->orbit),rhs=view(body.y,r->orbit),move=view(lhs.y,r->move),args=view(move.y,boolean.Pair);
 unsigned kind=0;while(kind<20&&args.x!=four_color_map_quiz_kind(r->s,kind))++kind;
 theory_require(kind<20,"quiz face kind");
 unsigned count=kind>=15?kind-13:(kind==6||kind==7)?2:(kind==3||kind==4||kind==5)?1:0;
 bool reverse=kind==5;Symbol x=reverse?lhs.y:rhs.y,target=reverse?rhs.y:lhs.y;
 Theorem orbit=logic_from_truth(r->live.guard,proof_equation(eq_reflexive(term(r->orbit,X,x))));
 /* The prescribed short face path is part of this fixed mathematical law;
  * there is no search over concrete configurations or data-table entries. */
 for(unsigned i=0;i<count;++i){
  /* Reuse the already proved carrier law at a named move boundary. */
  if(theory_node(x).definition&&get_thm(theory_node(x).definition)->f==r->move){
   ThmBody q=view(x,r->move),a=view(q.y,boolean.Pair);
   Theorem live=apply(fact(r->s,"map-quiz-move-live",X,q.y,r->live.guard),move_live(&r->live,a.y));
   live=fol_align_conclusion(live,set_in(x,r->live.darts));
   theory_require(r->live.count<sizeof r->live.memo/sizeof *r->live.memo,"quiz face carrier capacity");
   r->live.memo[r->live.count].value=x;r->live.memo[r->live.count++].proof=live;
  }
  Theorem step=face_orbit_next(r,x);orbit=logic_eq_transitive(step,orbit);
  x=term(r->live.at,r->live.fields[2],x);
 }
 Theorem a=rotation_normal(r,x),b=rotation_normal(r,target);
 ThmBody ae=view(get_thm(a)->y,equality_axioms.Eq),be=view(get_thm(b)->y,equality_axioms.Eq);
 if(ae.y!=be.y)theory_diagnose_terms("quiz face path endpoints",ae.y,be.y);
 theory_require(ae.y==be.y,"quiz face path endpoints");
 Theorem endpoints=logic_eq_transitive(a,logic_eq_symmetry(b));
 Theorem result=logic_eq_transitive(logic_eq_symmetry(orbit_argument(r,endpoints)),orbit);
 if(reverse)result=logic_eq_symmetry(result);
 return fol_align_conclusion(result,goal);
}
static Theorem rotation_finish(Rotation *r,Theorem derived,Symbol goal){
 ThmBody a=view(get_thm(derived)->y,equality_axioms.Eq),b=view(goal,equality_axioms.Eq);
 Theorem l=rotation_normal(r,a.x),rr=rotation_normal(r,a.y),
  gl=rotation_normal(r,b.x),gr=rotation_normal(r,b.y);
 Symbol nl=view(get_thm(l)->y,equality_axioms.Eq).y,nr=view(get_thm(rr)->y,equality_axioms.Eq).y,
  ngl=view(get_thm(gl)->y,equality_axioms.Eq).y,ngr=view(get_thm(gr)->y,equality_axioms.Eq).y;
 if(nl!=ngl)theory_diagnose_terms("quiz fan left endpoint",nl,ngl);
 if(nr!=ngr)theory_diagnose_terms("quiz fan right endpoint",nr,ngr);
 theory_require(nl==ngl&&nr==ngr,"quiz fan endpoints");
 Theorem left=logic_eq_transitive(gl,logic_eq_symmetry(l)),right=logic_eq_transitive(rr,logic_eq_symmetry(gr));
 return logic_eq_transitive(logic_eq_transitive(left,derived),right);
}
static Theorem spoke_period(Rotation *r,Theorem degree,unsigned size){
 Symbol g=r->live.guard,e=r->live.fields[0],f=r->live.fields[2],
  ex=term(r->live.at,e,Y),returned=ex;
 for(unsigned i=0;i<size;++i)returned=term(r->live.at,f,returned);
 char name[80];snprintf(name,sizeof name,"map-quiz-face-period-%u",size);
 Theorem period=apply(fact(r->s,name,X,ex,g),bool_implications_conjoin(move_live(&r->live,ex),degree));
 return fol_align_conclusion(period,eq_value(returned,ex));
}
static Theorem fan_wrap_body(Rotation *r,Symbol goal,Theorem degree,unsigned size){
 Symbol e=r->live.fields[0],n=r->live.fields[1];
 Theorem period=spoke_period(r,degree,size);
 /* The two contexts are the algebraic rearrangements used in redpart.v.
  * They transport the single face-period equation. Normalization checks
  * both endpoint identities using E²=N³=1 and F=N²E. */
 Theorem left=period;
 for(unsigned i=0;i<size-3;++i){left=at_argument(r->live.at,n,left);left=at_argument(r->live.at,e,left);}
 left=at_argument(r->live.at,n,left);left=at_argument(r->live.at,n,left);
 Theorem right=period;
 const unsigned word[]={1,0,1,0,1};
 for(unsigned i=0;i<5;++i)right=at_argument(r->live.at,r->live.fields[word[i]],right);
 right=logic_eq_symmetry(right);
 ThmBody parts=view(goal,boolean.And);
 return bool_implications_conjoin(rotation_finish(r,left,parts.x),rotation_finish(r,right,parts.y));
}
static Theorem left_fan_faces_body(Rotation *r,Symbol goal,Theorem period){
 ThmBody body=*get_thm(theory_node(goal).definition);
 if(body.f==boolean.And)return bool_implications_conjoin(left_fan_faces_body(r,body.x,period),left_fan_faces_body(r,body.y,period));
 theory_require(body.f==equality_axioms.Eq,"left fan face equation");
 ThmBody source=view(body.x,r->orbit),target=view(body.y,r->orbit),move=view(source.y,r->move),args=view(move.y,boolean.Pair);
 unsigned kind=8;while(kind<11&&args.x!=four_color_map_quiz_kind(r->s,kind))++kind;
 theory_require(kind<11,"left fan kind");
 Theorem transported=period;
 for(unsigned i=0;i<kind-5;++i){
  transported=at_argument(r->live.at,r->live.fields[1],transported);
  transported=at_argument(r->live.at,r->live.fields[0],transported);
 }
 transported=at_argument(r->live.at,r->live.fields[0],transported);
 transported=at_argument(r->live.at,r->live.fields[2],transported);
 Symbol next=term(r->live.at,r->live.fields[2],target.y);
 Theorem endpoints=rotation_finish(r,transported,eq_value(next,source.y));
 Theorem same=orbit_argument(r,endpoints),step=face_orbit_next(r,target.y);
 return fol_align_conclusion(logic_eq_transitive(logic_eq_symmetry(same),step),goal);
}
static Theorem inner_roots_body(Rotation *r,Symbol goal,Theorem degree,unsigned size){
 Theorem period=spoke_period(r,degree,size),rows[5];Symbol e=r->live.fields[0],n=r->live.fields[1],tail=goal;
 unsigned count=0;
 for(unsigned j=2;j<=size-2;++j){
  Symbol row=tail;
  if(j<size-2){ThmBody parts=view(tail,boolean.And);row=parts.x;tail=parts.y;}
  ThmBody parts=view(row,boolean.And);Theorem edge;
  if(j<size-2)edge=transitions_body(r,parts.x);
  else{
   Theorem end=period;
   for(unsigned i=0;i<2;++i){end=at_argument(r->live.at,n,end);end=at_argument(r->live.at,e,end);}
   end=at_argument(r->live.at,e,end);edge=rotation_finish(r,end,parts.x);
  }
  Theorem right=period;
  for(unsigned i=0;i<size-j;++i){right=at_argument(r->live.at,n,right);right=at_argument(r->live.at,e,right);}
  right=at_argument(r->live.at,e,right);right=at_argument(r->live.at,n,right);
  rows[count++]=bool_implications_conjoin(edge,rotation_finish(r,right,parts.y));
 }
 Theorem result=rows[--count];while(count)result=bool_implications_conjoin(rows[--count],result);
 return result;
}
static Theorem converse_field_faces(Rotation *r,Symbol goal,bool c12){
 Symbol rows=goal,face=r->live.fields[2],at=r->live.at;
 Theorem answer[5];
 for(unsigned i=0;i<5;++i){
  Symbol item=rows;
  if(i<4){ThmBody pair=view(rows,boolean.And);item=pair.x;rows=pair.y;}
  ThmBody eq=view(item,equality_axioms.Eq);
  Symbol source=view(eq.x,r->orbit).y,target=view(eq.y,r->orbit).y;
  Symbol left=i<2&&!c12?term(at,face,source):source;
  Symbol right=i<2&&c12?term(at,face,target):target;
  Theorem point=transitions_body(r,eq_value(left,right));
  Theorem orbit=orbit_argument(r,point);
  if(i<2){
   if(c12)orbit=logic_eq_transitive(orbit,face_orbit_next(r,target));
   else orbit=logic_eq_transitive(logic_eq_symmetry(face_orbit_next(r,source)),orbit);
  }
  answer[i]=fol_align_conclusion(orbit,item);
 }
 Theorem result=answer[4];
 for(unsigned i=4;i-->0;)result=bool_implications_conjoin(answer[i],result);
 return result;
}
static Theorem converse_degree_wrap(Rotation *r,Symbol goal,Theorem degree,unsigned size,unsigned inverse_steps){
 Symbol g=r->live.guard,at=r->live.at,e=r->live.fields[0],n=r->live.fields[1],f=r->live.fields[2];
 ThmBody expected=view(get_thm(degree)->y,equality_axioms.Eq);
 Symbol face=view(expected.x,require_nat_cardinality(r->s)).x;
 Symbol spoke=view(face,r->orbit).y;
 char name[80];snprintf(name,sizeof name,"map-quiz-face-period-%u",size);
 Theorem period=apply(fact(r->s,name,X,spoke,g),bool_implications_conjoin(move_live(&r->live,spoke),degree));
 for(unsigned i=0;i<inverse_steps;++i){period=at_argument(at,n,period);period=at_argument(at,e,period);}
 period=at_argument(at,e,period);
 ThmBody eq=view(goal,equality_axioms.Eq);
 Symbol hat=view(eq.x,r->orbit).y,source=view(eq.y,r->orbit).y;
 Theorem end=rotation_finish(r,period,eq_value(source,term(at,f,hat)));
 Theorem orbit=logic_eq_transitive(orbit_argument(r,end),face_orbit_next(r,hat));
 return fol_align_conclusion(logic_eq_symmetry(orbit),goal);
}
typedef enum {QUIZ_TRANSITIONS,QUIZ_FACES,QUIZ_FAN_WRAP,QUIZ_FAN_FACES,QUIZ_INNER_ROOTS,ROTATION_WORDS,
  CONVERSE_C4_FACES,CONVERSE_C4_WRAP,CONVERSE_C12_FACES,CONVERSE_C12_WRAP} GeometryKind;
static Theorem basic_geometry(DefinitionState *s,Symbol target,GeometryKind kind,unsigned fan){
 bool quiz_faces=kind==QUIZ_FACES||kind==QUIZ_FAN_FACES;
 bool converse_faces=kind==CONVERSE_C4_FACES||kind==CONVERSE_C12_FACES;
 bool converse_wrap=kind==CONVERSE_C4_WRAP||kind==CONVERSE_C12_WRAP;
 bool faces=quiz_faces||converse_faces||converse_wrap;
 (void)four_color_finitary_fact(s,"map-quiz-permutation-laws",X,Y);
 (void)four_color_finitary_fact(s,"map-closed-carrier",X,Y);
 if(faces)(void)four_color_finitary_fact(s,"map-face-orbit-step",X,Y);
 if(quiz_faces)(void)four_color_finitary_fact(s,"map-quiz-move-live",X,Y);
 if(fan){char name[80];snprintf(name,sizeof name,"map-quiz-face-period-%u",fan);(void)four_color_finitary_fact(s,name,X,Y);}
 if(kind!=ROTATION_WORDS&&!converse_faces&&!converse_wrap)
  for(unsigned k=1;k<=((faces||kind==QUIZ_INNER_ROOTS)?19:14);++k)(void)move_case(s,k);
 Symbol selectors[]={require_map_edge(s),require_map_node(s),require_map_face(s)},
  darts=require_map_darts(s),at=require_graph_apply(s),move=require_map_quiz_move(s),
  minimal=require_map_minimal_counterexample(s),valid=require_is_finite_map(s),
  under=require_closed_under(s),closed=require_map_closed(s),orbit=require_map_face_orbit(s);
 FolOperator ops[]={{darts,0,1},{selectors[0],0,1},{selectors[1],0,1},{selectors[2],0,1},
  {at,0,2},{move,0,2},{minimal,0,1},{valid,0,1},{orbit,0,2},{require_nat_cardinality(s),0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem input=logic_assume(goal.x);if(fan)input=logic_and_left(input);
 Theorem rest=logic_and_right(input);
 Rotation r={.s=s,.move=move,.orbit=orbit,.valid=logic_and_left(input),.minimal=logic_and_left(rest),
  .live={.guard=goal.x,.darts=unary(darts,X),.start=Y,.at=at,.live=logic_and_right(rest)}};
 Theorem carrier=fol_rewrite(fact(s,"map-closed-carrier",X,Y,goal.x),opened(closed,X,r.live.darts));
 Theorem rows[]={logic_and_left(carrier),logic_and_left(logic_and_right(carrier)),logic_and_right(logic_and_right(carrier))};
 for(unsigned i=0;i<3;++i){r.live.fields[i]=unary(selectors[i],X);r.live.closed[i]=fol_rewrite(rows[i],opened(under,r.live.darts,r.live.fields[i]));}
 if(faces){
  Theorem law=four_color_normalization_identity(require_to_finite_map(s),X);
  Theorem normal=bool_implication_transitive(fol_align_conclusion(r.valid,get_thm(law)->x),law);
  r.raw_darts=four_color_raw_map_field(s,darts,X,p0(X),normal);
 }
 Theorem result;
 if(fan){
  Theorem degree=logic_and_right(logic_assume(goal.x));
  if(kind==QUIZ_INNER_ROOTS)result=inner_roots_body(&r,goal.y,degree,fan);
  else if(converse_wrap)result=converse_degree_wrap(&r,goal.y,degree,fan,kind==CONVERSE_C4_WRAP?3:2);
  else result=faces?left_fan_faces_body(&r,goal.y,spoke_period(&r,degree,fan)):fan_wrap_body(&r,goal.y,degree,fan);
 }else if(converse_faces)result=converse_field_faces(&r,goal.y,kind==CONVERSE_C12_FACES);
 else result=faces?faces_body(&r,goal.y):transitions_body(&r,goal.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}

#include "quiz-face-transport.inc"
#include "quiz-corner-moves.inc"
#include "quiz-corner-extension.inc"

Theorem four_color_quiz_geometry(DefinitionState *s,const char *name,Symbol target){
 if(!strcmp(name,"map-discharge-c4-rotations"))return basic_geometry(s,target,ROTATION_WORDS,0);
 if(!strcmp(name,"map-discharge-c4-faces"))return basic_geometry(s,target,CONVERSE_C4_FACES,0);
 if(!strncmp(name,"map-discharge-c4-wrap-",22))return basic_geometry(s,target,CONVERSE_C4_WRAP,(unsigned)(name[22]-'0'));
 if(!strcmp(name,"map-discharge-c12-faces"))return basic_geometry(s,target,CONVERSE_C12_FACES,0);
 if(!strncmp(name,"map-discharge-c12-wrap-",23))return basic_geometry(s,target,CONVERSE_C12_WRAP,(unsigned)(name[23]-'0'));
 if(!strcmp(name,"map-quiz-corner-moves"))return quiz_corner_moves(s,target,0);
 if(!strcmp(name,"map-quiz-corner-cubic"))return quiz_corner_moves(s,target,1);
 if(!strcmp(name,"map-quiz-face-cubic-rotation"))return quiz_corner_moves(s,target,2);
 if(!strcmp(name,"map-quiz-corner-extension"))return corner_extension(s,target);
 if(!strcmp(name,"map-quiz-root-seed"))return corner_root_seed(s,target);
 if(!strncmp(name,"map-quiz-face-period-",21))return small_face_period(s,target,(unsigned)(name[21]-'0'));
 if(!strncmp(name,"map-quiz-fan-wrap-",18))return basic_geometry(s,target,QUIZ_FAN_WRAP,(unsigned)(name[18]-'0'));
 if(!strncmp(name,"map-quiz-left-fan-faces-",24))return basic_geometry(s,target,QUIZ_FAN_FACES,(unsigned)(name[24]-'0'));
 if(!strncmp(name,"map-quiz-inner-roots-",21))return basic_geometry(s,target,QUIZ_INNER_ROOTS,(unsigned)(name[21]-'0'));
 if(!strcmp(name,"map-quiz-right-fan-faces"))return basic_geometry(s,target,QUIZ_FACES,0);
 if(!strcmp(name,"map-quiz-root-edges"))return root_edges(s,target);
 if(!strcmp(name,"map-quiz-permutation-laws"))return permutation_laws(s,target);
 if(!strcmp(name,"map-quiz-basic-transitions")||!strcmp(name,"map-quiz-fan-inputs"))return basic_geometry(s,target,QUIZ_TRANSITIONS,0);
 if(!strcmp(name,"map-quiz-basic-faces"))return basic_geometry(s,target,QUIZ_FACES,0);
 if(!strcmp(name,"map-face-cycle-start")||!strcmp(name,"map-face-cycle-step"))
  return cycle_step(s,target,!strcmp(name,"map-face-cycle-start"));
 if(!strcmp(name,"map-face-cycle-value"))return cycle_value(s,target);
 if(!strcmp(name,"map-face-cycle-coordinate"))return cycle_coordinate(s,target,true);
 if(!strcmp(name,"map-face-cycle-index-readback"))return cycle_coordinate(s,target,false);
 if(!strcmp(name,"map-face-cycle-transport-anchor"))return cycle_transport(s,target,true);
 if(!strcmp(name,"map-face-cycle-transport-point"))return cycle_transport(s,target,false);
 if(!strcmp(name,"map-quiz-location-live"))return location_live(s,target);
 theory_require(!strcmp(name,"map-quiz-move-live"),"quiz geometry theorem");
 (void)four_color_finitary_fact(s,"map-closed-carrier",X,Y);
 Symbol darts=require_map_darts(s),edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),
   at=require_graph_apply(s),move=require_map_quiz_move(s),closed=require_map_closed(s),under=require_closed_under(s);
 FolOperator ops[]={{darts,0,1},{edge,0,1},{node,0,1},{face,0,1},{at,0,2},{move,0,2}};
 FolFold scopes[6];fol_operators_begin(scopes,6,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Moves m={.guard=goal.x,.darts=unary(darts,X),.start=unary(boolean.P1,Y),.at=at,.live=logic_assume(goal.x)};
 Theorem all=logic_from_truth(goal.x,four_color_finitary_fact(s,"map-closed-carrier",X,Y));
 all=fol_rewrite(all,opened(closed,X,m.darts));
 Theorem facts[]={logic_and_left(all),logic_and_left(logic_and_right(all)),logic_and_right(logic_and_right(all))};
 Symbol fields[]={edge,node,face};
 for(unsigned k=0;k<3;++k){m.fields[k]=unary(fields[k],X);m.closed[k]=fol_rewrite(facts[k],opened(under,m.darts,m.fields[k]));}
 Theorem definition=opened(move,X,Y),result=move_live(&m,get_thm(definition)->f);
 result=fol_rewrite_reverse(result,proof_congruence(sets.In,definition,proof_refl(m.darts)));
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(scopes,6);return result;
}
