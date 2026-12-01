/* Direct semantic Kempe inference rules. The C compiler composes their
 * applications; there is no predicate describing a derivation history. */
#include "internal.h"
#include "definitions/four-color/decoded.h"
#include "definitions/functions.h"
#include "definitions/auxiliary.h"
#include "definitions/graphs.h"
#include "definitions/lists.h"
#include "definitions/cardinals.h"
#include "definitions/set-theory.h"
#include "prover/sets/basic.h"
#include "prover/sets/algebra.h"
#include "prover/lists/theorems.h"
#include "prover/arithmetic/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "color-words.h"
#include "color-bits.h"
#include "palette.h"
#include "predecessor-laws.h"
#include "definitions/four-color/matching-code.h"
#include "definitions/four-color/masks.h"
#include "definitions/four-color/color-bits.h"
#include "prover/core/lemma-store.h"
#include "prover/logic/meet.h"
#include <stdio.h>

static Theorem chain(Theorem a,Theorem b){
 if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
 return proof_trans(a,b);
}
static Theorem apply(Theorem rule,Theorem fact){
 ThmBody p=view(get_thm(rule)->y,boolean.Impl);
 return logic_apply(rule,fol_align_conclusion(fact,p.x));
}
static Theorem named(DefinitionState*s,const char*name,Symbol x,Symbol y){
 const DefinitionChallenge*c=four_color_finitary_challenge(name);
 Theorem t=require_four_color_finitary_theorem(s,c);
 t=chain(proof_equation(t),opened(definition_require(s,&c->recipe),X,Y));
 return proof_equation(proof_template_instantiate(t,x,y));
}
static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem qchain(Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));
 return logic_eq_transitive(a,b);
}
static Theorem use(Theorem law,Theorem fact){return apply(logic_from_truth(get_thm(fact)->x,proof_equation(law)),fact);}
static Theorem true_equality(Theorem fact){
 Symbol p=get_thm(fact)->y;
 Theorem t=proof_congruence(equality_axioms.Eq,logic_proposition(p),proof_refl(boolean.True));
 t=chain(chain(t,eq_round_true(p)),proof_symm(logic_proposition(p)));
 return fol_rewrite_reverse(fact,t);
}
static Symbol active_body(DefinitionState*s,Symbol t,Symbol d,bool support){
 Symbol v=term(require_graph_apply(s),ctx_lift(t),context.Bvar0),p=unary(boolean.Not,eq_value(v,ctx_lift(d)));
 return support?both(set_in(v,require_nonzero_colors(s)),p):p;
}
static Symbol active_set(DefinitionState*s,Symbol t,Symbol d){
 return set_select(unary(require_list_length(s),t),active_body(s,t,d,false));
}
/* Source validity eliminates totalization. Nonzero support is redundant on
 * the domain, so the count and mask-action selections share one semantic set. */
Theorem four_color_trace_active_views(DefinitionState*s,Symbol target){
 Symbol active=require_trace_active(s),trace=require_to_trace(s),dir=require_kempe_direction_private(s),
  len=require_list_length(s),range=require_function_image(s),space=require_trace_space(s),
  nz=require_nonzero_colors(s),at=require_graph_apply(s),n=unary(len,X);
 (void)named(s,"trace-space-shape",X,n);(void)list_truth(s,"list-length-valid",X,Y);
 (void)set_select_congruence(X,X,Y);
 FolOperator ops[]={{active,0,2},{trace,0,1},{dir,0,1},{len,0,1},{range,0,1},{space,0,1},{at,0,2},
  {require_is_list(s),0,1}};FolFold folds[8];fol_operators_begin(folds,8,ops);
 ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);Symbol g=statement.x;
 Theorem shape=use(named(s,"trace-space-shape",X,n),logic_and_left(logic_assume(g))),valid=logic_and_left(shape);
 Theorem rest=logic_and_right(logic_and_right(shape)),support=logic_and_left(rest),fixed=logic_and_right(rest);
 Theorem direction=use(four_color_normalization_identity(dir,Y),logic_and_right(logic_assume(g)));
 Theorem d=opened(active,X,Y);
 FolFold rawTrace,rawActive;fol_unfold_begin(&rawTrace,trace);fol_unfold_begin(&rawActive,active);
 fixed=fol_align_conclusion(fixed,eq_value(unary(trace,X),X));
 d=chain(d,fol_equal(get_thm(d)->f,active_set(s,unary(trace,X),unary(dir,Y))));
 fol_fold_end(&rawActive);fol_fold_end(&rawTrace);
 Theorem raw=qchain(under(g,d),fol_object_congruence(fixed,active_set(s,context.Bvar0,ctx_lift(unary(dir,Y)))));
 raw=qchain(raw,fol_object_congruence(direction,active_set(s,ctx_lift(X),context.Bvar0)));
 Symbol first=active_body(s,X,Y,false),second=active_body(s,X,Y,true);
 Theorem law=proof_equation(set_select_congruence(n,first,second));
 Symbol all=view(get_thm(law)->f,boolean.Impl).x,i=fol_witness(all,false),h=both(g,set_in(i,n));
 Theorem bound=logic_and_right(logic_assume(h)),member=list_index_range(s,X,i,logic_weaken(h,valid),bound);
 Symbol value=term(at,X,i);
 member=apply(use(set_subset_eliminate(value,unary(range,X),nz),logic_weaken(h,support)),member);
 Symbol neq=unary(boolean.Not,eq_value(value,Y));
 Theorem same=logic_eq_argument(boolean.And,true_equality(member),neq,false);
 same=qchain(same,under(h,boolean_equation(both(boolean.True,neq),neq,1,&neq)));
 same=logic_eq_symmetry(same);
 same=fol_align_conclusion(same,eq_value(ctx_let(i,first),ctx_let(i,second)));
 Theorem lifted=use(law,fol_all_intro(all,logic_curry(same)));
 Theorem result=bool_implications_conjoin(raw,qchain(raw,lifted));
 fol_operators_end(folds,8);return fol_align_conclusion(result,statement.y);
}
/* Both rules use exactly the same family argument: a good trace in a closed
 * family yields an extension in that family. Palette and cover only differ
 * in how they produce that member. */
Theorem four_color_code_good_step(DefinitionState*s,Symbol target,bool palette){
 const char*hitName=palette?"kempe-palette-hit":"kempe-cover-hit";
 (void)named(s,hitName,X,Y);
 Symbol codeGood=require_diagram_code_good(s),rawGood=require_diagram_good_at_trace(s),
  decode=require_diagram_decode(s),codeValid=require_diagram_code_valid(s),ring=require_diagram_code_ring(s),
  len=require_list_length(s),space=require_trace_space(s),closed=require_kempe_closed(s),
  cover=require_matching_cover(s),flip=require_trace_flip(s),rename=require_trace_palette(s);
 FolOperator ops[]={{codeGood,0,2},{rawGood,0,2},{codeValid,0,1},{ring,0,1},{len,0,1},{space,0,1},
  {closed,0,2},{cover,0,2},{flip,0,2},{rename,0,2},{require_trace_active(s),0,2},
  {require_nat_cardinality(s),0,1},{require_permutation_on(s),0,2},{require_four_colors(s),0,0},
  {require_nonzero_colors(s),0,0},{require_diagram_extension_at_trace(s),0,2}};
 FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
 ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=statement.x,t=p0(Y),diagram=unary(decode,X),n=unary(len,unary(ring,X));
 Theorem publicDef=opened(codeGood,X,t);ThmBody publicBody=view(get_thm(publicDef)->f,boolean.Impl);
 Symbol h=both(g,publicBody.x);Theorem valid=logic_and_left(logic_extract(h,publicBody.x)),trace=logic_and_right(logic_extract(h,publicBody.x));
 Theorem rawDef=opened(rawGood,diagram,t);ThmBody rawBody=view(get_thm(rawDef)->f,boolean.And);
 Symbol family=fol_witness(rawBody.y,false),condition=get_thm(fol_evaluate(family,view(rawBody.y,quantifiers.AllImpl).x))->f,k=both(h,condition);
 Theorem familyFacts=logic_extract(k,condition),closure=logic_and_left(familyFacts),member=logic_and_right(familyFacts);
 Theorem premises=logic_weaken(k,logic_assume(g)),previous;Symbol next;
 if(palette){
  Symbol perm=p1(Y);Theorem permutation=logic_and_left(premises);
  Theorem law=named(s,hitName,pair(n,family),pair(t,perm));
  member=apply(logic_from_truth(k,law),bool_implications_conjoin(closure,bool_implications_conjoin(member,permutation)));
  previous=logic_and_right(premises);next=term(rename,t,perm);
 }else{
  Symbol d=p0(p1(Y)),masks=p1(p1(Y));Theorem direction=logic_and_left(premises),rest=logic_and_right(premises),covered=logic_and_left(rest),predecessors=logic_and_right(rest);
  Theorem law=named(s,hitName,pair(n,family),pair(t,pair(d,masks)));
  Theorem possible=apply(logic_from_truth(k,law),bool_implications_conjoin(closure,bool_implications_conjoin(member,bool_implications_conjoin(direction,covered))));
  Symbol mask=fol_witness(get_thm(possible)->y,true);Theorem selected=fol_exists_eliminate(possible);
  previous=apply(fol_all_eliminate(predecessors,mask),logic_and_left(selected));
  member=logic_and_right(selected);next=term(flip,t,pair(d,mask));
 }
 Theorem parts=fol_rewrite(closure,opened(closed,n,family));
 Theorem inSpace=apply(apply(logic_from_truth(k,proof_equation(set_subset_eliminate(next,family,unary(space,n)))),logic_and_left(parts)),member);
 previous=fol_align_conclusion(previous,term(codeGood,X,next));
 previous=apply(fol_rewrite(previous,opened(codeGood,X,next)),bool_implications_conjoin(logic_weaken(k,valid),inSpace));
 previous=fol_rewrite(previous,opened(rawGood,diagram,next));
 Theorem extension=apply(fol_all_eliminate(logic_and_right(previous),family),bool_implications_conjoin(closure,member));
 Theorem all=fol_all_intro(rawBody.y,logic_curry(extension));
 trace=fol_align_conclusion(trace,rawBody.x);
 Theorem result=fol_rewrite_reverse(bool_implications_conjoin(trace,all),rawDef);
 result=fol_rewrite_reverse(logic_curry(result),publicDef);
 fol_operators_end(folds,sizeof(ops)/sizeof(*ops));return fol_align_conclusion(result,statement.y);
}

typedef struct {
 DefinitionState*s;unsigned d;Symbol good,codeGood,model,code,word,length,ticks,moves,
  dir,cover,count,pred,condition,allPred,len,space,ring,normal,range,selection,selections,flip;
 Symbol q,h,n,mask,selected,flipped;
 Theorem sourceShape,sourceSelf,maskValid,flipAtLength,flipEquality;
} Sufficient;
static Theorem direction_member(Sufficient*c){
 Theorem t=four_color_nonzero_membership(c->s,c->dir),rows[3];
 for(unsigned i=1;i<4;++i)rows[i-1]=four_color_digit_equal(c->s,c->d,i);
 t=chain(t,proof_congruence(boolean.Or,rows[0],proof_congruence(boolean.Or,rows[1],rows[2])));
 return proof_symm(chain(t,bool_evaluate(get_thm(t)->f)));
}
static Theorem sufficient_cases(Sufficient*c,Theorem alternatives,unsigned remaining){
 DefinitionState*s=c->s;Symbol g=get_thm(alternatives)->x,target=term(c->codeGood,c->code,c->flipped);
 if(!remaining)return logic_contradiction(alternatives,logic_from_truth(g,proof_symm(bool_evaluate(unary(boolean.Not,boolean.False)))),target);
 unsigned palettes[6],j=0;for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b)palettes[j++]=(a<<2)|(b<<4)|((6-a-b)<<6);
 unsigned p=palettes[remaining-1];ThmBody dis=view(get_thm(alternatives)->y,boolean.Or);
 Symbol h=both(g,dis.x),action=term(define_color_mask_action(s,c->d,p),c->word,c->mask);
 Theorem previous=logic_and_right(logic_and_right(logic_assume(h)));
 previous=fol_align_conclusion(previous,term(c->codeGood,c->code,action));
 Theorem facts=bool_implications_conjoin(logic_weaken(h,c->sourceSelf),
  bool_implications_conjoin(logic_weaken(h,c->maskValid),logic_weaken(h,c->flipAtLength)));
 Theorem actionEq=use(proof_equation(proof_template_instantiate(four_color_mask_trace(s,c->d,p),c->word,c->mask)),facts);
 previous=fol_eq_rewrite_bounded(previous,fol_object_congruence(actionEq,term(c->codeGood,ctx_lift(c->code),context.Bvar0)),NULL);
 Symbol palette=define_four_color_palette(s,p);
 Theorem law=named(s,"diagram-code-palette-good",c->code,pair(c->flipped,palette));
 previous=use(law,bool_implications_conjoin(logic_from_truth(h,four_color_palette_valid(s,p)),previous));
 previous=fol_align_conclusion(previous,target);
 Theorem rest=sufficient_cases(c,logic_and_right(logic_assume(both(g,dis.y))),remaining-1);
 return logic_or_cases(alternatives,previous,rest);
}
static Theorem sufficient_masks(Sufficient*c,Symbol all,Theorem predecessors){
 DefinitionState*s=c->s;Symbol selected=fol_witness(all,false),h=both(c->h,set_in(selected,c->selections));
 Theorem member=logic_and_right(logic_assume(h)),d=opened(require_color_move_selections(s),c->moves,c->moves);
 ThmBody image=view(get_thm(d)->f,sets.Image);
 member=fol_rewrite(member,proof_congruence(sets.In,proof_refl(selected),d));
 Theorem exists=fol_rewrite(member,set_image_membership(selected,image.x,image.y));
 Symbol move=fol_witness(get_thm(exists)->y,true);Theorem witness=fol_exists_eliminate(exists),chosen=logic_and_right(witness);
 c->mask=p0(move);c->selected=unary(c->selection,c->mask);c->flipped=term(c->flip,c->word,pair(c->dir,c->selected));
 chosen=fol_align_conclusion(chosen,eq_value(selected,c->selected));
 Symbol index;Theorem origin=list_range_witness(s,c->moves,move,logic_and_left(witness),&index);
 Theorem row=apply(fol_all_eliminate(logic_weaken(h,predecessors),index),logic_and_left(origin));
 row=fol_eq_rewrite_bounded(row,fol_object_congruence(logic_eq_symmetry(logic_and_right(origin)),
  term(c->condition,ctx_lift(pair(c->model,c->word)),context.Bvar0)),NULL);
 row=fol_rewrite(row,opened(c->condition,pair(c->model,c->word),move));
 c->maskValid=logic_and_left(row);Theorem alternatives=logic_and_right(row);
 Symbol flipped=term(c->flip,c->word,pair(c->dir,selected));
 Theorem publicDef=opened(c->codeGood,c->code,flipped);ThmBody publicBody=view(get_thm(publicDef)->f,boolean.Impl);
 Symbol k=both(h,publicBody.x);Theorem flipMember=logic_and_right(logic_and_right(logic_assume(k)));
 c->flipEquality=fol_object_congruence(logic_weaken(k,chosen),term(c->flip,ctx_lift(c->word),pair(c->dir,context.Bvar0)));
 flipMember=fol_eq_rewrite_bounded(flipMember,fol_object_congruence(c->flipEquality,set_in(context.Bvar0,ctx_lift(unary(c->space,c->n)))),NULL);
 Theorem flipShape=use(named(s,"trace-space-shape",c->flipped,c->n),flipMember);
 Theorem sourceSize=logic_and_left(logic_and_right(logic_weaken(k,c->sourceShape))),flipSize=logic_and_left(logic_and_right(flipShape));
 Theorem sizes=qchain(flipSize,logic_eq_symmetry(sourceSize));
 c->flipAtLength=four_color_trace_space_self(s,c->flipped,c->n,flipMember);
 c->flipAtLength=fol_eq_rewrite_bounded(c->flipAtLength,fol_object_congruence(sizes,
  set_in(ctx_lift(c->flipped),unary(c->space,context.Bvar0))),NULL);
 Theorem previous=sufficient_cases(c,logic_weaken(k,alternatives),6);
 previous=fol_eq_rewrite_bounded(previous,fol_object_congruence(logic_eq_symmetry(c->flipEquality),term(c->codeGood,ctx_lift(c->code),context.Bvar0)),NULL);
 previous=apply(fol_rewrite(previous,publicDef),logic_and_right(logic_assume(k)));
 previous=fol_rewrite_reverse(logic_curry(previous),publicDef);
 return fol_all_intro(all,logic_curry(previous));
}
static Theorem sufficient_build(void*data){
 Sufficient*c=data;DefinitionState*s=c->s;Symbol claim=define_color_sufficient_claim(s,c->d,c->good);
 c->q=view(claim,boolean.Impl).x;Theorem publicDef=opened(c->codeGood,c->code,c->word);
 ThmBody publicBody=view(get_thm(publicDef)->f,boolean.Impl);c->h=both(c->q,publicBody.x);
 c->n=unary(c->len,unary(c->ring,c->code));
 Theorem source=logic_and_right(logic_and_right(logic_assume(c->h)));
 c->sourceShape=use(named(s,"trace-space-shape",c->word,c->n),source);
 c->sourceSelf=four_color_trace_space_self(s,c->word,c->n,source);
 Theorem normal=use(list_truth(s,"to-list-identity",c->word,Y),logic_and_left(c->sourceShape));
 Theorem parts=logic_extract(c->h,c->q),cover=logic_and_left(parts),rest=logic_and_right(parts),count=logic_and_left(rest),pred=logic_and_right(rest);
 count=fol_rewrite(count,opened(c->count,c->word,pair(c->length,c->ticks)));
 if(c->d>=2){
  Theorem digit=arithmetic_successor_one(s);
  if(c->d==3)digit=proof_diagonal_congruence(require_successor(s),digit);
  count=fol_rewrite(count,proof_congruence(require_color_counted_trace(s),proof_refl(c->word),
   proof_congruence(boolean.Pair,digit,proof_refl(pair(boolean.False,pair(c->length,c->ticks))))));
 }
 count=fol_rewrite(count,opened(require_color_counted_trace(s),c->word,pair(c->dir,pair(boolean.False,pair(c->length,c->ticks)))));
 Theorem amount=logic_and_left(logic_and_right(logic_and_right(count)));
 Theorem normalized=fol_object_congruence(normal,unary(require_nat_cardinality(s),active_set(s,context.Bvar0,ctx_lift(c->dir))));
 amount=qchain(logic_eq_symmetry(normalized),amount);
 Theorem active=use(named(s,"trace-active-views",c->word,c->dir),bool_implications_conjoin(c->sourceSelf,logic_from_truth(c->h,direction_member(c))));
 amount=qchain(fol_object_congruence(logic_and_left(active),unary(require_nat_cardinality(s),context.Bvar0)),amount);
 cover=fol_rewrite(cover,opened(c->cover,c->ticks,c->moves));
 cover=fol_eq_rewrite_bounded(cover,fol_object_congruence(logic_eq_symmetry(amount),term(require_matching_cover(s),context.Bvar0,ctx_lift(c->selections))),NULL);
 Theorem predEq=proof_equation(proof_template_instantiate(four_color_predecessors_semantic(s,c->d,c->good),pair(c->model,c->word),c->moves));
 pred=fol_rewrite(pred,predEq);pred=fol_rewrite(pred,opened(c->allPred,pair(c->model,c->word),c->moves));
 Theorem rule=named(s,"diagram-code-cover-good",c->code,pair(c->word,pair(c->dir,c->selections)));
 ThmBody antecedent=view(view(get_thm(rule)->f,boolean.Impl).x,boolean.And);
 Symbol all=view(antecedent.y,boolean.And).y;
 Theorem predecessors=sufficient_masks(c,all,pred);
 Theorem good=use(rule,bool_implications_conjoin(logic_from_truth(c->h,direction_member(c)),bool_implications_conjoin(cover,predecessors)));
 good=apply(fol_rewrite(good,publicDef),logic_and_right(logic_assume(c->h)));
 good=fol_rewrite_reverse(logic_curry(good),publicDef);
 return proof_equation(fol_align_conclusion(good,view(claim,boolean.Impl).y));
}
Theorem four_color_sufficient(DefinitionState*s,unsigned d,Symbol good){
 Symbol rest=p1(X),counts=p1(rest),tail=p1(counts);
 Sufficient c={.s=s,.d=d,.good=good,.codeGood=require_diagram_code_good(s),.model=p0(X),.code=p0(p0(X)),
  .word=p0(rest),.length=p0(counts),.ticks=p0(tail),.moves=p1(tail),.dir=four_color_digit(s,d),
  .cover=require_color_semantic_move_cover(s),.count=require_color_parameterized_count(s,d,0),
  .pred=define_color_move_predecessors(s,d,good),.condition=define_color_move_condition(s,d,good),
  .allPred=define_color_all_predecessors(s,d,good),.len=require_list_length(s),.space=require_trace_space(s),
  .ring=require_diagram_code_ring(s),.normal=require_to_list(s),.range=require_function_image(s),
  .selection=require_color_mask_selection(s),.flip=require_trace_flip(s)};
 c.selections=unary(require_color_move_selections(s),c.moves);
 (void)named(s,"diagram-code-cover-good",X,Y);(void)named(s,"diagram-code-palette-good",X,Y);
 (void)named(s,"trace-space-shape",X,Y);(void)named(s,"trace-active-views",X,Y);
 (void)four_color_predecessors_semantic(s,d,good);(void)list_truth(s,"to-list-identity",X,Y);
 for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b)(void)four_color_mask_trace(s,d,(a<<2)|(b<<4)|((6-a-b)<<6));
 FolOperator ops[]={{c.codeGood,0,2},{c.len,0,1},{c.space,0,1},{c.ring,0,1},{c.normal,0,1},{c.range,0,1},
  {c.pred,0,2},{c.condition,0,2},{c.allPred,0,2},{c.flip,0,2},{c.selection,0,1},{require_color_move_selections(s),0,1},
  {require_trace_active(s),0,2},{require_nat_cardinality(s),0,1},{require_trace_palette(s),0,2},{require_diagram_good_at_trace(s),0,2},
  {require_diagram_code_valid(s),0,1},{require_to_trace(s),0,1},{require_is_list(s),0,1},{require_graph_apply(s),0,2},
  {c.dir,0,0},{require_nonzero_colors(s),0,0},{require_select(s),2,2},{require_matching_cover(s),0,2}};
 FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
 char key[128];snprintf(key,sizeof(key),"four-color.sufficient.%u.%zu.v1",d,(size_t)good);
 Theorem t=lemma_require(key,(ThmBody){boolean.True,define_color_sufficient_claim(s,d,good),X,Y},sufficient_build,&c);
 fol_operators_end(folds,sizeof(ops)/sizeof(*ops));return t;
}
Theorem four_color_sufficient_tables(DefinitionState*s){
 Symbol good=term(require_diagram_code_good(s),p0(X),p0(Y));Theorem result=proof_refl(boolean.True);
 for(unsigned d=1;d<4;++d)result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,result),logic_from_truth(boolean.True,four_color_sufficient(s,d,good))));
 return result;
}
typedef struct{DefinitionState*s;unsigned d;Symbol good;ThmBody expected;} SufficientNative;
static Theorem sufficient_native_build(void*data){
 SufficientNative*c=data;Theorem law=proof_equation(four_color_sufficient(c->s,c->d,c->good));ThmBody body=view(get_thm(law)->f,boolean.Impl);
 law=proof_as_application(law,boolean.Impl,body.x,body.y);
 Theorem t=proof_equation(meet_from_implication(law));
 t=chain(t,proof_equation(proof_instantiate(boolean.commutative,body.x,body.y)));
 Symbol rhs=term(c->expected.f,c->expected.x,c->expected.y);
 t=chain(fol_equal(c->expected.out,get_thm(t)->out),t);t=chain(t,fol_equal(get_thm(t)->f,rhs));
 return proof_as_application(t,c->expected.f,c->expected.x,c->expected.y);
}
Theorem four_color_sufficient_native(DefinitionState*s,unsigned d,Symbol good,ThmBody expected){
 char key[128];snprintf(key,sizeof(key),"four-color.sufficient-native.%u.%zu.v1",d,(size_t)good);
 SufficientNative c={s,d,good,expected};return lemma_require(key,expected,sufficient_native_build,&c);
}
