#include <string.h>
#include "structural-laws.h"
#include "order-internal.h"
#include "internal.h"
#include "definitions/four-color/ordered-trees.h"
#include "definitions/four-color/structure.h"
#include "prover/sets/theorems.h"
#include "prover/core/lemma-store.h"

bool four_color_order_law_available(const char *name){
 return !strcmp(name,"name-order-irreflexive")||!strcmp(name,"summary-order-2-strict")||!strcmp(name,"bit-order-irreflexive")||!strcmp(name,"summary-order-0-strict")||!strcmp(name,"summary-order-1-strict");
}
/* A two-argument recipe: lt(a,b) = natural(b) && in(a,b). It is not
 * membership in two clamped arguments: invalid a must not become zero. */
static Theorem membership_view_derive(Symbol less,Symbol a,Symbol b,Symbol unused){
 (void)unused;ScratchMark mark=theory_scratch_mark();
 Theorem out=opened(less,a,b);
 // Read the normalizer from the generic definition, not its instance:
 // toNat(X,X) may already be the bare toNat symbol. Inspecting that symbol's
 // definition would mistake Ite for the normalizer in a warm combined build.
 ThmBody pattern=view(less,sets.In);
 ThmBody normal=*get_thm(theory_node(pattern.y).definition);
 theory_require(normal.x==Y&&normal.y==Y,"natural order normalizer pattern");
 Theorem n=opened(normal.f,b,b);ThmBody select=view(get_thm(n)->f,conditional.Ite);
 ThmBody branches=view(select.y,boolean.Pair);
 theory_require(branches.x==b&&branches.y==boolean.False,"natural order normalizer");
 out=proof_trans(out,proof_congruence(sets.In,proof_refl(a),n));
 out=proof_trans(out,fol_ite_argument(sets.In,select.x,b,boolean.False,a,true));
 out=proof_trans(out,ite_rewrite(proof_refl(select.x),proof_refl(set_in(a,b)),set_empty(a)));
 out=proof_trans(out,ite_boolean_and(select.x,set_in(a,b)));
 out=proof_trans(out,proof_congruence(boolean.And,proof_symm(logic_proposition(select.x)),proof_refl(set_in(a,b))));
 return theory_scratch_return(mark,out);
}
static Theorem membership_view(Symbol less,Symbol a,Symbol b){
 ProofRecipe recipe={.name="natural structural order as guarded membership.v1",.arity=2,.equation=true,
  .parameter=less,.derive_for=membership_view_derive};
 return proof_recipe_apply(&recipe,a,b,Y);
}
static Theorem no_self_member(DefinitionState*s,Symbol a){
 const DefinitionChallenge *c=set_theory_challenge("membership-irreflexive");
 Theorem proof=require_set_theory_theorem(s,c);Symbol statement=definition_require(s,&c->recipe);
 proof=proof_trans(proof_equation(proof),opened(statement,X,Y));
 return proof_equation(proof_template_instantiate(proof,a,Y));
}
static Theorem natural_irreflexive(DefinitionState*s,Symbol less,Symbol a){
 Symbol guard=term(less,a,a);
 Theorem positive=logic_and_right(logic_rewrite(logic_assume(guard),membership_view(less,a,a)));
 Theorem negative=logic_from_truth(guard,no_self_member(s,a));
 return proof_equation(logic_refute(positive,negative));
}
static Theorem natural_transitive(DefinitionState*s,Symbol less,Symbol a,Symbol b,Symbol c){
 Symbol ab=term(less,a,b),bc=term(less,b,c),guard=both(ab,bc);
 Theorem abt=logic_rewrite(logic_and_left(logic_assume(guard)),membership_view(less,a,b));
 Theorem bct=logic_rewrite(logic_and_right(logic_assume(guard)),membership_view(less,b,c));
 Theorem natural=logic_and_left(bct);
 Theorem ordinal=logic_and_left(logic_rewrite(natural,opened(require_natural(s),c,c)));
 Theorem transitive=logic_and_left(logic_rewrite(ordinal,opened(require_ordinal(s),c,c)));
 Symbol trans=definition_symbol(s,"set.IsTransitiveSet");
 transitive=logic_rewrite(transitive,opened(trans,c,c));
 Theorem member=set_theory_transitive_member(c,b,a,transitive,logic_and_right(bct),logic_and_right(abt));
 return logic_rewrite_reverse(bool_implications_conjoin(natural,member),membership_view(less,a,c));
}
/* Retain the mathematical rules, not their witness-specific applications.
 * A single packed triple avoids nested universal blocks or a third free slot. */
typedef struct {DefinitionState*s;Symbol less;bool transitive;} NaturalRule;
static Theorem build_natural_rule(void *data){
 NaturalRule*r=data;
 if(!r->transitive)return natural_irreflexive(r->s,r->less,X);
 Symbol a=unary(boolean.P0,X),tail=unary(boolean.P1,X),b=unary(boolean.P0,tail),c=unary(boolean.P1,tail);
 return proof_equation(natural_transitive(r->s,r->less,a,b,c));
}
Theorem four_color_natural_order_rule(DefinitionState*s,Symbol less,Symbol argument,bool transitive){
 Symbol formula;
 if(transitive){
  Symbol a=unary(boolean.P0,X),tail=unary(boolean.P1,X),b=unary(boolean.P0,tail),c=unary(boolean.P1,tail);
  formula=term(boolean.Impl,both(term(less,a,b),term(less,b,c)),term(less,a,c));
 }else formula=unary(boolean.Not,term(less,X,X));
 NaturalRule request={s,less,transitive};
 const char *key=transitive?"lemma.fourcolor.order.natural-transitive.v1":"lemma.fourcolor.order.natural-irreflexive.v1";
 Theorem law=lemma_require(key,(ThmBody){boolean.True,formula,X,Y},build_natural_rule,&request);
 return proof_equation(proof_template_instantiate(law,argument,Y));
}
static Symbol triple(Symbol a,Symbol b,Symbol c){return term(boolean.Pair,a,term(boolean.Pair,b,c));}
/* The lexicographic calculation has four fixed branches. The two supplied
 * transitivity theorems concern the actual component comparisons. Equal-head
 * branches transport through the comparator, never through its definition.
 * No totality or pair-eta assumption is used. */
static Theorem relation_argument(Symbol relation,Theorem equality,Symbol fixed,bool second){
 Symbol free=ctx_lift(fixed);
 Symbol body=term(relation,second?free:context.Bvar0,second?context.Bvar0:free);
 return fol_object_congruence(equality,body);
}
static Theorem lex_transitive_under(Symbol first,Symbol second,Symbol a,Symbol b,Symbol c,
                              Theorem first_trans,Theorem second_trans,Symbol ambient,bool scoped){
 Symbol a0=unary(boolean.P0,a),a1=unary(boolean.P1,a),
  b0=unary(boolean.P0,b),b1=unary(boolean.P1,b),c0=unary(boolean.P0,c),c1=unary(boolean.P1,c);
 Symbol p=term(first,a0,b0),q=term(first,b0,c0),r=term(first,a0,c0),
  u=term(second,a1,b1),v=term(second,b1,c1),w=term(second,a1,c1),
  e=term(equality_axioms.Eq,a0,b0),f=term(equality_axioms.Eq,b0,c0),h=term(equality_axioms.Eq,a0,c0);
 Symbol ab=term(boolean.Or,p,both(e,u)),bc=term(boolean.Or,q,both(f,v)),guard=both(ab,bc),tail=both(h,w);
 if(scoped)guard=both(ambient,guard);
 Theorem outer[2];
 for(unsigned i=0;i<2;++i){
  Symbol branch=both(guard,i?both(e,u):p);Theorem inner[2];
  for(unsigned j=0;j<2;++j){
   Symbol g=both(branch,j?both(f,v):q);Theorem result;
   if(!i&&!j){
    Theorem hypotheses=bool_implications_conjoin(logic_extract(g,p),logic_extract(g,q));
    result=scoped?logic_apply(logic_weaken(g,first_trans),hypotheses):
      bool_implication_transitive(hypotheses,proof_as_application(first_trans,boolean.Impl,both(p,q),r));
   }else if(!i){
    Theorem equality=relation_argument(first,logic_extract(g,f),a0,true);
    result=logic_eq_rewrite(logic_extract(g,p),equality);
   }else if(!j){
    Theorem equality=relation_argument(first,logic_eq_symmetry(logic_extract(g,e)),c0,false);
    result=logic_eq_rewrite(logic_extract(g,q),equality);
   }else{
    Theorem hypotheses=bool_implications_conjoin(logic_extract(g,u),logic_extract(g,v));
    result=scoped?logic_apply(logic_weaken(g,second_trans),hypotheses):
      bool_implication_transitive(hypotheses,proof_as_application(second_trans,boolean.Impl,both(u,v),w));
    Theorem equality=logic_eq_transitive(logic_extract(g,e),logic_extract(g,f));
    result=bool_implications_conjoin(equality,result);
   }
   inner[j]=logic_or_intro(result,i&&j?r:tail,i&&j);
  }
  Theorem choices=logic_extract(branch,bc);
  outer[i]=logic_or_cases(choices,inner[0],inner[1]);
 }
 Theorem result=logic_or_cases(logic_extract(guard,ab),outer[0],outer[1]);
 return scoped?logic_curry(result):result;
}
static Theorem lex_transitive(Symbol first,Symbol second,Symbol a,Symbol b,Symbol c,
                              Theorem first_trans,Theorem second_trans){
 return lex_transitive_under(first,second,a,b,c,first_trans,second_trans,0,false);
}
Theorem four_color_lex_transitive(Symbol first,Symbol second,Symbol a,Symbol b,Symbol c,
                                Theorem first_trans,Theorem second_trans){
 theory_require(get_thm(first_trans)->x==get_thm(second_trans)->x,"lexicographic transitivity common guard");
 return lex_transitive_under(first,second,a,b,c,first_trans,second_trans,get_thm(first_trans)->x,true);
}
static Theorem false_from_negative(Theorem negative){
 negative=proof_equation(negative);ThmBody neg=view(get_thm(negative)->f,boolean.Not);
 Theorem result=proof_equation(proof_instantiate(boolean.involution,neg.x,Y));
 result=proof_trans(result,proof_diagonal_congruence(boolean.Not,proof_symm(negative)));
 return proof_trans(result,bool_evaluate(unary(boolean.Not,boolean.True)));
}
static Theorem edge_irreflexive(DefinitionState*s,Symbol edge,Symbol less,Symbol a){
 Symbol a0=unary(boolean.P0,a),a1=unary(boolean.P1,a);
 Theorem zero0=false_from_negative(four_color_natural_order_rule(s,less,a0,false));
 Theorem zero1=false_from_negative(four_color_natural_order_rule(s,less,a1,false));
 Symbol eq=term(equality_axioms.Eq,a0,a0);
 Theorem tail=proof_congruence(boolean.And,proof_refl(eq),zero1);
 tail=proof_trans(tail,bool_and_false(eq));
 Theorem result=proof_trans(opened(edge,a,a),proof_congruence(boolean.Or,zero0,tail));
 result=proof_trans(result,bool_evaluate(term(boolean.Or,boolean.False,boolean.False)));
 result=proof_diagonal_congruence(boolean.Not,result);
 result=proof_trans(result,bool_evaluate(unary(boolean.Not,boolean.False)));
 return proof_symm(result);
}
static Theorem edge_transitive(DefinitionState*s,Symbol edge,Symbol less,Symbol a,Symbol b,Symbol c){
 Theorem first=four_color_natural_order_rule(s,less,triple(unary(boolean.P0,a),unary(boolean.P0,b),unary(boolean.P0,c)),true);
 Theorem second=four_color_natural_order_rule(s,less,triple(unary(boolean.P1,a),unary(boolean.P1,b),unary(boolean.P1,c)),true);
 Theorem result=lex_transitive(less,less,a,b,c,first,second);
 Theorem guard=proof_congruence(boolean.And,opened(edge,a,b),opened(edge,b,c));
 result=logic_change_guard(result,proof_symm(guard));
 return logic_rewrite_reverse(result,opened(edge,a,c));
}
/* Auxiliary operations are ordinary shared terms, not opaque symbols. They
 * expose the two lexicographic levels already present in nameKeyLess. */
static Symbol tag_order(void){return both(eq_value(X,boolean.False),eq_value(Y,boolean.True));}
static Symbol lex_operation(Symbol first,Symbol second){
 Symbol a0=unary(boolean.P0,X),b0=unary(boolean.P0,Y),a1=unary(boolean.P1,X),b1=unary(boolean.P1,Y);
 return term(boolean.Or,term(first,a0,b0),both(eq_value(a0,b0),term(second,a1,b1)));
}
static Theorem tag_irreflexive_derive(Symbol tag,Symbol a,Symbol unused,Symbol unused2){
 (void)unused;(void)unused2;ScratchMark mark=theory_scratch_mark();
 Symbol guard=term(tag,a,a);
 Theorem parts=logic_rewrite(logic_assume(guard),opened(tag,a,a));
 Theorem false_true=logic_eq_transitive(logic_eq_symmetry(logic_and_left(parts)),logic_and_right(parts));
 Theorem implies=bool_implication_transitive(logic_eq_symmetry(false_true),eq_implies(boolean.True,boolean.False));
 Theorem truth=logic_from_truth(guard,proof_refl(boolean.True));
 Theorem contradiction=logic_apply(implies,truth);
 contradiction=logic_rewrite(contradiction,proof_symm(bool_evaluate(unary(boolean.Not,boolean.True))));
 return theory_scratch_return(mark,proof_equation(logic_refute(truth,contradiction)));
}
static Theorem tag_irreflexive(Symbol tag,Symbol a){
 ProofRecipe r={.name="zero-one strict tag irreflexive.v1",.arity=1,.equation=true,.parameter=tag,.derive_for=tag_irreflexive_derive};
 return proof_recipe_apply(&r,a,Y,Y);
}
static Theorem tag_transitive(Symbol tag,Symbol a,Symbol b,Symbol c){
 Symbol guard=both(term(tag,a,b),term(tag,b,c));
 Theorem ab=logic_rewrite(logic_and_left(logic_assume(guard)),opened(tag,a,b));
 Theorem bc=logic_rewrite(logic_and_right(logic_assume(guard)),opened(tag,b,c));
 Theorem diagonal=bool_implications_conjoin(logic_and_left(bc),logic_and_right(ab));
 diagonal=logic_rewrite_reverse(diagonal,opened(tag,b,b));
 Theorem denied=logic_from_truth(guard,tag_irreflexive(tag,b));
 return proof_equation(logic_contradiction(diagonal,denied,term(tag,a,c)));
}
static Theorem lex_diagonal(Symbol first,Symbol second,Symbol a,Theorem no_first,Theorem no_second){
 Symbol head=unary(boolean.P0,a),eq=eq_value(head,head);
 Theorem f=false_from_negative(no_first),g=false_from_negative(no_second);
 theory_require(get_thm(f)->out==term(first,head,head)&&get_thm(g)->out==term(second,unary(boolean.P1,a),unary(boolean.P1,a)),"lexicographic diagonal premises");
 Theorem tail=proof_congruence(boolean.And,proof_refl(eq),g);
 tail=proof_trans(tail,bool_and_false(eq));
 Theorem result=proof_congruence(boolean.Or,f,tail);
 return proof_trans(result,bool_evaluate(term(boolean.Or,boolean.False,boolean.False)));
}
static Theorem name_view(Symbol name,Symbol tag,Symbol pairs,Symbol a,Symbol b){
 Symbol a0=unary(boolean.P0,a),b0=unary(boolean.P0,b),a1=unary(boolean.P1,a),b1=unary(boolean.P1,b);
 Theorem components=proof_congruence(boolean.Or,opened(tag,a0,b0),
   proof_congruence(boolean.And,proof_refl(eq_value(a0,b0)),opened(pairs,a1,b1)));
 Theorem out=opened(name,a,b);
 return proof_trans(proof_trans(out,fol_equal(get_thm(out)->f,get_thm(components)->f)),proof_symm(components));
}
static Theorem bit_pair_irreflexive(DefinitionState*s,Symbol bits,Symbol pairs,Symbol a){
 Theorem first=four_color_bit_irreflexive(s,unary(boolean.P0,a)),second=four_color_bit_irreflexive(s,unary(boolean.P1,a));
 Theorem result=proof_trans(opened(pairs,a,a),lex_diagonal(bits,bits,a,first,second));
 result=proof_diagonal_congruence(boolean.Not,result);
 return proof_symm(proof_trans(result,bool_evaluate(unary(boolean.Not,boolean.False))));
}
static Theorem name_irreflexive(DefinitionState*s,Symbol name,Symbol bits,Symbol tag,Symbol pairs,Symbol a){
 Theorem first=tag_irreflexive(tag,unary(boolean.P0,a));
 Theorem second=bit_pair_irreflexive(s,bits,pairs,unary(boolean.P1,a));
 Theorem result=proof_trans(name_view(name,tag,pairs,a,a),lex_diagonal(tag,pairs,a,first,second));
 result=proof_diagonal_congruence(boolean.Not,result);
 return proof_symm(proof_trans(result,bool_evaluate(unary(boolean.Not,boolean.False))));
}
typedef struct {DefinitionState*s;Symbol name,bits,tag,pairs;} NameRule;
static Theorem build_name_irreflexive(void*data){
 NameRule*r=data;return name_irreflexive(r->s,r->name,r->bits,r->tag,r->pairs,X);
}
static Theorem name_irreflexive_rule(DefinitionState*s,Symbol name,Symbol bits,Symbol tag,Symbol pairs,Symbol a){
 NameRule request={s,name,bits,tag,pairs};Symbol formula=unary(boolean.Not,term(name,X,X));
 Theorem rule=lemma_require("lemma.fourcolor.order.name-irreflexive.v1",(ThmBody){boolean.True,formula,X,Y},build_name_irreflexive,&request);
 return proof_equation(proof_template_instantiate(rule,a,Y));
}
static Theorem bit_transitive(Theorem law,Symbol bits,Symbol a,Symbol b,Symbol c){
 Theorem result=proof_equation_symm(proof_template_instantiate(law,triple(a,b,c),Y));
 Symbol formula=term(boolean.Impl,both(term(bits,a,b),term(bits,b,c)),term(bits,a,c));
 ThmBody h=*get_thm(result);
 theory_require(h.out==boolean.True&&h.f==formula&&h.x==X&&h.y==Y,"bit transitivity premise");return result;
}
static Theorem bit_pair_transitive(Symbol bits,Symbol pairs,Symbol a,Symbol b,Symbol c,Theorem law){
 Theorem first=bit_transitive(law,bits,unary(boolean.P0,a),unary(boolean.P0,b),unary(boolean.P0,c));
 Theorem second=bit_transitive(law,bits,unary(boolean.P1,a),unary(boolean.P1,b),unary(boolean.P1,c));
 Theorem result=lex_transitive(bits,bits,a,b,c,first,second);
 Theorem guard=proof_congruence(boolean.And,opened(pairs,a,b),opened(pairs,b,c));
 result=logic_change_guard(result,proof_symm(guard));
 return proof_equation(logic_rewrite_reverse(result,opened(pairs,a,c)));
}
static Theorem name_transitive(Symbol name,Symbol bits,Symbol tag,Symbol pairs,Symbol a,Symbol b,Symbol c,Theorem law){
 Theorem first=tag_transitive(tag,unary(boolean.P0,a),unary(boolean.P0,b),unary(boolean.P0,c));
 Theorem second=bit_pair_transitive(bits,pairs,unary(boolean.P1,a),unary(boolean.P1,b),unary(boolean.P1,c),law);
 Theorem result=lex_transitive(tag,pairs,a,b,c,first,second);
 Theorem guard=proof_congruence(boolean.And,name_view(name,tag,pairs,a,b),name_view(name,tag,pairs,b,c));
 result=logic_change_guard(result,proof_symm(guard));
 return proof_equation(logic_rewrite_reverse(result,name_view(name,tag,pairs,a,c)));
}
/* Strict-order contracts concern rounded comparisons. Rounding a proved
 * Boolean implication preserves it; this needs no premature theorem that a
 * recursive comparator already returns a proposition. */
static Theorem round_formula(Symbol formula){
 Theorem d=theory_node(formula).definition;
 if(d){
  ThmBody h=*get_thm(d);
  if(h.f==boolean.Not||h.f==boolean.And||h.f==boolean.Or||h.f==boolean.Impl){
   Theorem out=ite_round_boolean(h.f,h.x,h.y);
   Theorem a=round_formula(h.x),b=h.x==h.y?a:round_formula(h.y);
   return proof_trans(out,proof_congruence(h.f,a,b));
  }
 }
 return logic_proposition_available(formula)?proof_symm(logic_proposition(formula)):proof_refl(ite_round(formula));
}
static Theorem rounded_truth(Theorem truth){
 truth=proof_equation(truth);Symbol formula=get_thm(truth)->f;
 Theorem rounded=proof_symm(logic_round_result(proof_symm(truth)));
 return proof_trans(rounded,round_formula(formula));
}
Theorem four_color_order_law(DefinitionState*s,const char*name,Symbol lhs,Symbol rhs,Theorem premise){
 ScratchMark mark=theory_scratch_mark();
 theory_require(four_color_order_law_available(name),"supported strict-order certificate");
 if(!strcmp(name,"bit-order-irreflexive")){
  Theorem result=proof_symm(four_color_bit_irreflexive(s,X));
  ThmBody h=*get_thm(result);theory_require(h.out==lhs&&h.f==rhs,"bit irreflexivity endpoints");
  return theory_scratch_return(mark,result);
 }
 bool names=!strcmp(name,"summary-order-2-strict")||!strcmp(name,"name-order-irreflexive");
 Symbol bits=0,tag=0,pairs=0,nameop=0;FolFold name_scopes[4];
 if(names){
  bits=four_color_ordered_require(s,OT_BIT_LESS);tag=tag_order();pairs=lex_operation(bits,bits);
  nameop=four_color_ordered_require(s,OT_NAME_LESS);
  (void)four_color_bit_irreflexive(s,X);
  FolOperator ops[]={{bits,0,2},{tag,0,2},{pairs,0,2},{nameop,0,2}};
  fol_operators_begin(name_scopes,4,ops);
  if(!strcmp(name,"name-order-irreflexive")){
   Theorem result=proof_symm(name_irreflexive_rule(s,nameop,bits,tag,pairs,X));
   fol_operators_end(name_scopes,4);
   ThmBody h=*get_thm(result);theory_require(h.out==lhs&&h.f==rhs,"name irreflexivity endpoints");
   return theory_scratch_return(mark,result);
  }
 }
 /* Load set-theoretic prerequisites before installing local folds. */
 (void)no_self_member(s,X);
 Symbol less=four_color_structure_require(s,SC_LT),strict=four_color_summary_require(s,GS_STRICT_ORDER);
 bool edge=!strcmp(name,"summary-order-1-strict");
 Symbol relation=names?nameop:edge?four_color_ordered_require(s,OT_EDGE_LESS):less;
 Symbol nat=require_natural(s),ordinal=require_ordinal(s),norm=require_to_nat(s);
 FolOperator ops[]={{nat,0,1},{ordinal,0,1},{norm,0,1},{less,0,2},{relation,0,2}};FolFold scopes[5];
 unsigned count=edge?5:4;fol_operators_begin(scopes,count,ops);
 ThmBody call=view(lhs,strict);Theorem def=opened(strict,call.x,call.x);
 ThmBody requirements=view(get_thm(def)->f,boolean.And);
 Symbol w=fol_witness(requirements.x,false);
 Theorem irrefl=names?name_irreflexive_rule(s,nameop,bits,tag,pairs,w):edge?edge_irreflexive(s,relation,less,w):four_color_natural_order_rule(s,less,w,false);
 if(names)irrefl=rounded_truth(irrefl);
 Theorem first=fol_all_intro(requirements.x,logic_from_truth(boolean.True,irrefl));
 w=fol_witness(requirements.y,false);
 Symbol a=unary(boolean.P0,w),tail=unary(boolean.P1,w),b=unary(boolean.P0,tail),c=unary(boolean.P1,tail);
 Theorem transitive=names?name_transitive(nameop,bits,tag,pairs,a,b,c,premise):edge?proof_equation(edge_transitive(s,relation,less,a,b,c)):four_color_natural_order_rule(s,less,w,true);
 if(names)transitive=rounded_truth(transitive);
 Theorem second=fol_all_intro(requirements.y,logic_from_truth(boolean.True,transitive));
 Theorem truth=proof_equation(logic_close(bool_implications_conjoin(first,second)));
 Theorem result=proof_trans(def,proof_symm(truth));
 fol_operators_end(scopes,count);
 if(names)fol_operators_end(name_scopes,4);
 ThmBody h=*get_thm(result);theory_require(h.out==lhs&&h.f==rhs&&h.x==X&&h.y==Y,"strict-order exact endpoints");
 return theory_scratch_return(mark,result);
}
