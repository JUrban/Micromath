#include <string.h>
#include "structural-laws.h"
#include "internal.h"
#include "definitions/four-color/ordered-trees.h"
#include "definitions/set-theory.h"
#include "definitions/four-color/bulk-tables.h"
#include "prover/logic/boolean-prover.h"

bool four_color_model_law_available(const char *name){
 return !strcmp(name,"summary-leaf-natural")||!strcmp(name,"summary-leaf-identity")||
  !strcmp(name,"summary-model-0-valid")||!strcmp(name,"summary-model-1-valid")||
  !strcmp(name,"summary-model-2-valid");
}
/* This proof uses only equality symmetry. In particular, the normalizer need
 * not have a valid output: its equality flag supplies exactly the hypothesis
 * needed to establish both endpoints. No arithmetic/order proof is involved. */
static Theorem leaf_faithful(DefinitionState*s,Symbol lhs,bool natural){
 Symbol faithful=four_color_summary_require(s,GS_FAITHFUL);
 ThmBody call=view(lhs,faithful);
 Symbol normal=require_to_nat(s);
 Symbol leafop=four_color_numeric_range_require(s,NR_LEAF);
 FolOperator ops[]={{normal,0,1},{leafop,0,1}};FolFold scopes[2];
 if(natural)fol_operators_begin(scopes,2,ops);
 Theorem def=opened(faithful,call.x,call.x);
 Symbol quantified=get_thm(def)->f,w=fol_witness(quantified,false);
 Theorem evaluated=fol_evaluate(w,fol_body(quantified,false));
 /* Evaluate with the leaf folded, then open only that leaf for matching.
  * Keep the normalizer opaque throughout. */
 if(natural)fol_operators_end(scopes+1,1);
 Theorem at;
 if(natural){
  Symbol normalized=unary(normal,w),forward=term(equality_axioms.Eq,w,normalized),
   reverse=term(equality_axioms.Eq,normalized,w);
  at=proof_equation(eq_symmetry(w,normalized));
  Symbol consequent=both(reverse,reverse);
  Theorem duplicate=boolean_equation(reverse,consequent,1,&reverse);
  at=proof_trans(at,proof_congruence(boolean.Impl,proof_refl(forward),duplicate));
 }else{
  Theorem truth=proof_equation(eq_reflexive(w));
  Theorem conjunction=proof_congruence(boolean.And,proof_symm(truth),proof_symm(truth));
  conjunction=proof_trans(conjunction,bool_evaluate(both(boolean.True,boolean.True)));
  at=proof_equation(logic_from_truth(boolean.True,proof_symm(conjunction)));
 }
 if(natural){
  ThmBody actual=view(get_thm(evaluated)->f,boolean.Impl),expected=view(get_thm(at)->f,boolean.Impl);
  Symbol normalized=unary(normal,w);
  Theorem rounding=eq_proposition(w,normalized);
  Theorem condition=fol_equal(actual.x,get_thm(rounding)->f);
  condition=proof_trans(condition,proof_symm(rounding));
  Theorem conclusion=fol_equal(actual.y,expected.y);
  Theorem conversion=proof_congruence(boolean.Impl,condition,conclusion);
  at=proof_trans(at,proof_symm(conversion));
 }else at=proof_trans(at,fol_equal(get_thm(at)->f,get_thm(evaluated)->f));
 /* all-introduction re-evaluates the body; restore its original view. */
 if(natural)fol_fold_begin(scopes+1,leafop);
 Theorem all=fol_all_intro(quantified,logic_from_truth(boolean.True,at));
 Theorem result=proof_trans(def,proof_symm(logic_close(all)));
 if(natural){fol_fold_end(scopes+1);fol_operators_end(scopes,1);}
 return result;
}
Theorem four_color_model_law(DefinitionState*s,const char*name,Symbol lhs,Symbol rhs,Theorem order,Theorem leaf){
 ScratchMark mark=theory_scratch_mark();
 theory_require(four_color_model_law_available(name),"summary model law kind");
 Theorem result;
 if(!strncmp(name,"summary-leaf-",13)){
  theory_require(!order&&!leaf,"leaf faithfulness has no experimental premises");
  result=leaf_faithful(s,lhs,!strcmp(name,"summary-leaf-natural"));
 }else{
  unsigned kind=(unsigned)(name[14]-'0');
  theory_require(kind<OK_KINDS,"summary model kind");
  Symbol model=four_color_summary_model(s,kind),valid=four_color_summary_require(s,GS_VALID),
   faithful=four_color_summary_require(s,GS_FAITHFUL),strict=four_color_summary_require(s,GS_STRICT_ORDER);
  ThmBody parts=view(model,boolean.Pair);
  Theorem a=proof_equation(leaf),b=proof_equation(order);
  ThmBody ah=*get_thm(a),bh=*get_thm(b);
  theory_require(ah.out==unary(faithful,parts.x)&&ah.f==boolean.True&&ah.x==X&&ah.y==Y,
   "summary leaf certificate endpoints");
  theory_require(bh.out==unary(strict,parts.y)&&bh.f==boolean.True&&bh.x==X&&bh.y==Y,
   "summary order certificate endpoints");
  result=opened(valid,model,model);
  Theorem conjunction=proof_congruence(boolean.And,a,b);
  result=proof_trans(result,fol_equal(get_thm(result)->f,get_thm(conjunction)->out));
  result=proof_trans(result,conjunction);
  result=proof_trans(result,bool_evaluate(both(boolean.True,boolean.True)));
 }
 result=proof_equation(result);ThmBody h=*get_thm(result);
 theory_require(h.out==lhs&&h.f==rhs&&h.x==X&&h.y==Y,"summary model exact endpoints");
 return theory_scratch_return(mark,result);
}
