#include "walkup-proof.h"
#include "definitions/auxiliary.h"
#include "definitions/four-color/embedding.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/lists/theorems.h"

Symbol four_color_node_link_body(DefinitionState *s,Symbol map){
  Symbol node=ctx_lift(unary(require_map_node(s),map)),b=context.Bvar0;
  Symbol at=require_graph_apply(s),x=unary(boolean.P0,b),y=unary(boolean.P1,b);
  return eq_value(term(at,node,x),y);
}

static Theorem chain(Theorem a,Theorem b){
  if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}

Theorem four_color_node_perimeter_cycle(DefinitionState *s){
  ScratchMark mark=theory_scratch_mark();
  Symbol length=require_list_length(s),list=require_to_list(s),per=require_map_node_perimeter(s);
  Symbol cycle=require_list_cycle(s),node=require_map_node(s),at=require_graph_apply(s),succ=require_natural_successor(s);
  Theorem lengthEq=list_equation(s,"list-length-normalized",Y,X);
  FolOperator ops[]={{length,0,1},{list,0,1},{per,0,2},{cycle,2,2},{node,0,1},{at,0,2},{succ,0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Theorem definition=opened(per,X,Y);
  ThmBody parts=view(get_thm(definition)->f,boolean.And),rest=view(parts.y,boolean.And);
  Symbol b=context.Bvar0,zero=boolean.False,word=ctx_lift(unary(list,Y));
  Symbol next=unary(succ,b),value=term(at,word,b),step=term(at,ctx_lift(unary(node,X)),value);
  Theorem insideLength=proof_diagonal_congruence(context.Lift,lengthEq);
  Theorem criterion=proof_congruence(equality_axioms.Eq,proof_refl(next),insideLength);
  Theorem conditionalIndex=proof_congruence(conditional.Ite,criterion,proof_refl(term(boolean.Pair,zero,next)));
  Theorem successor=proof_congruence(at,proof_refl(word),conditionalIndex);
  Theorem domain=proof_congruence(sets.In,proof_refl(b),insideLength);
  Theorem equation=proof_congruence(equality_axioms.Eq,proof_refl(step),successor);
  Theorem quantified=proof_congruence(quantifiers.AllImpl,domain,equation);
  Theorem point=opened(cycle,Y,four_color_node_link_body(s,X));
  Theorem same=chain(fol_equal(rest.y,get_thm(quantified)->out),quantified);
  same=chain(same,proof_symm(point));
  Theorem structured=proof_congruence(boolean.And,proof_refl(rest.x),same);
  structured=proof_congruence(boolean.And,proof_refl(parts.x),structured);
  Theorem result=eq_introduce(chain(definition,structured));
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
