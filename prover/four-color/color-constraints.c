#include "internal.h"
#include "definitions/four-color/color-constraints.h"
#include "definitions/four-color/decoded.h"
#include "definitions/functions.h"
#include "definitions/set-theory.h"
#include "definitions/lists.h"
#include <string.h>

Theorem four_color_constraint_theorem(DefinitionState*s,const char*name,Symbol target) {
  if(!strcmp(name,"diagram-candidate-contract")) {
    Symbol candidate=require_diagram_color_candidate(s);
    Theorem value=fol_rewrite(logic_assume(candidate),opened(candidate,X,Y));
    return logic_and_left(logic_and_right(value));
  }
  bool palette=!strcmp(name,"palette-normal-prefix");
  theory_require(palette||!strcmp(name,"graph-contract-edge"),"known coloring constraint theorem");
  Symbol op=palette?require_palette_normal(s):require_graph_contract_coloring(s);
  Symbol first=palette?unary(boolean.P0,X):X;
  Symbol second=palette?Y:unary(boolean.P0,Y);
  Symbol witness=palette?unary(boolean.P1,X):unary(boolean.P1,Y);
  // Prepare named mathematical operators before evaluating either binder.
  FolOperator operators[4]={{require_graph_apply(s),0,2},{require_to_four_color(s),0,1}};
  size_t count=2;
  if(palette){
    operators[count++]=(FolOperator){require_list_length(s),0,1};
    operators[count++]=(FolOperator){require_palette_prefix(s),0,2};
  }
  FolFold folds[4];fol_operators_begin(folds,count,operators);
  ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem hypothesis=logic_assume(goal.x);
  Theorem all=fol_rewrite(logic_and_left(hypothesis),opened(op,first,second));
  Theorem at=fol_all_eliminate(all,witness);
  // Match only the membership antecedent produced by allImpl elimination.
  ThmBody guarded=view(get_thm(proof_equation(at))->f,boolean.Impl),implication=view(guarded.y,boolean.Impl);
  Theorem premise=logic_and_right(hypothesis);
  ThmBody p=view(get_thm(proof_equation(premise))->f,boolean.Impl);
  premise=fol_rewrite(premise,fol_equal(p.y,implication.x));
  Theorem result=logic_apply(at,premise);
  fol_operators_end(folds,count);return result;
}
