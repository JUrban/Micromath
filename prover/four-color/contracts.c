#include "internal.h"
#include "definitions/four-color/contracts.h"
#include "definitions/lists.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite-rewrite.h"
#include <string.h>
#include "prover/sets/algebra.h"

Theorem four_color_contract_theorem(DefinitionState*s,const char*name,Symbol target) {
  if(!strcmp(name,"contract-kernel-disjoint-band")) {
    Symbol band=require_map_face_band(s),darts=require_map_darts(s),kernel=require_map_ring_kernel(s);
    FolFold a,b;fol_fold_begin(&a,band);fol_fold_begin(&b,darts);
    Symbol v=term(band,X,Y),d=unary(darts,X);
    Theorem result=proof_equation(set_disjoint_difference(v,d));
    result=proof_trans(result,fol_equal(get_thm(result)->f,term(sets.Disjoint,v,term(kernel,X,Y))));
    fol_fold_end(&b);fol_fold_end(&a);return result;
  }
  if(!strncmp(name,"contract-valid-",15)) {
    Symbol valid=require_map_valid_contract(s);
    Theorem p=fol_rewrite(logic_assume(valid),opened(valid,X,Y));
    unsigned field=!strcmp(name,"contract-valid-off-ring")?1:
      !strcmp(name,"contract-valid-sparse")?2:!strcmp(name,"contract-valid-size")?3:4;
    while(field--)p=logic_and_right(p);
    return !strcmp(name,"contract-valid-triad")?p:logic_and_left(p);
  }
  if(!strcmp(name,"contract-endpoints-empty")) {
    Theorem d=opened(require_map_contract_darts(s),X,boolean.False);
    d=proof_trans(d,four_color_recursion_at_empty(s,get_thm(d)->f));
    return eq_introduce(d);
  }
  if(!strcmp(name,"contract-size-empty")) {
    Theorem d=opened(require_contract_size(s),boolean.False,boolean.False);
    ThmBody parts=view(get_thm(d)->f,boolean.And);
    Theorem length=list_equation(s,"list-length-empty",X,Y);
    Theorem equal=proof_congruence(equality_axioms.Eq,length,proof_refl(boolean.False));
    equal=proof_trans(equal,proof_symm(proof_equation(eq_reflexive(boolean.False))));
    Theorem neg=proof_diagonal_congruence(boolean.Not,equal);
    d=proof_trans(d,proof_congruence(boolean.And,neg,proof_refl(parts.y)));
    d=proof_trans(d,boolean_equation(get_thm(d)->f,boolean.False,1,&parts.y));
    d=proof_diagonal_congruence(boolean.Not,d);
    d=proof_trans(d,boolean_equation(get_thm(d)->f,boolean.True,0,NULL));
    return proof_symm(d);
  }
  theory_require(!strcmp(name,"contract-coloring-face"),"unknown contract proof");
  Symbol col=require_map_contract_coloring(s);
  Theorem all=fol_rewrite(logic_assume(col),opened(col,X,Y));
  ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol witness=fol_witness(goal.y,false);
  Theorem value=fol_all_eliminate(all,witness);
  value=logic_curry(logic_and_left(logic_uncurry(value)));
  return fol_all_intro(goal.y,value);
}
