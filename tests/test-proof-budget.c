#include <stdio.h>
#include <string.h>
#include "prover/core/setup.h"
#include "prover/logic/bool.h"
#include "prover/logic/fol.h"
#include "prover/core/record.h"

int main(int argc,char **argv) {
  theory_require(argc==2,"budget test mode");
  theory_require(init(),"kernel initialization");axioms_init();
  Symbol f=term(boolean.And,X,unary(boolean.Not,Y));
  Symbol a=theory_opaque("budget-a"),b=theory_opaque("budget-b");
  TheoryBudget outer,inner;
  if(!strcmp(argv[1],"unrecorded-steps")) {
    theory_budget_begin(&outer,"unrecorded",f,a,1,0);return 2;
  }
  if(!strcmp(argv[1],"unfold-fail")) {
    theory_budget_begin(&outer,"missing fold trial",f,a,0,1);
    proof_expand_once(f,a,b);proof_expand_once(f,a,b);return 2;
  }
  if(!strcmp(argv[1],"lifo-fail")) {
    theory_budget_begin(&outer,"outer",f,a,0,1);
    theory_budget_begin(&inner,"inner",f,a,0,1);
    theory_budget_end(&outer);return 2;
  }
  theory_require(record_proof_begin(stdout),"record budget trial");
  if(!strcmp(argv[1],"fol")) {
    (void)fol_value(a,unary(boolean.Not,context.Bvar0));
    theory_require(record_proof_end(),"finish FOL trial");return 0;
  }
  if(!strcmp(argv[1],"step-fail")) {
    theory_budget_begin(&outer,"small step trial",f,a,1,0);
    Theorem slot=theory_scratch_reserve(1);
    theory_require(rule_refl(a,slot),"first call");
    theory_require(rule_refl(a,slot),"second call");return 2;
  }
  bool guarded=!strcmp(argv[1],"guarded");
  theory_require(guarded || !strcmp(argv[1],"plain"),"known budget mode");
  if(guarded)theory_budget_begin(&outer,"local expansion",f,a,10000,10000);
  Theorem first=proof_expand_once(f,a,b);
  uint64_t before=guarded?outer.steps:0;
  if(guarded)theory_budget_begin(&inner,"nested expansion",f,b,10000,10000);
  Theorem second=proof_expand_once(f,a,b);
  if(guarded) {
    theory_budget_end(&inner);
    theory_require(inner.unfolds>=1 && outer.unfolds>inner.unfolds,"inclusive expansion counts");
    theory_require(outer.steps==before+inner.steps,"inclusive kernel counts");
  }
  (void)proof_trans(first,proof_symm(second));
  if(guarded)theory_budget_end(&outer);
  theory_require(record_proof_end(),"finish budget trial");
  return 0;
}
