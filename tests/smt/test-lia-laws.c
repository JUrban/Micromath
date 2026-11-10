#include "prover/arithmetic/linear.h"
#include "prover/core/state.h"
#include "prover/core/setup.h"
#include "prover/core/definition-state.h"
#include "prover/core/record.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include "prover/logic/fol.h"
#include <assert.h>
#include <string.h>
#include <inttypes.h>
int main(int argc,char **argv) {
  assert(argc==5);TheoremMetadata m={0};FILE *f=fopen(argv[1],"rb");assert(f);
  assert(prover_state_load(f,&m,AXIOMS_FINITARY));fclose(f);DefinitionState *s=prover_definitions_begin(&m);
  Symbol le=require_integer_le(s),lt=require_integer_less(s),add=require_integer_add(s),mul=require_integer_mul(s),nat=require_natural(s),to=require_to_int(s);
  Symbol a=boolean.P0,b=boolean.P1,c=unary(boolean.P0,Y),d=unary(boolean.P1,Y),formula;
  if (!strcmp(argv[2],"discrete")) formula=term(boolean.Impl,term(lt,X,Y),term(le,term(add,X,boolean.True),Y));
  else if (!strcmp(argv[2],"discrete-eq")) formula=eq_value(term(lt,X,Y),term(le,term(add,X,boolean.True),Y));
  else if (!strcmp(argv[2],"eq")) formula=eq_value(eq_value(unary(to,X),unary(to,Y)),term(boolean.And,term(le,X,Y),term(le,Y,X)));
  else if (!strcmp(argv[2],"add")) formula=term(boolean.Impl,term(boolean.And,term(le,a,b),term(le,c,d)),term(le,term(add,a,c),term(add,b,d)));
  else formula=term(boolean.Impl,term(boolean.And,term(boolean.And,term(le,term(mul,a,b),d),unary(nat,b)),term(lt,d,term(mul,term(add,c,boolean.True),b))),term(le,a,c));
  Symbol challenge=definition_fresh(s,X,formula,formula);m.roles.challenge=challenge;
  f=fopen(argv[3],"wb");assert(f && dump_theorem_snapshot_metadata(f,&m));fclose(f);
  f=fopen(argv[4],"wb");assert(f && record_proof_begin(f));axioms_prove_metadata();proof_cache_begin(4096);proof_recipes_begin_standard(512,true);
  Theorem t;
  if (!strcmp(argv[2],"discrete")) t=integer_less_discrete(s,X,Y);
  else if (!strcmp(argv[2],"discrete-eq")) t=eq_introduce(integer_less_discrete_equal(s,X,Y));
  else if (!strcmp(argv[2],"eq")) t=eq_introduce(integer_eq_order(s,X,Y));
  else if (!strcmp(argv[2],"add")) t=integer_le_add(s,a,b,c,d);
  else t=integer_round_cut(s,a,b,c,d);
  t=proof_equation(t);t=proof_trans(t,fol_equal(get_thm(t)->f,formula));
  t=proof_trans(t,proof_symm(proof_equation(theory_node(challenge).definition)));
  Theorem slot=theory_scratch_reserve(1);assert(rule_substitute1(t,proof_refl(X),proof_refl(Y),proof_refl(boolean.True),slot));
  assert(record_proof_end());fclose(f);fprintf(stderr,"%s: %" PRIu64 " exported / %" PRIu64 " generated\n",argv[2],record_proof_steps(),record_proof_input_steps());return 0;
}
