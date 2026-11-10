#include <stdlib.h>
#include "axiom-declarations.h"
#include "prover/core/setup.h"
#include "prover/logic/bool.h"
#include "prover/core/record.h"
#include "theorem-dump.h"

/* From true=false, a=a&true=a&false=false. All steps after the snapshot
 * are derived using ordinary kernel rules and exported for independent replay. */
static Theorem collapse(Symbol a,Theorem assumption) {
  Theorem identity=proof_instantiate(boolean.identity,a,Y);
  Theorem product=proof_rewrite_arguments(identity,proof_refl(a),assumption);
  Theorem equality=proof_equation(product),zero=bool_and_false(a);
  return proof_trans(equality,zero);
}

int main(int argc,char **argv) {
  if (argc!=3) return EXIT_FAILURE;
  theory_require(init(),"inconsistency fixture initialization");
  axioms_declare_bool();
  Theorem assumption=axioms_theorem_limit();
  theory_require(_set_thm(boolean.True,boolean.False,X,Y,assumption),"extra true=false axiom");
  TheoremMetadata metadata={.roles={boolean.True,boolean.False,0}};
  FILE *dump=fopen(argv[1],"wb"),*proof=fopen(argv[2],"wb");
  theory_require(dump && proof,"inconsistency fixture files");
  theory_require(dump_theorem_snapshot_metadata(dump,&metadata) && !fclose(dump),"inconsistent Boolean snapshot");
  theory_import_begin(assumption+1);
  for (Symbol s=2;s<=get_last_const();++s) theory_import_node(s,NULL,theory_import_theorem(axioms_definition(s)));
  theory_require(record_proof_begin(proof),"record inconsistency proof");
  axioms_prove_bool_metadata();
  Theorem x=collapse(X,assumption),y=collapse(Y,assumption);
  Theorem reverse=proof_symm(y),result=proof_trans(x,reverse);
  ThmBody h=*get_thm(result);
  theory_require(h.out==X && h.f==Y && h.x==X && h.y==Y,"universal X=Y conclusion");
  theory_require(record_proof_end() && !fclose(proof),"finish inconsistency proof");
  return 0;
}
