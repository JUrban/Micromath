#include "tptp/formula-order.h"
#include "prover/core/setup.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include "prover/logic/fol.h"
#include "prover/logic/meet-quant.h"
#include <stdio.h>
#include <string.h>

static unsigned checks;
static Symbol A(Symbol a,Symbol b){return term(boolean.And,a,b);}
static Symbol O(Symbol a,Symbol b){return term(boolean.Or,a,b);}
static Symbol I(Symbol a,Symbol b){return term(boolean.Impl,a,b);}
static Symbol N(Symbol a){return unary(boolean.Not,a);}
static Symbol conjunction(const Symbol *items,size_t n) {
  if(n==1)return items[0];
  size_t left=(n+1)/2;return A(conjunction(items,left),conjunction(items+left,n-left));
}
static bool head(Symbol s,ThmBody *h) {
  if(s<=Y || s==boolean.True || s==boolean.False)return false;
  Theorem d=theory_node(s).definition;if(!d)return false;
  *h=*get_thm(d);return true;
}
static uint64_t order(Symbol a,Symbol b,bool expected) {
  ScratchMark mark=theory_scratch_mark();uint64_t start=record_proof_input_steps();
  Theorem t=tptp_formula_order(a,b,head,16384,512);
  theory_require((t!=0)==expected,"structural implication decision");
  if(t) {
    ThmBody want={a,boolean.And,a,b};
    theory_require(!memcmp(&want,get_thm(t),sizeof(want)),"structural implication endpoints");
  } else theory_require(theory_scratch_mark()==mark,"failed order releases scratch");
  uint64_t steps=record_proof_input_steps()-start;
  theory_scratch_reset(mark);++checks;return steps;
}
static uint64_t permutation(Symbol a,Symbol b,bool expected) {
  ScratchMark mark=theory_scratch_mark();uint64_t start=record_proof_input_steps();
  Theorem t=tptp_formula_permutation(a,b,head,16384,512);
  theory_require((t!=0)==expected,"formula permutation decision");
  if(t) {
    ThmBody want={a,b,X,Y};
    theory_require(!memcmp(&want,get_thm(t),sizeof(want)),"formula permutation endpoints");
  }else theory_require(theory_scratch_mark()==mark,"failed permutation releases scratch");
  uint64_t steps=record_proof_input_steps()-start;
  theory_scratch_reset(mark);++checks;return steps;
}
static uint64_t clause_equivalence(Symbol a,Symbol b,bool expected) {
  ScratchMark mark=theory_scratch_mark();uint64_t start=record_proof_input_steps();
  Theorem t=tptp_clause_equivalence(a,b,head,16384,512);
  theory_require((t!=0)==expected,"continuation clause decision");
  if(t) {
    ThmBody want={a,b,X,Y};
    theory_require(!memcmp(&want,get_thm(t),sizeof(want)),"continuation clause endpoints");
  }else {
    theory_require(theory_scratch_mark()==mark,"failed continuation releases scratch");
    theory_require(record_proof_input_steps()==start,"mismatched continuation needs no proof work");
  }
  uint64_t steps=record_proof_input_steps()-start;
  theory_scratch_reset(mark);++checks;return steps;
}
static void examples(Symbol a,Symbol b,Symbol c) {
  clause_equivalence(I(a,N(b)),O(N(b),N(a)),true);
  clause_equivalence(I(a,N(b)),O(N(b),N(c)),false);
  order(N(N(quant_exists(A(a,b)))),quant_exists(A(a,b)),true);
  order(quant_exists(A(a,b)),quant_exists(a),true);
  order(quant_all(A(a,b)),quant_all(a),true);
  order(quant_exists(a),quant_exists(A(a,b)),false);
  order(N(quant_all(a)),N(quant_all(A(a,b))),true);
  order(N(quant_all(A(a,b))),N(quant_all(a)),false);
  order(I(a,A(b,c)),I(A(a,c),b),true);
  order(I(A(a,c),b),I(a,A(b,c)),false);
  order(quant_all(I(a,quant_exists(A(b,c)))),quant_all(O(quant_exists(b),N(a))),true);
  order(N(quant_exists(O(a,b))),quant_all(A(N(a),N(b))),true);
  order(N(quant_all(A(a,b))),quant_exists(O(N(a),N(b))),true);
  /* Concrete arguments overlap and repeat. They must not hide connectives
   * of the generic monotonicity lemma during Boolean abstraction. */
  order(A(a,A(a,b)),A(a,b),true);
  order(O(A(a,b),a),O(a,A(a,b)),true);
  order(I(boolean.False,a),O(a,N(boolean.False)),true);
  order(quant_all(a),quant_all(ctx_comp(a,term(boolean.Pair,context.Bvar0,context.Tail))),false);
  ScratchMark mark=theory_scratch_mark();
  theory_require(!tptp_formula_order(quant_all(A(a,b)),quant_all(a),head,1,512),"order work cutoff");
  theory_require(theory_scratch_mark()==mark,"work cutoff releases scratch");
  theory_require(!tptp_formula_order(quant_all(A(a,b)),quant_all(a),head,16384,1),"order depth cutoff");
  theory_require(theory_scratch_mark()==mark,"depth cutoff releases scratch");
}
int main(void) {
  theory_require(init(),"kernel initialization");axioms_init();
  Symbol a=theory_opaque("a"),b=theory_opaque("b"),c=theory_opaque("c");
  Symbol atoms[256];for(size_t i=0;i<256;++i)atoms[i]=theory_opaque("projection atom");
  FILE *snapshot=tmpfile(),*trace=tmpfile();
  theory_require(snapshot && trace && dump_theorems(snapshot),"formula order snapshot");
  theory_require(record_proof_begin_raw(trace),"formula order raw recording");
  examples(a,b,c);
  proof_recipes_begin_standard(512,true);
  examples(a,b,c);
  uint64_t projection_previous=0;
  for(size_t n=32;n<=256;n*=2) {
    Symbol source=atoms[n-1],reverse[256];
    for(size_t i=n-1;i--;)source=A(atoms[i],source);
    for(size_t i=0;i<n;++i)reverse[i]=atoms[n-1-i];
    uint64_t steps=order(source,conjunction(reverse,n),true);
    printf("Shared projections: %zu leaves, %llu steps\n",n,(unsigned long long)steps);
    theory_require(steps<80*n+2000 && (!projection_previous || steps<3*projection_previous),
                   "conjunction extraction grows linearly, not by summed leaf depths");
    projection_previous=steps;
  }
  order(A(A(a,b),A(a,b)),A(b,a),true);
  order(A(A(a,b),A(a,b)),A(b,c),false);
  uint64_t permutation_previous=0;
  for(size_t n=32;n<=256;n*=2) {
    Symbol source=atoms[n-1],target=atoms[0];
    for(size_t i=n-1;i--;)source=O(atoms[i],source);
    for(size_t i=1;i<n;++i)target=O(atoms[i],target);
    uint64_t steps=permutation(source,target,true);
    printf("Clause permutations: %zu leaves, %llu steps\n",n,(unsigned long long)steps);
    theory_require(steps<180*n+2000 && (!permutation_previous || steps<3*permutation_previous),
                   "clause permutation proof grows linearly");
    permutation_previous=steps;
  }
  permutation(A(a,A(b,a)),A(b,a),true);
  permutation(O(a,O(b,a)),O(b,a),true);
  permutation(O(a,b),O(O(a,b),a),true);
  permutation(O(O(a,b),a),O(a,b),true);
  permutation(O(a,b),O(b,O(a,b)),true);
  permutation(A(a,b),A(a,c),false);
  permutation(O(a,b),A(a,b),false);
  Symbol repeated=O(a,b);
  for(unsigned i=0;i<25;++i)repeated=O(repeated,repeated);
  theory_require(permutation(repeated,O(b,a),true)<5000,"permutation visits shared DAG nodes once");
  uint64_t continuation_previous=0;
  for(size_t n=32;n<=256;n*=2) {
    Symbol source=N(atoms[n-1]),target=N(atoms[0]);
    for(size_t i=n-1;i--;)source=I(atoms[i],source);
    for(size_t i=1;i<n;++i)target=O(N(atoms[i]),target);
    uint64_t steps=clause_equivalence(source,target,true);
    printf("Clause continuations: %zu leaves, %llu steps\n",n,(unsigned long long)steps);
    theory_require(steps<200*n+2000 && (!continuation_previous || steps<3*continuation_previous),
                   "continuation conversion grows linearly");
    continuation_previous=steps;
  }
  Symbol source=A(a,b),target=a;uint64_t previous=0;
  for(unsigned depth=1;depth<=12;++depth) {
    source=A(quant_all(source),quant_exists(source));
    target=A(quant_all(target),quant_exists(target));
    if(depth%3==0) {
      uint64_t steps=order(source,target,true);
      printf("Order DAG depth %u: %llu steps\n",depth,(unsigned long long)steps);
      theory_require(!previous || steps<previous*2+100,"shared order proof grows with DAG depth");
      previous=steps;
    }
  }
  ThmBody final=*get_thm(proof_refl(boolean.True));
  theory_require(record_proof_end(),"finish formula order recording");
  proof_recipes_end();rewind(snapshot);rewind(trace);ThmBody replayed;
  theory_require(load_theorems(snapshot) && proof_stream_replay(trace,&replayed) &&
    !memcmp(&final,&replayed,sizeof(final)),"independent formula order replay");
  fclose(snapshot);fclose(trace);
  printf("Passed %u structural formula order checks and independent replay.\n",checks);
}
