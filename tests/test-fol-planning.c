#include "prover/core/setup.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include "prover/logic/fol.h"
#include <stdio.h>
#include <string.h>

static unsigned checks,comparisons;
static Theorem decline(Symbol a,Symbol b,void *unused) {
  (void)a;(void)b;(void)unused;++comparisons;return 0;
}
static Theorem compare(Symbol a,Symbol b,void *unused) {
  (void)unused;++comparisons;
  FolMatchOptions options={.work_limit=32768};return fol_match_with(a,b,&options);
}
static void exact(Theorem t,Symbol a,Symbol b) {
  ThmBody expected={a,b,X,Y};
  theory_require(t && !memcmp(get_thm(t),&expected,sizeof(expected)),"planned binder equality");++checks;
}
static void examples(Symbol a,Symbol b) {
  ScratchMark mark=theory_scratch_mark();
  Symbol left=ctx_let(a,context.Bvar0),right=a;
  comparisons=0;
  exact(fol_equal_quantified(quant_all(left),quant_all(right),decline,NULL),quant_all(left),quant_all(right));
  exact(fol_equal_quantified(quant_exists(left),quant_exists(right),decline,NULL),quant_exists(left),quant_exists(right));
  theory_require(!comparisons,"exact body alignment avoids witness comparisons");
  /* A shared DAG must be proved once per distinct relation, even when the
   * primitive cache is disabled and the two children are different binders. */
  uint64_t previous=0;
  for(unsigned depth=1;depth<=12;++depth) {
    left=term(boolean.And,quant_all(left),quant_exists(left));
    right=term(boolean.And,quant_all(right),quant_exists(right));
    if(depth%3==0) {
      uint64_t start=record_proof_input_steps();
      exact(fol_equal_quantified(quant_all(left),quant_all(right),decline,NULL),quant_all(left),quant_all(right));
      uint64_t steps=record_proof_input_steps()-start;
      printf("Planned equality DAG depth %u: %llu steps\n",depth,(unsigned long long)steps);
      theory_require(!previous || steps<2*previous+100,"alignment proof follows DAG size");previous=steps;
    }
  }
  theory_require(!comparisons,"nested direct alignment keeps bodies opaque");
  /* A deep shared binder DAG must stay on the direct congruence path. An
   * implementation recursion cutoff used to send this into extensional
   * fallback despite the small number of distinct relations. */
  for(unsigned depth=13;depth<=1536;++depth) {
    left=term(boolean.And,quant_all(left),quant_exists(left));
    right=term(boolean.And,quant_all(right),quant_exists(right));
  }
  uint64_t deep_start=record_proof_input_steps();
  exact(fol_equal_quantified(quant_all(left),quant_all(right),decline,NULL),quant_all(left),quant_all(right));
  uint64_t deep_steps=record_proof_input_steps()-deep_start;
  theory_require(!comparisons && deep_steps<20000,"deep binder DAG keeps a linear congruence proof");
  printf("Planned equality DAG depth 1536: %llu steps\n",(unsigned long long)deep_steps);
  /* The configured allowance must also reach the quantified-body planner;
   * a hidden 32768-visit cap previously forced extensional fallback here. */
  for(unsigned depth=1537;depth<=16384;++depth) {
    left=term(boolean.And,quant_all(left),quant_exists(left));
    right=term(boolean.And,quant_all(right),quant_exists(right));
  }
  fol_equal_set_budget(262144);
  deep_start=record_proof_input_steps();
  exact(fol_equal_quantified(quant_all(left),quant_all(right),decline,NULL),quant_all(left),quant_all(right));
  deep_steps=record_proof_input_steps()-deep_start;
  theory_require(!comparisons && deep_steps<100000,"configured budget preserves direct deep-body comparison");
  printf("Planned equality DAG depth 16384: %llu steps\n",(unsigned long long)deep_steps);
  fol_equal_set_budget(32768);
  /* A deep environment must be exposed once, not one innermost
   * projection per reconstruction of the surrounding composition chain. */
  uint64_t environment_previous=0;
  for(unsigned length=32;length<=256;length*=2) {
    Symbol env=term(boolean.Pair,a,b);
    for(unsigned i=0;i<length;++i)env=term(boolean.Pair,b,env);
    for(unsigned i=0;i<length;++i)env=ctx_comp(context.Tail,env);
    Symbol selected=ctx_comp(context.Bvar0,env);
    uint64_t start=record_proof_input_steps();
    exact(fol_equal_quantified(quant_all(selected),quant_all(a),decline,NULL),
          quant_all(selected),quant_all(a));
    uint64_t steps=record_proof_input_steps()-start;
    printf("Planned environment length %u: %llu steps\n",length,(unsigned long long)steps);
    theory_require(!environment_previous || steps<3*environment_previous,
                   "environment exposure has linear proof growth");
    theory_require(steps<80*length+1000,"environment proof avoids repeated wrappers");
    environment_previous=steps;
    FolMatchOptions options={.work_limit=32768};
    start=record_proof_input_steps();
    exact(fol_match_with(selected,a,&options),selected,a);
    theory_require(record_proof_input_steps()-start<80*length+1000,
                   "lazy matching also exposes the environment once");
    ScratchMark failed=theory_scratch_mark();
    theory_require(!fol_match_with(selected,b,&options),"different environment leaves rejected");
    theory_require(theory_scratch_mark()==failed,"failed environment matching releases scratch");
  }
  theory_require(!comparisons,"environment alignment stays on exact body path");
  /* Off-pair body equality is deliberately stronger than binder equality.
   * The existing checked extensional fallback is still needed here. */
  Symbol eta=term(boolean.Pair,context.Bvar0,context.Tail);
  left=quant_all(ctx_comp(a,eta));right=quant_all(a);
  exact(fol_equal_quantified(left,right,compare,NULL),left,right);
  theory_require(comparisons,"off-pair bodies use extensionality");
  theory_require(!fol_match(eta,context.Id),"pair eta is not assumed");
  ScratchMark before=theory_scratch_mark();
  theory_require(!fol_equal_quantified(quant_all(a),quant_all(b),decline,NULL),"different atoms are rejected");
  theory_require(theory_scratch_mark()==before,"declined binder comparison releases scratch");
  /* Exhausting the planner is a shortcut cutoff, not an input restriction. */
  fol_equal_set_budget(1);
  exact(fol_equal(quant_all(ctx_comp(a,eta)),quant_all(a)),quant_all(ctx_comp(a,eta)),quant_all(a));
  fol_equal_set_budget(32768);
  theory_scratch_reset(mark);
}
int main(void) {
  theory_require(init(),"kernel initialization");axioms_init();
  Symbol a=theory_opaque("a"),b=theory_opaque("b");
  FILE *snapshot=tmpfile(),*trace=tmpfile();
  theory_require(snapshot && trace && dump_theorems(snapshot),"planning snapshot");
  theory_require(record_proof_begin_raw(trace),"planning raw recording");
  examples(a,b);proof_recipes_begin_standard(512,true);examples(a,b);
  ThmBody final=*get_thm(proof_refl(boolean.True));
  theory_require(record_proof_end(),"planning recording end");proof_recipes_end();
  rewind(snapshot);rewind(trace);ThmBody replayed;
  theory_require(load_theorems(snapshot) && proof_stream_replay(trace,&replayed) &&
    !memcmp(&final,&replayed,sizeof(final)),"independent planning proof replay");
  fclose(snapshot);fclose(trace);printf("Passed %u planned equality checks and independent replay.\n",checks);
}
