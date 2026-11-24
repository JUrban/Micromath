#include <assert.h>
#include <stdio.h>
#include <string.h>
#include "prover/core/profile.h"

static char output[16384];
static void run(uint64_t sample) {
  proof_profile_begin();
  proof_profile_sample(sample);
  proof_profile_target(42);proof_profile_lemma_begin("named-target",42);
  proof_profile_enter("outer"); proof_profile_step(2);
  proof_profile_enter("sibling"); proof_profile_step(5); proof_profile_leave();
  proof_profile_enter("focus"); proof_profile_step(6);
  proof_profile_enter("leaf"); proof_profile_step(3); proof_profile_leave();
  proof_profile_step(7); proof_profile_leave();
  proof_profile_enter("sibling"); proof_profile_step(5); proof_profile_leave();
  proof_profile_leave();proof_profile_lemma_end(); proof_profile_step(5);
  FILE *f=tmpfile(); assert(f);
  proof_profile_report(f); rewind(f);
  size_t n=fread(output,1,sizeof(output)-1,f); assert(!ferror(f));
  output[n]=0; fclose(f);
}
int main(void) {
  run(4);
  assert(strstr(output,"Sample step 4: proj1"));
  assert(strstr(output,"NAMED-COST 0 6 1\n"));
  assert(strstr(output,"SAMPLE 0 complete generation | 1 7 7 1\n"));
  assert(strstr(output,"SAMPLE 1 outer | 1 6 6 1\n"));
  assert(strstr(output,"CHILD 1 sibling | 2 2\n"));
  assert(strstr(output,"CHILD 1 focus | 1 3 selected\n"));
  assert(strstr(output,"SAMPLE 2 focus | 3 5 3 2\n"));
  assert(strstr(output,"CHILD 2 leaf | 1 1 selected\n"));
  assert(strstr(output,"SAMPLE 3 leaf | 4 4 1 1\n"));
  run(1); assert(strstr(output,"SAMPLE 1 outer") && !strstr(output,"SAMPLE 2 "));
  run(7); assert(strstr(output,"SAMPLE 0 complete generation") && !strstr(output,"SAMPLE 1 "));
  run(8); assert(strstr(output,"beyond 7 executed instructions") && !strstr(output,"SAMPLE 0 "));
  /* Scope state and sampling do not leak into a later ordinary profile. */
  proof_profile_begin(); proof_profile_step(5);
  FILE *f=tmpfile(); assert(f); proof_profile_report(f); rewind(f);
  size_t n=fread(output,1,sizeof(output)-1,f); output[n]=0; fclose(f);
  assert(!strstr(output,"SAMPLE "));
  assert(!strstr(output,"LEMMA ") && strstr(output,"NAMED-COST 0 0 1\n"));
  puts("Passed sampled invocation, sibling totals, boundaries and profiler scope checks.");
  return 0;
}
