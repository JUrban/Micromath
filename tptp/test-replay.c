#include "theorem-dump.h"
#include "proof-stream.h"
#include <stdlib.h>
#include <string.h>

/* Independently check every retained fact in a preprocessing checkpoint.
 * This executable links only the kernel, dump reader and proof replay. */
int main(int argc,char **argv) {
  if (argc!=4) return 1;
  TheoremMetadata expected={0},input={0};
  FILE *state=fopen(argv[3],"rb");
  if (!state || !load_theorem_snapshot(state,&expected) || fclose(state)) return 1;
  Theorem count=get_thm_used_space(); Symbol last=get_last_const();
  if (count>SIZE_MAX/sizeof(ThmBody)) return 1;
  ThmBody *bodies=malloc((size_t)count*sizeof(*bodies));
  if (!bodies) return 1;
  for (Theorem i=0;i<count;++i) bodies[i]=*get_thm(i);
  FILE *challenge=fopen(argv[1],"rb"),*proof=fopen(argv[2],"rb");
  ThmBody result;
  bool ok=challenge && proof && load_theorem_snapshot(challenge,&input) &&
    proof_stream_replay(proof,&result) && get_last_const()==last;
  size_t checked=0;
  for (Theorem i=0;ok && i<count;++i) {
    ThmBody h=bodies[i];
    if (!(h.out|h.f|h.x|h.y)) continue; /* discarded scratch */
    ok=i<get_thm_used_space() && !memcmp(&h,get_thm(i),sizeof(h));
    ++checked;
  }
  if (challenge && fclose(challenge)) ok=false;
  if (proof && fclose(proof)) ok=false;
  if (ok) printf("Verified %zu retained kernel facts\n",checked);
  else fputs("Invalid preprocessing checkpoint or proof\n",stderr);
  free(bodies); free_theorem_metadata(&expected); free_theorem_metadata(&input);
  return ok ? 0 : 1;
}
