#include "tptp/replay.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Exercise the engine independently of CLI parsing. An unsuccessful open
 * must release the callback scope; planning must not mutate caller options. */
int main(int argc,char **argv) {
  assert(argc==6);
  TptpReplayOptions options=tptp_replay_defaults();
  options.avatar=(TptpAvatarMode)atoi(argv[4]);
  options.raw=atoi(argv[5])!=0;
  TptpReplayOptions saved=options;
  size_t length=strlen(argv[3])+32;
  char *missing=malloc(length);assert(missing);
  snprintf(missing,length,"%s/missing.umd",argv[3]);
  assert(tptp_replay(missing,argv[2],argv[3],&options)!=0);
  assert(tptp_replay(missing,argv[2],argv[3],&options)!=0);
  free(missing);
  assert(tptp_replay(argv[1],argv[2],argv[3],&options)==0);
  assert(options.raw==saved.raw && options.show_costs==saved.show_costs &&
    options.native_equalities==saved.native_equalities && options.avatar==saved.avatar &&
    options.proof_depth_limit==saved.proof_depth_limit && options.match_budget==saved.match_budget &&
    options.boolean_budget==saved.boolean_budget && options.sharing_budget==saved.sharing_budget);
  return 0;
}
