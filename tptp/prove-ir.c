#include "replay.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <inttypes.h>
#include <errno.h>
#include <limits.h>
static void require(bool valid,const char *message) {
  if(!valid) {fprintf(stderr,"Isinglass step header: %s\n",message);exit(1);}
}
static const char usage[] =
    "Usage: tptp/prove-ir CHALLENGE.umd PROOF.mir SOLUTION.ump [--costs] [--raw] "
    "[--avatar=auto|clause|guard] "
    "[--extra-assumptions[=passive|baseline|restricted]] "
    "[--conditional-rewrites] [--match-budget=N] [--boolean-budget=N] [--proof-depth=N] [--sharing-budget=N]\n"
    "--raw streams all executed kernel steps without certificate slicing.\n"
    "--sharing-budget bounds retained reusable proofs, not accepted proof size; 0 disables sharing.\n"
    "Defaults: --avatar=auto --match-budget=4194304 --boolean-budget=1048576 --proof-depth=4096 --sharing-budget=0.";
static unsigned positive_option(const char *value) {
  char *end;
  errno = 0;
  unsigned long result = strtoul(value, &end, 10);
  require(*value >= '0' && *value <= '9' && !*end && !errno && result && result <= UINT_MAX,
          "option requires a positive integer no larger than UINT_MAX");
  return (unsigned)result;
}
static size_t cache_budget_option(const char *value) {
  char *end;
  errno=0;
  uintmax_t result=strtoumax(value,&end,10);
  require(*value>='0' && *value<='9' && !*end && !errno && result<=SIZE_MAX/2,
          "sharing budget requires a nonnegative integer no larger than SIZE_MAX/2");
  return (size_t)result;
}
int main(int argc, char **argv) {
  TptpReplayOptions options=tptp_replay_defaults();
  if (argc == 2 && (!strcmp(argv[1], "-h") || !strcmp(argv[1], "--help"))) {
    puts(usage);
    return 0;
  }
  if (argc < 4) {
    fprintf(stderr, "%s\n", usage);
    return 1;
  }
  for (int i = 4; i < argc; ++i) {
    if (!strcmp(argv[i], "--costs"))
      options.show_costs = true;
    else if (!strcmp(argv[i], "--raw"))
      options.raw = true;
    else if (!strcmp(argv[i], "--conditional-rewrites"))
      options.native_equalities = false;
    else if (!strncmp(argv[i], "--match-budget=", 15))
      options.match_budget = positive_option(argv[i] + 15);
    else if (!strncmp(argv[i], "--boolean-budget=", 17))
      options.boolean_budget = positive_option(argv[i] + 17);
    else if (!strncmp(argv[i], "--proof-depth=", 14))
      options.proof_depth_limit = positive_option(argv[i] + 14);
    else if (!strncmp(argv[i], "--sharing-budget=", 17))
      options.sharing_budget = cache_budget_option(argv[i] + 17);
    else if (!strcmp(argv[i],"--avatar=auto")) {
      options.avatar=TPTP_AVATAR_AUTO;
    } else if (!strcmp(argv[i],"--avatar=clause")) {
      options.avatar=TPTP_AVATAR_CLAUSE;
    } else if (!strcmp(argv[i],"--avatar=guard")) {
      options.avatar=TPTP_AVATAR_GUARD;
    } else if (!strcmp(argv[i], "--extra-assumptions") ||
             !strcmp(argv[i], "--extra-assumptions=restricted")) {
      options.avatar=TPTP_AVATAR_GUARD;
    } else if (!strcmp(argv[i], "--extra-assumptions=baseline")) {
      options.avatar=TPTP_AVATAR_BASELINE;
    } else if (!strcmp(argv[i], "--extra-assumptions=passive")) {
      options.avatar=TPTP_AVATAR_PASSIVE;
    } else {
      fprintf(stderr, "%s\n", usage);
      return 1;
    }
  }
  return tptp_replay(argv[1],argv[2],argv[3],&options);
}
