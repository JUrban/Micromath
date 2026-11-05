#include "cli-file.h"
#include <stdlib.h>
#include <string.h>
#include "cantor-bernstein.h"

static void require(bool ok, const char *message) { definitions_require(ok,message); }

static void usage(FILE *out) {
  fputs("Usage: definitions/build-cantor-bernstein-challenge AXIOMS.umd CHALLENGE.umd\n"
        "Append the Cantor–Bernstein statement to an axiom dump.\n"
        "Either path may be - for stdin/stdout.\n", out);
}

int main(int argc, char **argv) {
  if (argc == 2 && (!strcmp(argv[1], "-h") || !strcmp(argv[1], "--help"))) {
    usage(stdout); return 0;
  }
  if (argc != 3) { usage(stderr); return EXIT_FAILURE; }
  FILE *input = !strcmp(argv[1], "-") ? stdin : cli_fopen(argv[1],"rb");
  TheoremMetadata m = {0};
  if (!input) return EXIT_FAILURE;
  require(load_theorem_snapshot(input,&m), "load axiom snapshot");
  require(fgetc(input) == EOF && !ferror(input), "end of axiom snapshot");
  if (input != stdin) require(fclose(input) == 0, "close axiom snapshot");
  DefinitionState *definitions=definitions_begin(&m,NULL);
  Symbol challenge=require_cantor_bernstein(definitions);
  definition_challenge(definitions,challenge);
  FILE *out = !strcmp(argv[2], "-") ? stdout : cli_fopen(argv[2],"wb");
  if (!out) return EXIT_FAILURE;
  require(dump_theorem_snapshot_metadata(out, &m), "write challenge snapshot");
  require(fflush(out) == 0, "flush challenge snapshot");
  if (out != stdout) require(fclose(out) == 0, "finish challenge snapshot");
  definitions_end(definitions);
  free_theorem_metadata(&m);
  return 0;
}
