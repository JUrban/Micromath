#include <string.h>
#include "definitions/four-color/finitary.h"
#include "definitions/challenge-cli.h"

int main(int argc, char **argv) {
  if (argc == 3 && !strcmp(argv[1], "--audit-combinatorial")) {
    FILE *input = !strcmp(argv[2], "-") ? stdin : fopen(argv[2], "rb");
    bool ok = four_color_audit_combinatorial_challenge(input);
    if (input && input != stdin && fclose(input)) ok = false;
    if (!ok) {
      fputs("Expected the definitions-only finitary four-color-combinatorial challenge\n", stderr);
      return 1;
    }
    puts("Finitary axiom and combinatorial challenge inventories verified");
    return 0;
  }
  return definition_challenge_main(argc, argv, "four-color-finitary", four_color_finitary_challenges);
}
