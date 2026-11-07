#include <stdlib.h>
#include <string.h>
#include "cli-file.h"
#include "numerals.h"

static void usage(FILE *out) {
  fputs("Usage: definitions/number-demo NUMBER AXIOMS.umd OUTPUT.umd\n"
        "Append a definition named my_number for a nonnegative decimal integer.\n"
        "Loads arithmetic definitions as needed, without generating proofs.\n"
        "Use finitary axioms (or stronger) for general numerals.\n"
        "Either file may be - for stdin/stdout.\n", out);
}

int main(int argc, char **argv) {
  if (argc == 2 && (!strcmp(argv[1], "-h") || !strcmp(argv[1], "--help"))) {
    usage(stdout); return 0;
  }
  if (argc != 4) { usage(stderr); return EXIT_FAILURE; }
  definitions_require(*argv[1] && strspn(argv[1], "0123456789") == strlen(argv[1]),
                      "NUMBER must contain decimal digits only");
  FILE *in = !strcmp(argv[2], "-") ? stdin : cli_fopen(argv[2], "rb");
  if (!in) return EXIT_FAILURE;
  TheoremMetadata metadata = {0};
  definitions_require(load_theorem_snapshot(in, &metadata), "load axiom snapshot");
  definitions_require(fgetc(in) == EOF && !ferror(in), "end of axiom snapshot");
  if (in != stdin) definitions_require(!fclose(in), "close input");
  for (size_t i = 0; i < metadata.name_count; ++i)
    definitions_require(strcmp(metadata.names[i].name, "my_number") != 0,
                        "input already contains a symbol named my_number");

  DefinitionState *state = definitions_begin(&metadata, NULL);
  Symbol value = definition_numeral(state, argv[1]);
  /* A fresh alias keeps the original names of false, true, two, and any
   * existing numeral; even 0 and 1 get their own displayed definition. */
  Symbol alias = definition_fresh(state, X, value, value);
  definitions_require(theorem_metadata_add_name(&metadata, alias, "my_number"), "name numeral");
  definitions_require(theorem_metadata_add_syntax(&metadata, alias, 0, 0), "set numeral arity");
  definitions_end(state);

  static const struct { const char *key, *infix; } operations[] = {
    {"definition.arithmetic.intAdd.v1", " + "},
    {"definition.arithmetic.intSub.v1", " - "},
    {"definition.arithmetic.intMul.v1", " * "},
    {"definition.arithmetic.intLe.v1", " <= "},
    {"definition.arithmetic.intLess.v2", " < "}
  };
  for (size_t i = 0; i < sizeof(operations)/sizeof(*operations); ++i) {
    Symbol symbol;
    if (theorem_metadata_symbol_id(&metadata, operations[i].key, &symbol))
      definitions_require(theorem_metadata_add_infix(&metadata, symbol, operations[i].infix),
                          "set integer infix notation");
  }

  FILE *out = !strcmp(argv[3], "-") ? stdout : cli_fopen(argv[3], "wb");
  if (!out) return EXIT_FAILURE;
  definitions_require(dump_theorem_snapshot_metadata(out, &metadata) && !fflush(out), "write numeral snapshot");
  if (out != stdout) definitions_require(!fclose(out), "close output");
  free_theorem_metadata(&metadata);
  return 0;
}
