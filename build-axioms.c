#include "cli-file.h"
#include <stdlib.h>
#include <string.h>
#include "axioms.h"
#include "axiom-declarations.h"
#include "theorem-dump.h"

static void usage(FILE *out) {
  fputs("Usage: build-axioms [--fragment NAME] [--universes N|w|V] FILE\n"
        "Build the axioms and save kernel data followed by symbol metadata.\n"
        "Fragments: bool, context, equality, quantifiers, finitary, universes (cumulative).\n"
        "Default: universes with 999999 distinct nonempty universes.\n"
        "--universes requires the universes fragment; N is any finite decimal numeral.\n"
        "--boolean is an alias for --fragment bool.\n"
        "FILE may be - for stdout. Use print-dump to inspect the snapshot.\n", out);
}

static bool parse_fragment(const char *name, AxiomFragment *fragment) {
  const char *names[] = {"bool", "context", "equality", "quantifiers", "finitary", "universes"};
  for (size_t i = 0; i < sizeof(names) / sizeof(*names); ++i)
    if (!strcmp(name, names[i])) { *fragment = (AxiomFragment)i; return true; }
  return false;
}

int main(int argc, char **argv) {
  AxiomFragment fragment = AXIOMS_UNIVERSES;
  const char *path = NULL, *universe_spec = "999999";
  bool selected_fragment = false, selected_count = false;
  for (int i = 1; i < argc; ++i) {
    if (!strcmp(argv[i], "-h") || !strcmp(argv[i], "--help")) { usage(stdout); return 0; }
    if (!strcmp(argv[i], "--fragment")) {
      if (selected_fragment || ++i == argc || !parse_fragment(argv[i], &fragment)) {
        usage(stderr); return EXIT_FAILURE;
      }
      selected_fragment = true;
    } else if (!strcmp(argv[i], "--boolean")) {
      if (selected_fragment) { usage(stderr); return EXIT_FAILURE; }
      fragment = AXIOMS_BOOL; selected_fragment = true;
    } else if (!strcmp(argv[i], "--universes")) {
      if (selected_count || ++i == argc) { usage(stderr); return EXIT_FAILURE; }
      universe_spec = argv[i]; selected_count = true;
    } else {
      if (path || !strncmp(argv[i], "--", 2)) { usage(stderr); return EXIT_FAILURE; }
      path = argv[i];
    }
  }
  if (!path || (selected_count && fragment != AXIOMS_UNIVERSES)) {
    usage(stderr); return EXIT_FAILURE;
  }
  if (!universe_spec_valid(universe_spec)) {
    fputs("Universe count must be a nonnegative decimal integer, w, or V\n", stderr);
    return EXIT_FAILURE;
  }
  if (!init()) { fputs("Kernel initialization failed\n", stderr); return EXIT_FAILURE; }
  axioms_declare_fragment(fragment == AXIOMS_UNIVERSES ? AXIOMS_FINITARY : fragment);
  if (fragment == AXIOMS_UNIVERSES) axioms_declare_universes(universe_spec);

  /* All presentation metadata is specified here, independently of axiom
   * construction. Undeclared fragment handles are zero and are skipped.
   * A binder mask bit introduces one variable in the corresponding argument. */
  const struct {
    Symbol symbol;
    const char *name;
    unsigned char arity, bind_mask;
    const char *infix;
  } display[] = {
    {X, "X", 2, 0, NULL}, {Y, "Y", 2, 0, NULL},
    {boolean.Not, "not", 1, 0, NULL},
    {boolean.And, "and", 2, 0, " && "},
    {boolean.Pair, "pair", 2, 0, ", "},
    {boolean.P0, "p0", 1, 0, NULL}, {boolean.P1, "p1", 1, 0, NULL},
    {boolean.False, "false", 0, 0, NULL}, {boolean.True, "true", 0, 0, NULL},
    {boolean.Or, "or", 2, 0, " || "}, {boolean.Impl, "implies", 2, 0, " => "},

    {context.Id, "ctxId", 0, 0, NULL}, {context.Comp, "ctxComp", 2, 0, " ** "},
    {context.Let, "let", 2, 2, NULL}, {context.Bvar0, "bvar0", 0, 0, NULL},
    {context.Tail, "ctxTail", 0, 0, NULL}, {context.Lift, "ctxLift", 1, 0, NULL},

    {conditional.Ite, "ite", 2, 0, NULL}, {conditional.RoundBool, "roundBool", 1, 0, NULL},
    {equality_axioms.Eq, "eq", 2, 0, " = "},

    {quantifiers.Choice, "choice", 1, 1, NULL},
    {quantifiers.Exists, "exists", 1, 1, NULL}, {quantifiers.All, "all", 1, 1, NULL},
    {quantifiers.ExistsAnd, "existsAnd", 2, 3, NULL}, {quantifiers.AllImpl, "allImpl", 2, 3, NULL},

    {sets.In, "in", 2, 0, " ∈ "}, {sets.Upair, "upair", 2, 0, NULL},
    {sets.Iunion, "iunion", 2, 2, NULL}, {sets.Powerset, "powerset", 1, 0, NULL},
    {sets.Subset, "subset", 2, 0, " ⊆ "}, {sets.Disjoint, "disjoint", 2, 0, NULL},
    {sets.IsTransitiveSet, "isTransitiveSet", 1, 0, NULL},
    {sets.Singleton, "singleton", 1, 0, NULL},
    {sets.Bigunion, "bigunion", 1, 0, NULL}, {sets.Image, "image", 2, 2, NULL},
    {sets.Union2, "union2", 2, 0, " ∪ "},

    {sets.Two, "two", 0, 0, NULL}, {sets.CartProd, "cartProd", 2, 0, NULL},
    {universes.RawUniv, "rawUniv", 1, 0, NULL},
    {universes.UBD0, "UBD0", 1, 0, NULL}, {universes.UBD1, "UBD1", 1, 0, NULL},
    {universes.IsUnivBase, "isUnivBase", 1, 0, NULL}
  };
  enum { capacity = sizeof(display) / sizeof(*display) };
  PrintName names[capacity];
  PrintInfix infix[capacity];
  SymbolSyntax syntax[capacity];
  TheoremMetadata metadata = {.roles={boolean.True,boolean.False,0},
    .names = names, .infix = infix, .syntax = syntax};
  for (size_t i = 0; i < capacity; ++i) {
    Symbol symbol = display[i].symbol;
    if (i >= 2 && symbol <= Y) continue;
    if (symbol!=boolean.True && symbol!=boolean.False)
      names[metadata.name_count++] = (PrintName){symbol, display[i].name};
    if (symbol > Y)
      syntax[metadata.syntax_count++] = (SymbolSyntax){symbol, display[i].arity, display[i].bind_mask};
    if (display[i].infix)
      infix[metadata.infix_count++] = (PrintInfix){symbol, display[i].infix};
  }
  size_t identifier_count;
  const AxiomIdentifier *ids=axiom_identifiers(&identifier_count);
  TheoremMetadata identifiers={0};
  for (size_t i=0;i<identifier_count;++i) {
    bool ok=ids[i].theorem ? theorem_metadata_add_theorem_id(&identifiers,ids[i].key,ids[i].value)
                           : theorem_metadata_add_symbol_id(&identifiers,ids[i].key,ids[i].value);
    axiom_setup_require(ok,"export axiom identifier");
  }
  metadata.symbol_ids=identifiers.symbol_ids; metadata.symbol_id_count=identifiers.symbol_id_count;
  metadata.theorem_ids=identifiers.theorem_ids; metadata.theorem_id_count=identifiers.theorem_id_count;
  FILE *out = !strcmp(path, "-") ? stdout : cli_fopen(path, "wb");
  if (!out) return EXIT_FAILURE;
  bool ok = dump_theorem_snapshot_metadata(out, &metadata);
  if (fflush(out) == EOF) ok = false;
  if (out != stdout && fclose(out) != 0) ok = false;
  if (!ok) fputs("Could not write snapshot\n", stderr);
  free_theorem_metadata(&identifiers);
  return ok ? 0 : EXIT_FAILURE;
}
