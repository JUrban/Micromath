#include "cli-file.h"
#include <ctype.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include "theorem-dump.h"

/* Statement construction only: no axioms, prover, or proof-admission calls.
 * Clauses are streamed; only their roots and the current clause stay in C.
 * Every new kernel theorem is a fresh definition. */
static Theorem next_theorem;
static TheoremMetadata metadata;
static Symbol And, Or, Not, P0, P1, False, True;
static Symbol *variables, *negative;
static size_t name_capacity;

static void require(bool ok, const char *message) {
  if (!ok) { fprintf(stderr, "SAT challenge: %s\n", message); exit(EXIT_FAILURE); }
}

static void *array(size_t count, size_t size) {
  require(count <= SIZE_MAX / size, "array size overflow");
  void *p = calloc(count ? count : 1, size);
  require(p != NULL, "out of memory");
  return p;
}

static Symbol named(const char *name) {
  Symbol s;
  require(theorem_metadata_symbol_id(&metadata, name, &s), name);
  return s;
}

/* All generated names are distinct by construction. Check the input once,
 * rather than linearly scanning all preceding names for every new clause. */
static bool indexed_name(const char *name, const char *prefix) {
  size_t n = strlen(prefix);
  if (strncmp(name, prefix, n) || !isdigit((unsigned char)name[n])) return false;
  for (const char *p = name + n; *p; ++p)
    if (!isdigit((unsigned char)*p)) return false;
  return true;
}

static void label(Symbol s, const char *prefix, size_t index) {
  if (!index && !strcmp(prefix,"challenge")) {
    require(theorem_metadata_set_role(&metadata,"challenge",s),"challenge role"); return;
  }
  char name[64];
  int n = index ? snprintf(name, sizeof(name), "%s%zu", prefix, index)
                : snprintf(name, sizeof(name), "%s", prefix);
  require(n >= 0 && (size_t)n < sizeof(name), "name length");
  require(metadata.name_count < name_capacity, "name capacity");
  char *copy = array((size_t)n + 1, 1);
  memcpy(copy, name, (size_t)n + 1);
  metadata.names[metadata.name_count++] = (PrintName){s, copy};
}

static Symbol define(Symbol f, Symbol x, Symbol y) {
  require(next_theorem != UINT64_MAX, "theorem capacity");
  Symbol s = new_node_def(f, x, y, next_theorem++);
  require(s != 0, "could not define symbol");
  return s;
}

/* Allocate each projection prefix once. A root which is already a leaf
 * remains X or Y, with no alias definition or metadata rename. */
static void variable_tree(Symbol root, size_t first, size_t count) {
  if (!count) return;
  if (count == 1) {
    variables[first] = root;
    if (root != X && root != Y) label(root, "x", first + 1);
    return;
  }
  size_t left = count / 2 + count % 2;
  Symbol a = define(P0, root, root);
  variable_tree(a, first, left);
  Symbol b = define(P1, root, root);
  variable_tree(b, first + left, count - left);
}

static Symbol balanced(Symbol op, const Symbol *leaves, size_t count) {
  if (count == 1) return leaves[0];
  size_t left = count / 2 + count % 2;
  /* Keep the recursive allocations sequenced, not as define's arguments. */
  Symbol a = balanced(op, leaves, left);
  Symbol b = balanced(op, leaves + left, count - left);
  return define(op, a, b);
}

/* Even duplicate, unit, and empty clauses have distinct named roots. Aliases
 * use the built-in first projection, without needing constant laws. */
static Symbol named_tree(Symbol op, const Symbol *leaves, size_t count,
                         Symbol empty, const char *name, size_t index) {
  Symbol root = count > 1 ? balanced(op, leaves, count)
                         : define(X, count ? leaves[0] : empty, count ? leaves[0] : empty);
  label(root, name, index);
  return root;
}

typedef struct {
  FILE *file;
  size_t line;
  bool line_start;
} Scanner;

static void parse_error(const Scanner *s, const char *message) {
  fprintf(stderr, "DIMACS line %zu: %s\n", s->line, message);
  exit(EXIT_FAILURE);
}

/* Comments start with c as the first nonspace character on a line. Tokens
 * may cross clause line boundaries, but not whitespace boundaries. */
static bool token(Scanner *s, char out[64]) {
  int c;
  for (;;) {
    c = fgetc(s->file);
    if (c == EOF) {
      if (ferror(s->file)) parse_error(s, "input read error");
      return false;
    }
    if (c == '\n') { ++s->line; s->line_start = true; continue; }
    if (isspace((unsigned char)c)) continue;
    if (s->line_start && c == 'c') {
      while ((c = fgetc(s->file)) != '\n' && c != EOF) {}
      if (c == '\n') { ++s->line; s->line_start = true; }
      else if (ferror(s->file)) parse_error(s, "input read error");
      continue;
    }
    break;
  }
  s->line_start = false;
  size_t n = 0;
  do {
    if (!c || n == 63) parse_error(s, "invalid or oversized token");
    out[n++] = (char)c;
    c = fgetc(s->file);
  } while (c != EOF && !isspace((unsigned char)c));
  out[n] = 0;
  if (c == '\n') { ++s->line; s->line_start = true; }
  if (c == EOF && ferror(s->file)) parse_error(s, "input read error");
  return true;
}

static size_t natural(Scanner *s, const char *text) {
  if (!*text) parse_error(s, "expected an unsigned integer");
  size_t value = 0;
  for (const char *p = text; *p; ++p) {
    if (*p < '0' || *p > '9') parse_error(s, "expected an unsigned integer");
    size_t digit = (size_t)(*p - '0');
    if (value > (SIZE_MAX - digit) / 10) parse_error(s, "integer overflow");
    value = value * 10 + digit;
  }
  return value;
}

static size_t header_count(Scanner *s) {
  char word[64];
  if (!token(s, word)) parse_error(s, "incomplete problem header");
  return natural(s, word);
}

static Symbol read_cnf(FILE *file) {
  Scanner scan = {file, 1, true};
  char word[64];
  if (!token(&scan, word) || strcmp(word, "p") ||
      !token(&scan, word) || strcmp(word, "cnf"))
    parse_error(&scan, "expected p cnf VARIABLES CLAUSES");
  size_t nvars = header_count(&scan), nclauses = header_count(&scan);
  require(theorem_metadata_add_property(&metadata, "sat.variables", nvars), "SAT variable count metadata");
  require(nvars <= SIZE_MAX - metadata.name_count, "name count overflow");
  name_capacity = metadata.name_count + nvars;
  require(name_capacity <= SIZE_MAX - 2 && nclauses <= SIZE_MAX - 2 - name_capacity,
          "name count overflow");
  name_capacity += nclauses + 2;
  require(name_capacity <= SIZE_MAX / sizeof(*metadata.names), "name table overflow");
  PrintName *names = realloc(metadata.names, name_capacity * sizeof(*names));
  require(names != NULL, "out of memory for names");
  metadata.names = names;
  variables = array(nvars, sizeof(*variables));
  negative = array(nvars, sizeof(*negative));
  Symbol *clauses = array(nclauses, sizeof(*clauses));
  size_t left = nvars / 2 + nvars % 2;
  variable_tree(X, 0, left);
  variable_tree(Y, left, nvars - left);

  Symbol *literals = NULL;
  size_t used = 0, capacity = 0, clauses_read = 0;
  while (token(&scan, word)) {
    if (clauses_read == nclauses) parse_error(&scan, "data after declared clauses");
    bool negated = word[0] == '-';
    const char *digits = word + (negated || word[0] == '+');
    size_t variable = natural(&scan, digits);
    if (!variable) {
      clauses[clauses_read] = named_tree(Or, literals, used, False, "cl", clauses_read + 1);
      ++clauses_read;
      used = 0;
      continue;
    }
    if (variable > nvars) parse_error(&scan, "literal exceeds declared variable count");
    --variable;
    Symbol value = variables[variable];
    if (negated) {
      if (!negative[variable]) negative[variable] = define(Not, value, value);
      value = negative[variable];
    }
    if (used == capacity) {
      size_t next = capacity ? capacity * 2 : 16;
      require(next > capacity && next <= SIZE_MAX / sizeof(*literals), "clause size overflow");
      Symbol *grown = realloc(literals, next * sizeof(*literals));
      require(grown != NULL, "out of memory for clause");
      literals = grown;
      capacity = next;
    }
    literals[used++] = value;
  }
  if (used) parse_error(&scan, "clause is missing its terminating zero");
  if (clauses_read != nclauses) parse_error(&scan, "fewer clauses than declared");
  Symbol cnf = named_tree(And, clauses, nclauses, True, "cnf", 0);
  free(literals); free(clauses); free(variables); free(negative);
  return cnf;
}

static void usage(FILE *out) {
  fputs("Usage: sat/build-challenge AXIOMS.umd INPUT.cnf CHALLENGE.umd\n"
        "Translate DIMACS to balanced definitions and challenge = not(cnf).\n"
        "Any path may be - for stdin/stdout; at most one input may use stdin.\n", out);
}

int main(int argc, char **argv) {
  if (argc == 2 && (!strcmp(argv[1], "-h") || !strcmp(argv[1], "--help"))) { usage(stdout); return 0; }
  if (argc != 4) { usage(stderr); return EXIT_FAILURE; }
  require(strcmp(argv[1], "-") || strcmp(argv[2], "-"),
          "AXIOMS.umd and INPUT.cnf cannot both be - (stdin)");
  FILE *in = !strcmp(argv[1], "-") ? stdin : cli_fopen(argv[1], "rb");
  if (!in) return EXIT_FAILURE;
  require(load_theorem_snapshot(in, &metadata), "load axiom snapshot");
  require(fgetc(in) == EOF && !ferror(in), "trailing or unreadable axiom data");
  if (in != stdin) require(fclose(in) == 0, "close axiom snapshot");
  for (size_t i = 0; i < metadata.name_count; ++i) {
    const char *name = metadata.names[i].name;
    require(strcmp(name, "cnf") && strcmp(name, "challenge") &&
            !indexed_name(name, "x") && !indexed_name(name, "cl"),
            "axiom snapshot already contains SAT/challenge names");
  }
  And = named("bool.And"); Or = named("bool.Or"); Not = named("bool.Not");
  P0 = named("bool.P0"); P1 = named("bool.P1"); False = named("bool.False"); True = named("bool.True");
  next_theorem = get_thm_used_space();
  if (!next_theorem) next_theorem = 1;

  in = !strcmp(argv[2], "-") ? stdin : cli_fopen(argv[2], "rb");
  if (!in) return EXIT_FAILURE;
  Symbol cnf = read_cnf(in);
  if (in != stdin) require(fclose(in) == 0, "close DIMACS input");
  require(!metadata.roles.challenge,"input already has a challenge");
  label(define(Not, cnf, cnf), "challenge", 0);

  /* Open the output only after parsing succeeds. */
  FILE *out = !strcmp(argv[3], "-") ? stdout : cli_fopen(argv[3], "wb");
  if (!out) return EXIT_FAILURE;
  require(dump_theorem_snapshot_metadata(out, &metadata), "write challenge snapshot");
  require(fflush(out) == 0, "flush challenge output");
  if (out != stdout) require(fclose(out) == 0, "close challenge output");
  free_theorem_metadata(&metadata);
  return 0;
}
