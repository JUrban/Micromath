#define _POSIX_C_SOURCE 200809L
#include "cli-file.h"
#include "prover/core/setup.h"
#include "prover.h"
#include "encoding.h"
#include "prover/logic/bool.h"
#include "prover/core/record.h"
#include "proof-file.h"
#include "text.h"

static size_t nvars;
static signed char *values; /* 0 unspecified (completed with false), +/-1 assigned */
static Theorem *memo;
static Symbol roots[2];
static Theorem truth_not[2], truth_and[2][2], truth_or[2][2];
static size_t evaluated;

static size_t variable(Reader *r, int64_t literal) {
  uint64_t v = literal < 0 ? (uint64_t)-literal : (uint64_t)literal;
  if (!v || v > nvars) fail(r, "literal outside snapshot variable range");
  return (size_t)v - 1;
}

static void read_model(Reader *r) {
  bool status = false, started = false, ended = false;
  char *w;
  while ((w = word(r))) {
    if (ended) fail(r, "data after model terminator");
    if (!strcmp(w, "s") || !strcmp(w, "SAT") || !strcmp(w, "SATISFIABLE")) {
      if (status || started) fail(r, "misplaced or repeated SAT status");
      if (!strcmp(w, "s")) {
        w = word(r);
        if (!w || strcmp(w, "SATISFIABLE")) fail(r, "expected SATISFIABLE status");
      }
      status = true;
      continue;
    }
    if (!strcmp(w, "v")) continue;
    int64_t lit = integer(r, w);
    started = true;
    if (!lit) { ended = true; continue; }
    size_t i = variable(r, lit);
    signed char value = lit > 0 ? 1 : -1;
    if (values[i] && values[i] != value) fail(r, "conflicting assignments");
    values[i] = value;
  }
  if (!ended) fail(r, "model needs a terminating zero");
}

static Symbol assignment_tree(size_t first, size_t count) {
  if (!count) return boolean.False;
  if (count == 1) return values[first] > 0 ? boolean.True : boolean.False;
  size_t left = count / 2 + count % 2;
  Symbol a = assignment_tree(first, left), b = assignment_tree(first + left, count - left);
  return term(boolean.Pair, a, b);
}

static void prepare_tables(void) {
  BoolEvaluation context;
  bool_evaluation_prepare(&context);
  Symbol value[] = {boolean.False, boolean.True};
  for (size_t a = 0; a < 2; ++a) {
    Theorem t = bool_evaluate_with(unary(boolean.Not, value[a]), &context);
    truth_not[a] = proof_as_application(proof_symm(t), boolean.Not, value[a], value[a]);
    for (size_t b = 0; b < 2; ++b) {
      t = bool_evaluate_with(term(boolean.And, value[a], value[b]), &context);
      truth_and[a][b] = proof_as_application(proof_symm(t), boolean.And, value[a], value[b]);
      t = bool_evaluate_with(term(boolean.Or, value[a], value[b]), &context);
      truth_or[a][b] = proof_as_application(proof_symm(t), boolean.Or, value[a], value[b]);
    }
  }
}

/* Return value = s(roots[0],roots[1]). Shared expression/projection nodes are
 * evaluated once. Intermediate proofs live only in this evaluation's scratch
 * scope; they are not permanently reserved. Each Boolean/alias node needs
 * just one SUB2 after its children, using the prepared application table. */
static Theorem evaluate(Symbol s) {
  if (memo[s]) return memo[s];
  ++evaluated;
  if (s <= Y || s == boolean.True || s == boolean.False)
    return memo[s] = proof_app(s, roots[0], roots[1]);
  Theorem d = theory_node(s).definition;
  theory_require(d != 0, "assignment evaluation requires a definition");
  ThmBody h = *get_thm(d);
  Theorem u = evaluate(h.x), v = h.x == h.y ? u : evaluate(h.y), applied;
  Symbol a = get_thm(u)->out, b = get_thm(v)->out;
  if (h.f == boolean.Not || h.f == boolean.And || h.f == boolean.Or) {
    theory_require((a == boolean.True || a == boolean.False) &&
                   (b == boolean.True || b == boolean.False), "Boolean assignment operands");
    size_t x = a == boolean.True, y = b == boolean.True;
    if (h.f == boolean.Not) {
      theory_require(a == b, "diagonal negation");
      applied = truth_not[x];
    } else applied = h.f == boolean.And ? truth_and[x][y] : truth_or[x][y];
  } else {
    theory_require(h.f <= Y || h.f == boolean.P0 || h.f == boolean.P1,
                   "SAT expression operation");
    applied = proof_app(h.f, a, b);
  }
  Theorem result = theory_scratch_reserve(1);
  theory_require(rule_substitute2(d, u, v, applied, result), "assignment evaluation");
  return memo[s] = result;
}

int main(int argc, char **argv) {
  bool raw = argc == 5 && !strcmp(argv[4], "--raw");
  if (argc != 4 && !raw) {
    fputs("Usage: sat/disprove-model CHALLENGE.umd MODEL SOLUTION.ump[.zst] [--raw]\n", stderr);
    return EXIT_FAILURE;
  }
  SatClauses s;
  sat_prover_load(argv[1], &s);
  theory_report_slots("input",0);
  SatEncoding encoding;
  const char *error;
  bool decoded = sat_encoding_read(&s, &encoding, &error);
  theory_require(decoded, error);
  nvars = encoding.nvars;
  values = alloc(nvars, sizeof(*values));
  size_t left = nvars / 2 + nvars % 2;
  Reader model = {.path = argv[2]};
  model.f = !strcmp(model.path, "-") ? stdin : cli_fopen(model.path, "rb");
  if (!model.f) return EXIT_FAILURE;
  read_model(&model);
  size_t assigned = 0;
  for (size_t i = 0; i < nvars; ++i) assigned += values[i] != 0;
  for (size_t i = 0; i < s.count; ++i) {
    SatClauseLiterals clause = encoding.clauses[i];
    bool satisfied = false;
    for (size_t j = 0; j < clause.count; ++j) {
      int64_t lit = clause.literals[j];
      bool positive = values[variable(&model, lit)] > 0;
      satisfied |= positive == (lit > 0);
    }
    if (!satisfied) {
      fprintf(stderr, "Model falsifies clause %zu (unassigned variables default to false)\n", i + 1);
      return EXIT_FAILURE;
    }
  }
  theory_require(fclose(model.f) == 0, "close model input");
  ProofFile output;
  FILE *out = proof_file_open(&output, argv[3], true);
  if (!out) return EXIT_FAILURE;
  theory_require(raw ? record_proof_begin_raw(out) : record_proof_begin(out), "record assignment disproof");
  axioms_prove_bool_metadata();
  prepare_tables();
  theory_report_slots("library",0);
  uint64_t prepared = record_proof_input_steps();
  roots[0] = assignment_tree(0, left);
  roots[1] = assignment_tree(left, nvars - left);
  memo = alloc((size_t)s.last_symbol + 1, sizeof(*memo));
  Symbol challenge;
  theory_require(theorem_metadata_symbol(&s.metadata, "challenge", &challenge), "challenge name");
  ThmBody result = *get_thm(evaluate(challenge));
  theory_report_slots("model-end",0);
  theory_require(result.out == boolean.False && result.f == challenge &&
                 result.x == roots[0] && result.y == roots[1], "final SAT disproof");
  bool finished = record_proof_end(), closed = proof_file_close(&output);
  theory_require(finished && closed, "finish assignment disproof");
  fprintf(stderr, "Model assigns %zu/%zu variables; evaluated %zu shared nodes\n"
          "Preparation %" PRIu64 ", assignment/evaluation %" PRIu64 " kernel calls; exported %" PRIu64 " of %" PRIu64 " kernel steps\n",
          assigned, nvars, evaluated, prepared, record_proof_input_steps() - prepared,
          record_proof_steps(), record_proof_input_steps());
  free(model.line); free(values); free(memo); sat_encoding_free(&encoding); sat_clauses_free(&s);
  return 0;
}
