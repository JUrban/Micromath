# Micromath: build the programs used in README.md.
.DEFAULT_GOAL := all
CC = gcc
CFLAGS ?= -O2 -g -Wall -Wextra
CPPFLAGS += -I. -Isat

PROGRAMS := definitions/number-demo prover/prove-rationals definitions/build-rational-challenge definitions/build-arithmetic-challenge prover/prove-arithmetic  prover/prove-set-theory definitions/build-set-theory-challenge build-axioms print-dump definitions/build-cantor-bernstein-challenge prover/prove-cantor-bernstein check-solution proof-slots \
    sat/build-challenge sat/prove-lrat sat/disprove-model smt/build-challenge smt/build-lra-challenge smt/build-lia-challenge smt/prove-lra smt/prove-lia smt/check-conflicts smt/prove-cnf smt/prove-conflicts smt/prove-lrat tptp/build-challenge tptp/preprocess tptp/prove-ir

# Jordan statement bodies compile independently of the ordered registry.
JORDAN_DEFINITIONS = build/definitions/jordan.o $(patsubst %.c,build/%.o,$(wildcard definitions/jordan/*.c))
GRAPH_DRAWING_DEFINITIONS = build/definitions/graphs.o build/definitions/graph-paths.o build/definitions/four-color/four-color.o

DEFINITION_CORE = build/definitions/definition.o build/definitions/auxiliary.o
DEFINITIONS = $(DEFINITION_CORE) build/definitions/functions.o build/definitions/cantor-bernstein.o build/definitions/set-theory.o build/definitions/cardinals.o build/definitions/arithmetic.o build/definitions/numerals.o build/definitions/pairs.o build/definitions/rationals.o

PROGRAMS += definitions/build-universe-challenge prover/prove-universes definitions/build-number-sets
PROGRAMS += definitions/build-real-challenge definitions/build-complex-challenge prover/prove-reals prover/prove-complex
PROGRAMS += prover/prove-topology definitions/build-jordan-challenge
PROGRAMS += definitions/build-list-challenge prover/prove-lists
PROGRAMS += definitions/four-color/build-challenge
PROGRAMS += definitions/build-four-color-finitary-challenge prover/prove-four-color-finitary
PROGRAMS += definitions/build-cardinal-challenge
PROGRAMS += prover/prove-cardinals definitions/build-rank-challenge prover/prove-ranks

BOOLEAN = $(DEFINITION_CORE) build/prover/core/definition-state.o build/prover/core/library.o build/theorem-dump.o build/snapshot.o build/prover/core/lemma-store.o build/prover/core/load-axioms.o build/prover/core/state.o \
    build/kernel.o build/axiom-declarations.o build/axioms.o build/prover/core/theory.o \
    build/prover/core/cache.o build/prover/core/profile.o build/prover/core/recipes.o \
    build/prover/core/constants.o build/prover/core/setup-bool.o build/prover/logic/bool.o build/prover/logic/meet.o build/prover/logic/signed.o build/prover/logic/boolean-prover.o
BOOTSTRAP = $(BOOLEAN) build/prover/core/recipes-standard.o build/prover/core/setup.o \
    build/prover/logic/ctx.o build/prover/logic/ite.o
COMMON = $(BOOTSTRAP) build/prover/logic/eq.o build/prover/logic/meet-equality.o build/prover/logic/meet-quant.o build/prover/logic/quant.o build/prover/logic/binder.o \
    build/prover/sets/basic.o build/prover/sets/context.o build/prover/logic/guarded.o \
    build/prover/logic/fol.o build/prover/logic/ite-rewrite.o build/prover/sets/graphs.o build/prover/sets/algebra.o build/prover/sets/pairs.o build/definitions/pairs.o build/definitions/functions.o

# The LRAT engine is compiled as modules; no implementation-file includes.
SAT_LRAT = build/sat/lrat.o build/sat/lrat-options.o build/sat/lrat-plan.o \
    build/sat/lrat-signed.o build/sat/filter-algebra.o build/sat/filter-small.o \
    build/sat/filter-input.o build/sat/filter-replay.o

# Only proof-generating programs intercept kernel calls for recording.
RECORD_CALLS = new_node_opaque new_node_def rule_proj1 rule_proj2 rule_refl rule_substitute1 rule_substitute2 _set_thm
RECORD_FLAGS = $(foreach call,$(RECORD_CALLS),-Wl,--wrap=$(call))

.PHONY: all clean
all: $(PROGRAMS)

# Track actual compilation options, including per-family debug builds.
include tools/build-flags.mk

# Keep object/dependency files out of the source directories.
build/%.o: %.c build/.compile-flags
	@mkdir -p $(@D)
	$(CC) $(CPPFLAGS) $(CFLAGS) -MMD -MP -c $< -o $@

build/%.o: %.cpp build/.compile-flags
	@mkdir -p $(@D)
	$(CXX) $(CPPFLAGS) $(CFLAGS) -std=c++17 -MMD -MP -c $< -o $@

build-axioms: build/kernel.o build/axiom-declarations.o build/axioms.o \
    build/theorem-dump.o build/snapshot.o build/build-axioms.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

print-dump: build/print-context.o build/print-numerals.o build/kernel.o build/theorem-dump.o build/snapshot.o build/print-dump.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

definitions/number-demo: build/kernel.o build/theorem-dump.o build/snapshot.o $(DEFINITION_CORE) \
    build/definitions/functions.o build/definitions/set-theory.o build/definitions/pairs.o build/definitions/arithmetic.o \
    build/definitions/numerals.o build/definitions/number-demo.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

definitions/build-cantor-bernstein-challenge: build/kernel.o build/theorem-dump.o build/snapshot.o $(DEFINITIONS) build/definitions/build-cantor-bernstein-challenge.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

sat/build-challenge: build/kernel.o build/theorem-dump.o build/snapshot.o build/sat/build-challenge.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

smt/build-challenge: build/kernel.o build/theorem-dump.o build/snapshot.o build/smt/build-challenge.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

tptp/build-challenge: build/kernel.o build/theorem-dump.o build/snapshot.o $(DEFINITION_CORE) \
    build/tptp/problem.o build/tptp/encoding.o build/tptp/build-challenge.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

tptp/preprocess: $(COMMON) build/tptp/preprocess.o build/tptp/guard-elimination.o build/tptp/preprocess-main.o \
    build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

TPTP_REPLAY = build/tptp/replay.o build/tptp/replay-terms.o build/tptp/replay-formulas.o build/tptp/replay-clauses.o build/tptp/replay-eval.o build/tptp/replay-equality.o build/tptp/replay-records.o build/tptp/replay-callbacks.o

TPTP_ENGINE = build/tptp/formula-order.o build/tptp/proof-forms.o $(COMMON) build/tptp/preprocess.o build/tptp/guard-elimination.o build/tptp/ir.o build/tptp/term-layout.o build/tptp/split-guards.o build/tptp/extra-model.o build/tptp/model-substitution.o build/tptp/avatar-plan.o $(TPTP_REPLAY) \
    build/proof-stream.o build/prover/core/export.o build/prover/core/record.o

tptp/prove-ir: $(TPTP_ENGINE) build/tptp/prove-ir.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

smt/build-lra-challenge: build/kernel.o build/theorem-dump.o build/snapshot.o $(DEFINITIONS) build/smt/lra-encoding.o build/smt/build-lra-challenge.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

smt/check-conflicts: build/smt/primo.o build/smt/congruence.o build/smt/check-conflicts.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

smt/prove-cnf: build/smt/primo.o build/smt/congruence.o build/smt/abstraction.o build/smt/prove-cnf.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

smt/prove-conflicts: $(COMMON) build/smt/primo.o build/smt/congruence.o build/smt/proving-conflicts.o build/smt/prove-conflicts.o \
    build/theorem-dump.o build/snapshot.o build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

smt/prove-lrat: $(COMMON) build/smt/primo.o build/smt/congruence.o build/smt/abstraction.o \
    build/smt/proving-conflicts.o build/smt/prove-lrat.o build/sat/clauses.o build/sat/proving-clauses.o \
    build/sat/equality.o $(SAT_LRAT) build/theorem-dump.o build/snapshot.o build/proof-stream.o \
    build/prover/core/export.o build/prover/core/record.o build/proof-file.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

sat/prove-lrat: build/sat/encoding.o $(BOOLEAN) build/theorem-dump.o build/snapshot.o build/proof-stream.o \
    build/prover/core/export.o build/prover/core/record.o build/sat/clauses.o build/sat/prover.o \
    build/sat/proving-clauses.o build/sat/equality.o $(SAT_LRAT) build/sat/prove-lrat.o build/proof-file.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

sat/disprove-model: build/sat/encoding.o $(BOOLEAN) build/theorem-dump.o build/snapshot.o build/proof-stream.o \
    build/prover/core/export.o build/prover/core/record.o build/proof-file.o build/sat/clauses.o \
    build/sat/prover.o build/sat/disprove-model.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

check-solution: build/kernel.o build/snapshot.o build/proof-stream.o build/check-solution.o \
    build/proof-file.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

proof-slots: build/kernel.o build/proof-stream.o build/proof-file.o build/proof-slots.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

prover/prove-cantor-bernstein: $(COMMON) $(DEFINITIONS) build/prover/core/definition-state.o build/prover/cantor-bernstein/theorem.o build/prover/cantor-bernstein/construction.o \
    build/prover/cantor-bernstein/graph.o build/prover/cantor-bernstein/functions.o \
    build/prover/cantor-bernstein/function-form.o build/prover/cantor-bernstein/preimage-fixed.o \
    build/prover/cantor-bernstein/preimage.o build/theorem-dump.o build/snapshot.o build/proof-stream.o \
    build/prover/core/export.o build/prover/core/record.o build/prover/prove-cantor-bernstein.o \
    build/proof-file.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

include tests/Makefile

-include $(wildcard build/*.d build/prover/*.d build/prover/*/*.d build/prover/*/*/*.d build/sat/*.d build/smt/*.d build/tptp/*.d build/definitions/*.d build/definitions/*/*.d build/tests/*.d build/tests/sat/*.d build/tests/smt/*.d build/tests/tptp/*.d build/tests/support/*.d)

# User-generated .umd/.ump files and the local solver checkout are preserved.
clean:
	rm -rf build
	rm -f $(PROGRAMS)

# The same printer core is exercised directly by the C regression tests.
build/print-dump-library.o: print-dump.c print-dump.h theorem-dump.h build/.compile-flags
	@mkdir -p $(@D)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DPRINT_DUMP_LIBRARY -MMD -MP -c $< -o $@

prover/prove-cardinals: $(COMMON) $(DEFINITIONS) build/prover/sets/theorems.o build/prover/arithmetic/theorems.o build/prover/sets/cardinals.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o build/prover/core/theory-cli.o build/prover/prove-cardinals.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

definitions/build-cardinal-challenge: build/kernel.o build/theorem-dump.o build/snapshot.o $(DEFINITION_CORE) build/definitions/functions.o build/definitions/set-theory.o build/definitions/pairs.o build/definitions/cardinals.o build/definitions/arithmetic.o build/definitions/challenge-cli.o build/definitions/build-cardinal-challenge.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

definitions/build-set-theory-challenge: build/kernel.o build/theorem-dump.o build/snapshot.o $(DEFINITIONS) build/definitions/challenge-cli.o build/definitions/build-set-theory-challenge.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

prover/prove-set-theory: $(COMMON) $(DEFINITIONS) build/prover/sets/theorems.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o build/prover/core/theory-cli.o build/prover/prove-set-theory.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

definitions/build-arithmetic-challenge: build/kernel.o build/theorem-dump.o build/snapshot.o $(DEFINITIONS) build/definitions/challenge-cli.o build/definitions/build-arithmetic-challenge.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

prover/prove-arithmetic: $(COMMON) $(DEFINITIONS) build/prover/sets/theorems.o build/prover/arithmetic/theorems.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o build/prover/core/theory-cli.o build/prover/prove-arithmetic.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

definitions/build-rational-challenge: build/kernel.o build/theorem-dump.o build/snapshot.o $(DEFINITIONS) build/definitions/challenge-cli.o build/definitions/build-rational-challenge.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

prover/prove-rationals: $(COMMON) $(DEFINITIONS) build/prover/sets/theorems.o build/prover/arithmetic/theorems.o build/prover/rationals/theorems.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o build/prover/core/theory-cli.o build/prover/prove-rationals.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -lgmp -o $@

smt/prove-lra: $(COMMON) $(DEFINITIONS) build/prover/sets/theorems.o build/prover/arithmetic/theorems.o build/prover/rationals/theorems.o build/smt/lra-encoding.o build/smt/lra-certificate.o build/smt/lra-normalize.o build/smt/linear-normalize.o build/smt/lra-conflicts.o build/smt/assumptions.o build/smt/lra-boolean.o build/smt/lra-bridges.o build/smt/linear-bridges.o build/smt/prove-lra.o build/sat/clauses.o build/sat/proving-clauses.o build/sat/equality.o $(SAT_LRAT) build/proof-stream.o build/prover/core/export.o build/prover/core/record.o build/proof-file.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -lgmp -o $@

# The two arithmetic domains share the SMT parser and challenge builder.
build/smt/build-lia-challenge.o: smt/build-lra-challenge.c build/.compile-flags
	@mkdir -p $(@D)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DMICROMATH_LIA -MMD -MP -c $< -o $@
smt/build-lia-challenge: build/kernel.o build/theorem-dump.o build/snapshot.o $(DEFINITIONS) build/smt/lra-encoding.o build/smt/build-lia-challenge.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/smt/prove-lia.o: smt/prove-lra.c build/.compile-flags
	@mkdir -p $(@D)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DMICROMATH_LIA -MMD -MP -c $< -o $@
smt/prove-lia: $(COMMON) $(DEFINITIONS) build/prover/sets/theorems.o build/prover/arithmetic/theorems.o build/smt/lra-encoding.o build/smt/lia-certificate.o build/smt/lia-normalize.o build/smt/linear-normalize.o build/smt/lia-conflicts.o build/smt/assumptions.o build/smt/lra-boolean.o build/smt/linear-bridges.o build/smt/prove-lia.o build/sat/clauses.o build/sat/proving-clauses.o build/sat/equality.o $(SAT_LRAT) build/proof-stream.o build/prover/core/export.o build/prover/core/record.o build/proof-file.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -lgmp -o $@

definitions/build-rank-challenge: build/kernel.o build/theorem-dump.o build/snapshot.o $(DEFINITION_CORE) build/definitions/functions.o build/definitions/set-theory.o build/definitions/pairs.o build/definitions/ranks.o build/definitions/challenge-cli.o build/definitions/build-rank-challenge.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

prover/prove-ranks: $(COMMON) $(DEFINITIONS) build/definitions/ranks.o build/prover/sets/theorems.o build/prover/sets/ranks.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o build/prover/core/theory-cli.o build/prover/prove-ranks.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

definitions/build-universe-challenge: build/kernel.o build/theorem-dump.o build/snapshot.o $(DEFINITION_CORE) build/definitions/functions.o build/definitions/set-theory.o build/definitions/pairs.o build/definitions/cardinals.o build/definitions/arithmetic.o build/definitions/numerals.o build/definitions/ranks.o build/definitions/universes.o build/definitions/challenge-cli.o build/definitions/build-universe-challenge.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

prover/prove-universes: $(COMMON) $(DEFINITIONS) build/definitions/ranks.o build/definitions/universes.o build/prover/sets/theorems.o build/prover/sets/cardinals.o build/prover/sets/ranks.o build/prover/sets/universe-index.o build/prover/arithmetic/theorems.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o build/prover/core/theory-cli.o build/prover/prove-universes.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

.PHONY: check-universe-index
check-universe-index: definitions/build-number-sets build-axioms print-dump check-solution definitions/build-universe-challenge prover/prove-universes definitions/build-rank-challenge prover/prove-ranks definitions/build-cardinal-challenge prover/prove-cardinals
	python3 tests/test-universes.py

definitions/build-number-sets: build/kernel.o build/theorem-dump.o build/snapshot.o $(DEFINITIONS) build/definitions/ranks.o build/definitions/universes.o build/definitions/number-sets.o build/definitions/build-number-sets.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

# Real/complex challenge construction uses definitions only, never prover code.
CONTINUUM_DEFINITIONS = $(DEFINITIONS) build/definitions/ranks.o build/definitions/universes.o build/definitions/number-sets.o build/definitions/reals.o
definitions/build-real-challenge: build/kernel.o build/theorem-dump.o build/snapshot.o $(CONTINUUM_DEFINITIONS) build/definitions/arithmetic-notation.o build/definitions/challenge-cli.o build/definitions/build-real-challenge.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ $(LDLIBS) -o $@
definitions/build-complex-challenge: build/kernel.o build/theorem-dump.o build/snapshot.o $(CONTINUUM_DEFINITIONS) build/definitions/complex.o build/definitions/arithmetic-notation.o build/definitions/challenge-cli.o build/definitions/build-complex-challenge.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ $(LDLIBS) -o $@

.PHONY: check-real-complex-definitions
check-real-complex-definitions: build-axioms print-dump definitions/build-real-challenge definitions/build-complex-challenge
	python3 tests/test-real-complex-definitions.py
check: check-real-complex-definitions

prover/prove-reals: $(COMMON) $(CONTINUUM_DEFINITIONS) build/prover/sets/cardinals.o build/prover/sets/ranks.o build/prover/sets/universe-index.o build/prover/sets/number-sets.o build/prover/sets/theorems.o build/prover/arithmetic/theorems.o build/prover/rationals/theorems.o build/prover/sets/regularity.o build/prover/reals/theorems.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o build/prover/core/theory-cli.o build/prover/prove-reals.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -lgmp -o $@

prover/prove-complex: $(COMMON) $(CONTINUUM_DEFINITIONS) build/prover/sets/cardinals.o build/prover/sets/ranks.o build/prover/sets/universe-index.o build/prover/sets/number-sets.o build/prover/sets/theorems.o build/prover/arithmetic/theorems.o build/prover/rationals/theorems.o build/prover/sets/regularity.o build/prover/reals/theorems.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o build/prover/core/theory-cli.o build/prover/prove-complex.o build/definitions/complex.o build/prover/complex/theorems.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -lgmp -o $@

.PHONY: check-reals
check-reals: definitions/build-universe-challenge prover/prove-universes definitions/build-rank-challenge prover/prove-ranks build-axioms definitions/build-real-challenge prover/prove-reals definitions/build-rational-challenge prover/prove-rationals check-solution
	python3 tests/test-reals.py
check: check-reals

.PHONY: check-complex
check-complex: build-axioms definitions/build-complex-challenge prover/prove-complex definitions/build-real-challenge prover/prove-reals check-solution
	python3 tests/test-complex.py
check: check-complex

# Topology/Jordan challenge construction stays independent of prover code.
definitions/build-jordan-challenge: build/definitions/lists.o build/kernel.o build/theorem-dump.o build/snapshot.o $(CONTINUUM_DEFINITIONS) build/definitions/complex.o build/definitions/plane-topology.o build/definitions/rectilinear.o build/definitions/grid.o $(JORDAN_DEFINITIONS) $(GRAPH_DRAWING_DEFINITIONS) build/definitions/arithmetic-notation.o build/definitions/challenge-cli.o build/definitions/build-jordan-challenge.o
	$(CC) $(CFLAGS) $^ -o $@

build/four-color/check-scans: $(COMMON) $(DEFINITIONS) build/definitions/cardinals.o build/prover/sets/cardinals.o build/prover/sets/theorems.o build/prover/arithmetic/theorems.o build/prover/lists/theorems.o build/definitions/lists.o build/definitions/graphs.o build/definitions/four-color/scans.o build/prover/four-color/scans.o build/prover/four-color/check-scans.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/four-color/check-compatibility: $(COMMON) $(DEFINITIONS) build/definitions/cardinals.o build/prover/sets/cardinals.o build/prover/sets/theorems.o build/prover/arithmetic/theorems.o build/prover/lists/theorems.o build/definitions/lists.o build/definitions/graphs.o build/definitions/four-color/scans.o build/prover/four-color/scans.o build/definitions/four-color/compatibility.o build/prover/four-color/compatibility.o build/prover/four-color/check-compatibility.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/four-color/check-observations: $(COMMON) $(DEFINITIONS) build/definitions/cardinals.o build/prover/sets/cardinals.o build/prover/sets/theorems.o build/prover/arithmetic/theorems.o build/prover/lists/theorems.o build/definitions/lists.o build/definitions/graphs.o build/definitions/four-color/scans.o build/prover/four-color/scans.o build/definitions/four-color/observations.o build/prover/four-color/observations.o build/prover/four-color/check-observations.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/four-color/check-covers: $(COMMON) $(DEFINITIONS) build/definitions/lists.o build/definitions/graphs.o build/definitions/four-color/covers.o build/prover/four-color/covers.o build/prover/four-color/check-covers.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o
	@mkdir -p $(@D)
	$(CXX) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/four-color/check-flips: $(COMMON) $(DEFINITIONS) build/definitions/cardinals.o build/prover/sets/cardinals.o build/prover/sets/theorems.o build/prover/arithmetic/theorems.o build/prover/lists/theorems.o build/definitions/lists.o build/definitions/graphs.o build/definitions/four-color/scans.o build/prover/four-color/scans.o build/definitions/four-color/flips.o build/prover/four-color/flips.o build/prover/four-color/experiment/check-flips.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/four-color/check-flips: build/prover/four-color/program-laws.o

check-four-color-flip-schemas: build/four-color/check-flips build/four-color/flip-certificate build/four-color/independent-check build-axioms check-solution
	python3 tests/test-four-color-flip-schemas.py

check-four-color-compatibility: build/four-color/check-compatibility build/four-color/flip-certificate build/four-color/independent-check build-axioms print-dump check-solution sat/cadical/build/cadical
	python3 tests/test-four-color-compatibility.py
.PHONY: check-four-color-compatibility
check: check-four-color-compatibility

check-four-color-observations: build/four-color/check-observations build/four-color/flip-certificate build/four-color/independent-check build-axioms print-dump check-solution sat/cadical/build/cadical
	python3 tests/test-four-color-observations.py
.PHONY: check-four-color-observations
check: check-four-color-observations

check-four-color-covers: build/four-color/check-covers build/four-color/flip-certificate build/four-color/independent-check build-axioms print-dump check-solution sat/cadical/build/cadical
	python3 tests/test-four-color-covers.py
.PHONY: check-four-color-covers
check: check-four-color-covers

check-four-color-structure:
	python3 tests/test-four-color-structure.py
.PHONY: check-four-color-structure
check: check-four-color-structure

check-four-color-extension: build/four-color/flip-certificate build/four-color/independent-check build-axioms check-solution sat/cadical/build/cadical
	python3 tests/test-four-color-extension.py
.PHONY: check-four-color-extension
check: check-four-color-extension

check-four-color-sharing: four-color-replay-tools
	python3 tests/test-four-color-sharing.py
.PHONY: check-four-color-sharing
check: check-four-color-sharing

check-four-color-parallel: four-color-replay-tools
	python3 tests/test-four-color-parallel.py
.PHONY: check-four-color-parallel
check: check-four-color-parallel

check-four-color-diagram-selection: build/four-color/flip-certificate build/four-color/independent-check check-solution sat/cadical/build/cadical
	python3 tests/test-four-color-diagram-selection.py
.PHONY: check-four-color-diagram-selection
check: check-four-color-diagram-selection

check-four-color-scans: build/four-color/check-scans build/four-color/flip-certificate build/four-color/independent-check build-axioms print-dump check-solution
	python3 tests/test-four-color-scans.py
.PHONY: check-four-color-scans check-four-color-flip-schemas
check: check-four-color-scans check-four-color-flip-schemas

# General finite graphs and plane embeddings: definitions only, no prover link.
FOUR_COLOR_STRUCTURAL_PROOFS = build/prover/four-color/experiment/ground-table-rules.o build/prover/four-color/bulk-readback.o build/prover/four-color/bulk-recursion.o build/prover/four-color/reindex-proofs.o build/prover/four-color/range-query-proofs.o build/prover/four-color/summary-query-proofs.o build/prover/four-color/list-equality-laws.o build/prover/four-color/intersection-laws.o build/prover/four-color/range-laws.o build/prover/four-color/count-laws.o build/prover/four-color/index-laws.o build/prover/four-color/arithmetic-laws.o build/prover/four-color/scalar-laws.o build/prover/four-color/bit-order.o build/prover/four-color/order-laws.o build/prover/four-color/model-laws.o build/prover/four-color/query-laws.o build/prover/four-color/summary-laws.o build/prover/four-color/list-map-laws.o build/prover/four-color/bulk-laws.o build/prover/four-color/structural-laws.o build/prover/lists/theorems.o build/prover/sets/theorems.o build/prover/sets/cardinals.o build/prover/arithmetic/theorems.o build/definitions/numerals.o
FOUR_COLOR_FINITARY_DEFINITIONS = build/definitions/boolean-support.o build/definitions/four-color/encoding.o build/definitions/four-color/bulk-tables.o build/definitions/four-color/structure.o build/definitions/four-color/ordered-trees.o build/definitions/four-color/embedding.o build/definitions/four-color/contracts.o build/definitions/four-color/flips.o build/definitions/four-color/scans.o build/definitions/four-color/matching-code.o build/definitions/four-color/decoded.o build/definitions/four-color/witnesses.o build/definitions/four-color/masks.o build/definitions/four-color/interpreters.o build/definitions/four-color/maps.o build/definitions/four-color/words.o build/definitions/four-color/diagrams.o build/definitions/four-color/finitary-challenges.o
FOUR_COLOR_FINITARY_BASE = build/definitions/pairs.o $(DEFINITION_CORE) build/definitions/functions.o build/definitions/set-theory.o build/definitions/cardinals.o build/definitions/arithmetic.o build/definitions/lists.o build/definitions/graphs.o
FOUR_COLOR_FINITARY_DEFINITIONS += build/definitions/four-color/snip.o build/definitions/four-color/sew.o build/definitions/four-color/replacements.o
FOUR_COLOR_FINITARY_DEFINITIONS += build/definitions/four-color/spoke.o
FOUR_COLOR_FINITARY_DEFINITIONS += build/definitions/four-color/occurrence-cone.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/definitions/boolean-support.o build/prover/four-color/color-words.o build/prover/four-color/support-coloring.o build/prover/sets/boolean-support.o build/prover/four-color/trace-laws.o build/prover/four-color/program-laws.o build/prover/four-color/interpreter-laws.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/trace-simulation.o build/prover/four-color/path-trace.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/theorems.o build/prover/four-color/contracts.o build/prover/four-color/embedding.o build/prover/four-color/kempe.o build/prover/four-color/matchings.o build/prover/four-color/color-constraints.o build/prover/four-color/color-bits.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/scan-witness.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/orbits.o build/prover/four-color/map-foundation.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/map-transport.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/map-coloring.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/graphs/chromatic-bound.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/occurrence-cone.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/map-geometry.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/map-mirror.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/ring-indices.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/ring-mirror.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/rlink-reversal.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/ring-rotation.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/reflection-native.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/embedding-mirror.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/embedding-transport.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/embedding-occurrence.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/embedding-extension.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/embedding-patch.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/embedding-cotrace.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/embedding-diagram.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/occurrence-transport.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/contract-edge.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/contract-lift.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/contract-endpoints.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/walkup-face-surgery.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/embedding-perimeter.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/patch.o build/prover/four-color/replacements.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/patch-coloring.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/patch-restriction.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/patch-trace.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/permutation-skip.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/walkup.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/walkup-count.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/swap-orbits.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/walkup-components.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/walkup-component-count.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/walkup-euler.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/walkup-planarity.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/cyclic-planarity.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/paired-walkup.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/ring-reroot.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/orbit-three.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/perimeter-path.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/paired-perimeter.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/paired-coloring.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/paired-trace.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/walkup-path.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/three-dart-map.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/moebius-path.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/counterexample-sizes.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/map-restriction.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/map-suppress-two.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/trace-family.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/snip-region.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/spoke.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/rlink-path.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/rlink-simple.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/map-face-coloring.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/palette.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/palette-trace.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/palette-order.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/observation-word.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/observation-exclusion.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/mask-laws.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/mask-action.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/mask-program.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/mask-program-cons.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/mask-program-view.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/mask-program-rows.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/mask-program-advance.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/mask-program-emit.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/mask-program-action.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/predecessor-laws.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/matching-folds.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/matching-choices.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/matching-weights.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/matching-reflection.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/sufficient-laws.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/mask-trace.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/counted-trace.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/mask-index.o
FOUR_COLOR_FINITARY_DEFINITIONS += build/definitions/four-color/color-constraints.o
FOUR_COLOR_FINITARY_DEFINITIONS += build/definitions/four-color/color-bits.o
FOUR_COLOR_FINITARY_DEFINITIONS += build/definitions/four-color/semantic-input.o
FOUR_COLOR_FINITARY_DEFINITIONS += build/definitions/four-color/boundary-input.o
FOUR_COLOR_FINITARY_DEFINITIONS += build/definitions/four-color/exclusion.o build/definitions/four-color/occurrence-input.o
FOUR_COLOR_FINITARY_DEFINITIONS += build/definitions/four-color/reflection.o
FOUR_COLOR_FINITARY_DEFINITIONS += build/definitions/four-color/patch.o
FOUR_COLOR_FINITARY_DEFINITIONS += build/definitions/four-color/walkup.o
FOUR_COLOR_FINITARY_DEFINITIONS += build/definitions/four-color/parts.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/degree-ranges.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/semantic-bounds.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/part-fit.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/part-map.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/discharge-count.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/local-fit-count.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/semantic-pointwise.o build/prover/four-color/semantic-refinement.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/semantic-charge.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/semantic-exclusions.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/quiz-geometry.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/quiz-support.o
FOUR_COLOR_FINITARY_DEFINITIONS += build/definitions/four-color/quiz-support.o
FOUR_COLOR_FINITARY_DEFINITIONS += build/definitions/four-color/semantic-rules.o build/definitions/four-color/scalar-bound.o build/definitions/four-color/scalar-count.o
FOUR_COLOR_FINITARY_DEFINITIONS += build/definitions/four-color/quiz-geometry.o
FOUR_COLOR_FINITARY_DEFINITIONS += $(patsubst %,build/definitions/four-color/%.o,source-bound uniform-bound presentation-root assembly)
FOUR_COLOR_FINITARY_DEFINITIONS += build/definitions/four-color/charge-total.o
FOUR_COLOR_FINITARY_DEFINITIONS += $(patsubst %,build/definitions/four-color/%.o,presentation-logic presentation-scope presentation part-split hubcap hubcap-assembly discharge-score semantic-bound local-bound guarded-bound quiz quiz-match discharge discharge-catalog discharge-fit part-map)
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/presentation-logic.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/assembly-logic.o build/prover/four-color/euler-charge.o
FOUR_COLOR_STRUCTURAL_PROOFS += build/prover/four-color/charge-total.o
definitions/build-four-color-finitary-challenge: build/kernel.o build/theorem-dump.o build/snapshot.o build/axioms.o build/axiom-declarations.o $(FOUR_COLOR_FINITARY_BASE) $(FOUR_COLOR_FINITARY_DEFINITIONS) build/definitions/numerals.o build/definitions/four-color/clean-challenge.o build/definitions/challenge-cli.o build/definitions/build-four-color-finitary-challenge.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

prover/prove-four-color-finitary: $(FOUR_COLOR_STRUCTURAL_PROOFS) $(COMMON) $(FOUR_COLOR_FINITARY_BASE) $(FOUR_COLOR_FINITARY_DEFINITIONS) build/prover/four-color/theorems.o build/prover/four-color/contracts.o build/prover/four-color/embedding.o build/prover/four-color/kempe.o build/prover/four-color/matchings.o build/definitions/numerals.o build/prover/sets/theorems.o build/prover/sets/cardinals.o build/prover/arithmetic/theorems.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o build/prover/core/theory-cli.o build/prover/prove-four-color-finitary.o
	$(CXX) $(CXXFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

.PHONY: check-four-color-finitary
check-four-color-finitary: definitions/build-list-challenge prover/prove-lists definitions/build-cardinal-challenge prover/prove-cardinals definitions/build-four-color-finitary-challenge prover/prove-four-color-finitary build-axioms print-dump check-solution build/four-color/independent-check
	python3 tests/test-four-color-finitary.py
check: check-four-color-finitary

definitions/four-color/build-challenge: build/kernel.o build/theorem-dump.o build/snapshot.o $(CONTINUUM_DEFINITIONS) build/definitions/complex.o build/definitions/plane-topology.o build/definitions/graphs.o build/definitions/four-color/four-color.o build/definitions/arithmetic-notation.o build/definitions/challenge-cli.o build/definitions/four-color/build-challenge.o build/definitions/four-color/topological-audit.o build/axioms.o build/axiom-declarations.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/tests/test-graph-definitions: build/kernel.o build/theorem-dump.o build/snapshot.o $(DEFINITION_CORE) build/definitions/functions.o build/definitions/set-theory.o build/definitions/pairs.o build/definitions/cardinals.o build/definitions/arithmetic.o build/definitions/graphs.o build/tests/test-graph-definitions.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

.PHONY: check-four-color-definitions
check-four-color-definitions: definitions/four-color/build-challenge build/tests/test-graph-definitions build-axioms print-dump
	python3 tests/test-four-color-definitions.py
check: check-four-color-definitions

# Untrusted four-color finite-computation pilot; deliberately no prover/kernel link.
build/four-color/pilot: $(patsubst %.c,build/%.o,$(wildcard prover/four-color/pilot/*.c))
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/four-color/coverage-experiment: $(BOOLEAN) build/prover/four-color/experiment/coverage.o build/prover/four-color/experiment/direct.o \
    build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/four-color/bulk: build/prover/four-color/experiment/bulk.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/four-color/kempe-certificate: $(BOOLEAN) build/prover/four-color/experiment/kempe-certificate.o \
    build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/prover/four-color/experiment/flip-certificate.o: prover/four-color/experiment/flip-certificate.cpp build/.compile-flags
	@mkdir -p $(@D)
	$(CXX) $(CPPFLAGS) $(CFLAGS) -std=c++17 -MMD -MP -c $< -o $@

build/prover/four-color/experiment/diagram-certificate.o: prover/four-color/experiment/diagram-certificate.cpp build/.compile-flags
	@mkdir -p $(@D)
	$(CXX) $(CPPFLAGS) $(CFLAGS) -std=c++17 -MMD -MP -c $< -o $@

build/four-color/flip-certificate: build/prover/four-color/input-compiler.o build/prover/four-color/bit-tuple.o build/definitions/four-color/diagram-input.o build/prover/four-color/diagram-input.o build/definitions/four-color/finitary-challenges.o $(COMMON) $(DEFINITIONS) build/definitions/cardinals.o build/definitions/lists.o build/prover/sets/cardinals.o build/prover/sets/theorems.o build/prover/arithmetic/theorems.o build/prover/lists/theorems.o build/definitions/four-color/scans.o build/prover/four-color/scans.o build/definitions/four-color/flips.o build/prover/four-color/flips.o build/definitions/four-color/compatibility.o build/prover/four-color/compatibility.o build/definitions/four-color/observations.o build/prover/four-color/observations.o build/definitions/four-color/covers.o build/prover/four-color/covers.o build/prover/four-color/experiment/flip-certificate.o \
    build/prover/four-color/experiment/diagram-certificate.o build/prover/four-color/experiment/sufficient-flips.o $(FOUR_COLOR_STRUCTURAL_PROOFS) build/prover/four-color/experiment/structure-proof.o build/prover/four-color/experiment/direct-ground.o build/definitions/four-color/structure.o build/definitions/four-color/bulk-tables.o build/definitions/four-color/ordered-trees.o build/definitions/four-color/encoding.o build/definitions/four-color/embedding.o build/definitions/four-color/contracts.o \
    build/definitions/graphs.o build/definitions/four-color/maps.o build/definitions/four-color/words.o build/definitions/four-color/diagrams.o build/definitions/four-color/bit-tuple.o build/definitions/four-color/extension-code.o build/definitions/four-color/interpreters.o build/definitions/four-color/masks.o build/definitions/four-color/matching-code.o build/definitions/four-color/decoded.o build/definitions/four-color/witnesses.o build/prover/four-color/experiment/extension-interface.o $(SAT_LRAT) build/sat/equality.o \
    build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	@mkdir -p $(@D)
	$(CXX) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -lgmp -o $@

# Compile the separate demonstration checker without changing implementations/.
build/four-color/independent-check: implementations/check.c
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $< -o $@

.PHONY: check-four-color-flips
check-four-color-flips: build/four-color/flip-certificate build/four-color/swap-cost build/four-color/independent-check check-solution
	python3 tests/test-four-color-flips.py

build/four-color/family-blocks: prover/four-color/experiment/family-blocks.cpp build/.compile-flags
	@mkdir -p $(@D)
	$(CXX) $(CPPFLAGS) $(CFLAGS) -std=c++17 $< -o $@

.PHONY: check-four-color-families
check-four-color-families: build/four-color/family-blocks build/four-color/flip-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-families.py

# Optional experiment; uses the user's local CaDiCaL checkout, never downloads it.
build/four-color/lazy-sat: prover/four-color/experiment/lazy-sat.cpp sat/cadical/build/libcadical.a sat/cadical/src/cadical.hpp
	@mkdir -p $(@D)
	$(CXX) -O2 -g -Wall -Wextra -std=c++17 -Isat/cadical/src $< sat/cadical/build/libcadical.a -o $@

build/four-color/symbolic-kempe: prover/four-color/experiment/symbolic-kempe.cpp prover/four-color/experiment/color-sat.h sat/cadical/build/libcadical.a sat/cadical/src/cadical.hpp
	@mkdir -p $(@D)
	$(CXX) -O2 -g -Wall -Wextra -std=c++17 -Isat/cadical/src $< sat/cadical/build/libcadical.a -o $@

build/four-color/color-cubes: prover/four-color/experiment/color-cubes.cpp prover/four-color/experiment/color-sat.h sat/cadical/build/libcadical.a sat/cadical/src/cadical.hpp
	@mkdir -p $(@D)
	$(CXX) -O2 -g -Wall -Wextra -std=c++17 -Isat/cadical/src $< sat/cadical/build/libcadical.a -o $@

build/four-color/full-diagram: prover/four-color/experiment/full-diagram.cpp prover/four-color/experiment/component-theory.h prover/four-color/experiment/color-sat.h sat/cadical/build/libcadical.a sat/cadical/src/cadical.hpp
	@mkdir -p $(@D)
	$(CXX) -O2 -g -Wall -Wextra -std=c++17 -Isat/cadical/src $< sat/cadical/build/libcadical.a -o $@

build/four-color/incremental-rup: prover/four-color/experiment/incremental-rup.cpp prover/four-color/experiment/color-sat.h sat/cadical/build/libcadical.a sat/cadical/src/cadical.hpp sat/cadical/src/tracer.hpp
	@mkdir -p $(@D)
	$(CXX) -O2 -g -Wall -Wextra -std=c++17 -Isat/cadical/src $< sat/cadical/build/libcadical.a -o $@

build/four-color/component-probe: prover/four-color/experiment/component-probe.cpp prover/four-color/experiment/color-sat.h sat/cadical/build/libcadical.a sat/cadical/src/cadical.hpp
	@mkdir -p $(@D)
	$(CXX) -O2 -g -Wall -Wextra -std=c++17 -Isat/cadical/src $< sat/cadical/build/libcadical.a -o $@

build/four-color/classify-separators: prover/four-color/experiment/classify-separators.cpp prover/four-color/experiment/color-sat.h sat/cadical/build/libcadical.a sat/cadical/src/cadical.hpp
	@mkdir -p $(@D)
	$(CXX) -O2 -g -Wall -Wextra -std=c++17 -Isat/cadical/src $< sat/cadical/build/libcadical.a -o $@

.PHONY: check-four-color-separators
check-four-color-separators: build/four-color/classify-separators
	python3 tests/test-four-color-separators.py

build/four-color/component-theory-test: prover/four-color/experiment/component-theory-test.cpp prover/four-color/experiment/component-theory.h prover/four-color/experiment/color-sat.h sat/cadical/build/libcadical.a sat/cadical/src/cadical.hpp
	@mkdir -p $(@D)
	$(CXX) -O2 -g -Wall -Wextra -std=c++17 -Isat/cadical/src $< sat/cadical/build/libcadical.a -o $@

.PHONY: check-four-color-full
check-four-color-full: build/four-color/component-theory-test build/four-color/full-diagram build/four-color/incremental-rup build/four-color/color-cubes build-axioms sat/build-challenge sat/prove-lrat check-solution proof-slots
	python3 tests/test-four-color-full.py

.PHONY: check-four-color-witnesses
check-four-color-witnesses: build/four-color/component-theory-test build/four-color/full-diagram build/four-color/incremental-rup build/four-color/color-cubes build-axioms sat/build-challenge sat/prove-lrat check-solution proof-slots
	python3 tests/test-four-color-witnesses.py

build/four-color/shortest-swaps: prover/four-color/experiment/shortest-swaps.cpp prover/four-color/experiment/color-sat.h sat/cadical/src/cadical.hpp
	@mkdir -p $(@D)
	$(CXX) -O2 -g -Wall -Wextra -std=c++17 -Isat/cadical/src $< -o $@

build/four-color/swap-cost: prover/four-color/experiment/swap-cost.cpp
	@mkdir -p $(@D)
	$(CXX) -O2 -g -Wall -Wextra -std=c++17 $< -o $@

build/four-color/minimize-witness: prover/four-color/experiment/minimize-witness.cpp prover/four-color/experiment/color-sat.h sat/cadical/build/libcadical.a sat/cadical/src/cadical.hpp
	@mkdir -p $(@D)
	$(CXX) -O2 -g -Wall -Wextra -std=c++17 -Isat/cadical/src $< sat/cadical/build/libcadical.a -o $@

.PHONY: check-four-color-exterior
check-four-color-exterior: build/four-color/shortest-swaps build/four-color/minimize-witness
	python3 tests/test-four-color-exterior.py

.PHONY: check-four-color-swap-cost
check-four-color-swap-cost: build/four-color/swap-cost build/four-color/bulk
	python3 tests/test-four-color-swap-cost.py

.PHONY: check-four-color-targets
check-four-color-targets: build/four-color/bulk sat/cadical/build/cadical
	python3 tests/test-four-color-targets.py

.PHONY: check-four-color-assembly
check-four-color-assembly: build/four-color/flip-certificate build/four-color/independent-check check-solution sat/cadical/build/cadical
	python3 tests/test-four-color-assembly.py
	python3 tests/test-four-color-diagram.py

.PHONY: check-four-color-enumerated
check-four-color-enumerated: build/four-color/bulk build/four-color/color-cubes build-axioms sat/build-challenge sat/prove-lrat check-solution proof-slots
	python3 tests/test-four-color-lrat-core.py
	python3 tests/test-four-color-enumerated.py

.PHONY: check-four-color-catalog
check-four-color-catalog:
	python3 tests/test-four-color-catalog.py

build/four-color/workload: build/prover/four-color/experiment/workload.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

.PHONY: check-four-color-pilot
check-four-color-pilot: build/four-color/pilot build-axioms sat/build-challenge sat/prove-lrat \
    smt/build-lia-challenge smt/prove-lia check-solution proof-slots
	python3 tests/test-four-color-pilot.py

.PHONY: check-four-color-experiment
check-four-color-experiment: build/four-color/pilot build/four-color/coverage-experiment build/four-color/workload check-solution proof-slots
	python3 tests/test-four-color-experiment.py
	python3 tests/test-four-color-workload.py

.PHONY: check-jordan-definitions
check-jordan-definitions: build-axioms print-dump definitions/build-jordan-challenge
	python3 tests/test-jordan-definitions.py
check: check-jordan-definitions

definitions/build-jordan-challenge: $(FOUR_COLOR_FINITARY_DEFINITIONS)

TOPOLOGY_PROVER_LIBRARY = build/definitions/lists.o build/prover/lists/theorems.o $(COMMON) $(CONTINUUM_DEFINITIONS) build/prover/sets/cardinals.o build/prover/sets/ranks.o build/prover/sets/universe-index.o build/prover/sets/number-sets.o build/prover/sets/theorems.o build/prover/arithmetic/theorems.o build/prover/rationals/theorems.o build/prover/sets/regularity.o build/prover/reals/theorems.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o build/prover/core/theory-cli.o build/definitions/complex.o build/prover/complex/theorems.o build/definitions/plane-topology.o build/definitions/rectilinear.o build/definitions/grid.o $(JORDAN_DEFINITIONS) $(GRAPH_DRAWING_DEFINITIONS) $(FOUR_COLOR_FINITARY_DEFINITIONS) $(FOUR_COLOR_STRUCTURAL_PROOFS) $(PROOF_UNITS_topology:%.c=build/%.o)
prover/prove-topology: $(TOPOLOGY_PROVER_LIBRARY) build/prover/prove-topology.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -lgmp -lstdc++ -o $@

build/tests/test-coordinate-view: $(TOPOLOGY_PROVER_LIBRARY) build/tests/test-coordinate-view.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -lgmp -lstdc++ -o $@

.PHONY: check-coordinate-views
check-coordinate-views: build/tests/test-coordinate-view build/tests/test-fol build-axioms
	python3 tests/test-coordinate-views.py
check: check-coordinate-views

.PHONY: check-jordan-crosscuts
check-jordan-crosscuts: definitions/build-jordan-challenge prover/prove-topology build-axioms check-solution
	python3 tests/test-jordan-crosscuts.py

.PHONY: check-jordan-embeddings
check-jordan-embeddings: definitions/build-jordan-challenge prover/prove-topology build-axioms check-solution print-dump
	python3 tests/test-jordan-embeddings.py

.PHONY: check-jordan-collars
check-jordan-collars: definitions/build-jordan-challenge prover/prove-topology build-axioms check-solution print-dump
	python3 tests/test-jordan-embeddings.py --package collars

.PHONY: check-jordan-boundary
check-jordan-boundary: definitions/build-jordan-challenge prover/prove-topology build-axioms check-solution
	python3 tests/test-jordan-boundary.py

.PHONY: check-topology
check-topology: definitions/build-arithmetic-challenge prover/prove-arithmetic definitions/build-cardinal-challenge prover/prove-cardinals build-axioms definitions/build-real-challenge definitions/build-complex-challenge definitions/build-jordan-challenge prover/prove-reals prover/prove-complex prover/prove-topology check-solution
	python3 tests/test-topology.py

.PHONY: check-build-flags
check-build-flags:
	python3 tests/test-build-flags.py

# Source-only discovery and statement-module build isolation need no theory build.
.PHONY: check-proof-search check-jordan-modules
check-proof-search:
	python3 tests/test-proof-search.py
check-jordan-modules:
	python3 tests/test-jordan-modules.py

.PHONY: check-proof-compare
check-proof-compare:
	python3 tests/test-proof-compare.py

.PHONY: check-proof-plan check-jordan-integration
check-proof-plan: prover/prove-topology
	python3 tests/test-proof-plan.py
check-jordan-integration: definitions/build-jordan-challenge prover/prove-topology build-axioms check-solution
	python3 tests/test-jordan-integration.py

.PHONY: check-jordan
check-jordan: definitions/build-jordan-challenge prover/prove-topology build-axioms check-solution
	python3 tests/test-m96-orientation.py
	python3 tests/test-m9-ear-insertion.py
	python3 tests/test-jordan-arcs.py --package jordan

.PHONY: check-proof-inspect check-proof-dev
check-proof-inspect:
	python3 tests/test-proof-inspect.py
check-proof-dev: check-proof-inspect check-build-flags check-proof-search check-proof-compare check-proof-budget check-proof-plan check-jordan-modules build/tests/test-proof-profile build/tests/test-functions build-axioms definitions/build-cardinal-challenge prover/prove-cardinals check-solution print-dump
	./build/tests/test-proof-profile
	python3 tests/test-proof-retention.py
	python3 tests/test-proof-dev.py

# Finite lists require finitary sets and integer addition, not topology/universes.
definitions/build-list-challenge: build/kernel.o build/theorem-dump.o build/snapshot.o $(DEFINITION_CORE) build/definitions/functions.o build/definitions/set-theory.o build/definitions/pairs.o build/definitions/arithmetic.o build/definitions/cardinals.o build/definitions/lists.o build/definitions/challenge-cli.o build/definitions/build-list-challenge.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@
prover/prove-lists: $(COMMON) $(DEFINITIONS) build/definitions/cardinals.o build/definitions/lists.o build/prover/sets/cardinals.o build/prover/sets/theorems.o build/prover/arithmetic/theorems.o build/prover/lists/theorems.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o build/prover/core/theory-cli.o build/prover/prove-lists.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

.PHONY: check-lists
check-lists: definitions/build-list-challenge prover/prove-lists build-axioms print-dump check-solution
	python3 tests/test-lists.py

.PHONY: check-jordan-trimming
check-jordan-trimming: definitions/build-jordan-challenge prover/prove-topology build-axioms check-solution print-dump
	python3 tests/test-jordan-embeddings.py --package trimming

.PHONY: check-jordan-coordinates
check-jordan-coordinates: definitions/build-jordan-challenge prover/prove-topology build-axioms check-solution print-dump
	python3 tests/test-jordan-embeddings.py --package coordinates

.PHONY: check-jordan-annulus
check-jordan-annulus: definitions/build-jordan-challenge prover/prove-topology build-axioms check-solution print-dump
	python3 tests/test-jordan-embeddings.py --package annulus

.PHONY: check-jordan-fan
check-jordan-fan: definitions/build-jordan-challenge prover/prove-topology build-axioms check-solution print-dump
	python3 tests/test-jordan-embeddings.py --package fan

.PHONY: check-jordan-network
check-jordan-network: definitions/build-jordan-challenge prover/prove-topology build-axioms check-solution print-dump
	python3 tests/test-jordan-embeddings.py --package network

.PHONY: check-jordan-nonplanarity
check-jordan-nonplanarity: definitions/build-jordan-challenge prover/prove-topology build-axioms check-solution print-dump
	python3 tests/test-jordan-embeddings.py --package nonplanarity

.PHONY: check-jordan-grid-realization
check-jordan-grid-realization: definitions/build-jordan-challenge prover/prove-topology build-axioms check-solution print-dump
	python3 tests/test-jordan-embeddings.py --package grid-realization

.PHONY: check-jordan-realization
check-jordan-realization: definitions/build-jordan-challenge prover/prove-topology build-axioms check-solution print-dump
	python3 tests/test-jordan-embeddings.py --package realization

.PHONY: check-jordan-corridors
check-jordan-corridors: definitions/build-jordan-challenge prover/prove-topology build-axioms check-solution print-dump
	python3 tests/test-jordan-embeddings.py --package corridors

.PHONY: check-four-color-bulk
check-four-color-bulk: build/four-color/bulk build/four-color/pilot
	python3 tests/test-four-color-bulk.py

.PHONY: check-four-color-lazy-sat
check-four-color-lazy-sat: build/four-color/lazy-sat build/four-color/bulk
	python3 tests/test-four-color-lazy-sat.py

.PHONY: check-four-color-symbolic
check-four-color-symbolic: build/four-color/symbolic-kempe build/four-color/color-cubes build/four-color/bulk
	python3 tests/test-four-color-symbolic.py

.PHONY: check-four-color-symbolic-replay
check-four-color-symbolic-replay: build/four-color/symbolic-kempe build/four-color/color-cubes build-axioms sat/build-challenge sat/prove-lrat check-solution proof-slots
	python3 prover/four-color/experiment/symbolic-replay.py --with-coloring

.PHONY: check-four-color-minimize
check-four-color-minimize: build/four-color/symbolic-kempe build-axioms sat/build-challenge sat/prove-lrat check-solution proof-slots
	python3 tests/test-four-color-minimize.py

# Isolated finite structural replay; fixed global interfaces remain experimental.
build/prover/four-color/experiment/structure-certificate.o: prover/four-color/experiment/structure-certificate.cpp build/.compile-flags
	@mkdir -p $(@D)
	$(CXX) $(CPPFLAGS) $(CFLAGS) -std=c++17 -MMD -MP -c $< -o $@

build/four-color/structure-certificate: $(COMMON) $(FOUR_COLOR_FINITARY_BASE) $(FOUR_COLOR_FINITARY_DEFINITIONS) build/definitions/four-color/structure.o build/definitions/four-color/bulk-tables.o build/definitions/four-color/ordered-trees.o build/definitions/four-color/encoding.o build/definitions/four-color/bit-tuple.o build/definitions/four-color/extension-code.o build/prover/four-color/experiment/structure-certificate.o $(FOUR_COLOR_STRUCTURAL_PROOFS) build/prover/four-color/experiment/structure-proof.o build/prover/four-color/experiment/direct-ground.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o
	$(CXX) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/four-color/tuple-patch-pilot: $(FOUR_COLOR_FINITARY_DEFINITIONS) build/prover/four-color/experiment/tuple-numbering.o build/prover/four-color/experiment/ground-table-rules.o build/prover/four-color/experiment/direct-ground.o $(COMMON) $(FOUR_COLOR_FINITARY_BASE) build/definitions/numerals.o build/definitions/four-color/bit-tuple.o build/definitions/four-color/tuple-patch.o build/prover/four-color/tuple-patch.o build/prover/four-color/experiment/tuple-patch-pilot.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o
	$(CXX) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

.PHONY: check-four-color-tuple-patch
check-four-color-tuple-patch: build/four-color/tuple-patch-pilot check-solution build/four-color/independent-check
	python3 tests/test-four-color-tuple-patch.py

.PHONY: check-four-color-tuple-numbering
check-four-color-tuple-numbering: build/four-color/tuple-patch-pilot check-solution build/four-color/independent-check
	python3 tests/test-four-color-tuple-numbering.py

.PHONY: check-four-color-structural-certificates
check-four-color-structural-certificates: build/four-color/structure-certificate check-solution build/four-color/independent-check
	python3 tests/test-four-color-query-model.py
	python3 tests/test-four-color-structural-laws.py
	python3 tests/test-four-color-structural-certificates.py
	python3 tests/test-four-color-encoding.py
	python3 tests/test-four-color-lookups.py
check: check-four-color-structural-certificates

.PHONY: check-four-color-structure-assembly
check-four-color-structure-assembly: build/four-color/flip-certificate build/four-color/bulk build/four-color/swap-cost build/four-color/independent-check check-solution sat/cadical/build/cadical
	python3 tests/test-four-color-structure-assembly.py
check: check-four-color-structure-assembly

.PHONY: check-four-color-degree-assembly
check-four-color-degree-assembly: four-color-replay-tools
	python3 tests/test-four-color-degree-assembly.py
check: check-four-color-degree-assembly

# Larger streamed integration; deliberately not part of the routine check.
.PHONY: check-four-color-degree6-assembly
check-four-color-degree6-assembly: four-color-replay-tools
	python3 tests/test-four-color-degree6-assembly.py


build/four-color/hubcap-certificate: $(COMMON) $(FOUR_COLOR_FINITARY_BASE) $(FOUR_COLOR_FINITARY_DEFINITIONS) build/definitions/four-color/structure.o build/definitions/four-color/bulk-tables.o build/definitions/four-color/ordered-trees.o build/definitions/four-color/encoding.o build/definitions/four-color/bit-tuple.o build/definitions/four-color/extension-code.o build/prover/four-color/experiment/hubcap-certificate.o build/definitions/four-color/hubcap.o $(FOUR_COLOR_STRUCTURAL_PROOFS) build/prover/four-color/experiment/structure-proof.o build/prover/four-color/experiment/direct-ground.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o
	$(CXX) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

.PHONY: check-four-color-hubcap
check-four-color-hubcap: build/four-color/hubcap-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-hubcap.py
check: check-four-color-hubcap

build/four-color/parts-certificate: $(COMMON) $(FOUR_COLOR_FINITARY_BASE) $(FOUR_COLOR_FINITARY_DEFINITIONS) build/definitions/four-color/structure.o build/definitions/four-color/bulk-tables.o build/definitions/four-color/ordered-trees.o build/definitions/four-color/encoding.o build/definitions/four-color/bit-tuple.o build/definitions/four-color/extension-code.o build/prover/four-color/experiment/parts-certificate.o build/definitions/four-color/parts.o build/definitions/four-color/part-map.o $(FOUR_COLOR_STRUCTURAL_PROOFS) build/prover/four-color/experiment/structure-proof.o build/prover/four-color/experiment/direct-ground.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o
	$(CXX) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

.PHONY: check-four-color-parts
check-four-color-parts: build/four-color/parts-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-parts.py
check: check-four-color-parts

build/four-color/discharge-certificate: $(COMMON) $(FOUR_COLOR_FINITARY_BASE) $(FOUR_COLOR_FINITARY_DEFINITIONS) build/definitions/four-color/structure.o build/definitions/four-color/bulk-tables.o build/definitions/four-color/ordered-trees.o build/definitions/four-color/encoding.o build/definitions/four-color/bit-tuple.o build/definitions/four-color/extension-code.o build/prover/four-color/experiment/discharge-certificate.o build/definitions/four-color/discharge.o build/definitions/four-color/discharge-catalog.o build/definitions/four-color/discharge-fit.o build/definitions/four-color/part-map.o build/definitions/four-color/parts.o $(FOUR_COLOR_STRUCTURAL_PROOFS) build/prover/four-color/experiment/structure-proof.o build/prover/four-color/experiment/direct-ground.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o
	$(CXX) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

.PHONY: check-four-color-discharge
check-four-color-discharge: build/four-color/discharge-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-discharge.py
check: check-four-color-discharge

build/four-color/local-bound-certificate: $(COMMON) $(FOUR_COLOR_FINITARY_BASE) $(FOUR_COLOR_FINITARY_DEFINITIONS) build/definitions/four-color/structure.o build/definitions/four-color/bulk-tables.o build/definitions/four-color/ordered-trees.o build/definitions/four-color/encoding.o build/definitions/four-color/bit-tuple.o build/definitions/four-color/extension-code.o build/prover/four-color/experiment/local-bound-certificate.o build/definitions/four-color/local-bound.o build/definitions/four-color/discharge.o build/definitions/four-color/discharge-catalog.o build/definitions/four-color/discharge-fit.o build/definitions/four-color/part-map.o build/definitions/four-color/parts.o $(FOUR_COLOR_STRUCTURAL_PROOFS) build/prover/four-color/experiment/structure-proof.o build/prover/four-color/experiment/direct-ground.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o
	$(CXX) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

.PHONY: check-four-color-local-bound
build/four-color/local-bound-certificate: build/prover/four-color/experiment/semantic-bound-proof.o build/definitions/four-color/semantic-bound.o
build/four-color/local-bound-certificate: build/definitions/four-color/guarded-bound.o build/definitions/four-color/quiz.o build/definitions/four-color/quiz-match.o
build/four-color/guarded-bound-certificate: build/prover/four-color/experiment/semantic-bound-proof.o build/definitions/four-color/semantic-bound.o
build/four-color/presentation-certificate build/four-color/presentation-candidate build/four-color/hubcap-assembly-certificate build/four-color/flip-certificate: build/prover/four-color/experiment/semantic-bound-proof.o build/definitions/four-color/semantic-bound.o
build/four-color/local-bound-certificate build/four-color/guarded-bound-certificate build/four-color/presentation-certificate build/four-color/presentation-candidate build/four-color/hubcap-assembly-certificate build/four-color/flip-certificate: build/prover/four-color/experiment/scalar-bound-proof.o build/prover/four-color/experiment/scalar-count.o build/prover/four-color/experiment/guarded-scalar.o build/prover/four-color/cube-facts.o build/definitions/four-color/scalar-count.o build/definitions/four-color/scalar-bound.o
build/four-color/local-bound-certificate build/four-color/guarded-bound-certificate build/four-color/presentation-certificate build/four-color/presentation-candidate build/four-color/hubcap-assembly-certificate build/four-color/flip-certificate: build/prover/four-color/experiment/predicate-guards.o
check-four-color-local-bound: build/four-color/local-bound-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-local-bound.py
check: check-four-color-local-bound

.PHONY: check-four-color-semantic-bound
check-four-color-semantic-bound: build/four-color/local-bound-certificate build/four-color/guarded-bound-certificate build/four-color/presentation-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-semantic-bound.py --case 0 --compare
	python3 tests/test-four-color-semantic-bound.py --case 2 --compare
	python3 tests/test-four-color-semantic-bound.py --empty-branch --compare
	python3 tests/test-four-color-semantic-bound.py --batch --compare
	python3 tests/test-four-color-semantic-bound.py --guarded range --compare
	python3 tests/test-four-color-semantic-bound.py --presentation --compare
	UM4CT_VERIFY_ALIGNMENT=1 python3 tests/test-four-color-semantic-bound.py --case 2
	python3 tests/test-four-color-semantic-bound.py --guarded match --reuse-sources

.PHONY: check-four-color-shared-source
check-four-color-shared-source: build/four-color/flip-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-shared-source.py

.PHONY: check-four-color-lazy-boxes
check-four-color-lazy-boxes: build/four-color/local-bound-certificate build/four-color/guarded-bound-certificate build/four-color/presentation-certificate build/four-color/flip-certificate build/four-color/independent-check check-solution
	UM4CT_LAZY_BOXES=1 python3 tests/test-four-color-semantic-bound.py --case 0
	UM4CT_LAZY_BOXES=1 UM4CT_VERIFY_ALIGNMENT=1 python3 tests/test-four-color-semantic-bound.py --case 2
	UM4CT_LAZY_BOXES=1 python3 tests/test-four-color-semantic-bound.py --empty-branch
	UM4CT_LAZY_BOXES=1 python3 tests/test-four-color-semantic-bound.py --guarded range
	UM4CT_LAZY_BOXES=1 python3 tests/test-four-color-semantic-bound.py --presentation
	UM4CT_LAZY_BOXES=1 python3 tests/test-four-color-semantic-bound.py --guarded match --reuse-distinct
	UM4CT_LAZY_BOXES=1 python3 tests/test-four-color-shared-source.py

.PHONY: check-four-color-symbolic-bounds
check-four-color-symbolic-bounds: build/four-color/quiz-match-certificate
	UM4CT_RESIDUAL_COUNTS=1 UM4CT_SYMBOLIC_STATES=1 UM4CT_SPARSE_MATCHES=1 UM4CT_SHARED_EMPTY_CONSTRAINTS=1 UM4CT_SKIP_CONSTRAINT_RUNS=1 UM4CT_EXCLUDED_TARGETS=1 $(MAKE) check-four-color-lazy-boxes
	UM4CT_LAZY_BOXES=1 UM4CT_RESIDUAL_COUNTS=1 UM4CT_SYMBOLIC_STATES=1 python3 tests/test-four-color-semantic-bound.py --shared-state range
	UM4CT_LAZY_BOXES=1 UM4CT_RESIDUAL_COUNTS=1 UM4CT_SYMBOLIC_STATES=1 python3 tests/test-four-color-semantic-bound.py --shared-state exclusions
	UM4CT_SPARSE_MATCHES=1 python3 tests/test-four-color-quiz-match.py

build/four-color/quiz-certificate: $(COMMON) $(FOUR_COLOR_FINITARY_BASE) $(FOUR_COLOR_FINITARY_DEFINITIONS) build/definitions/four-color/structure.o build/definitions/four-color/bulk-tables.o build/definitions/four-color/ordered-trees.o build/definitions/four-color/encoding.o build/definitions/four-color/bit-tuple.o build/definitions/four-color/extension-code.o build/prover/four-color/experiment/quiz-certificate.o build/definitions/four-color/quiz.o $(FOUR_COLOR_STRUCTURAL_PROOFS) build/prover/four-color/experiment/structure-proof.o build/prover/four-color/experiment/direct-ground.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o
	$(CXX) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

# extension-code uses the shared balanced bit-path constructor.
build/four-color/quiz-certificate build/four-color/quiz-match-certificate: build/definitions/four-color/bit-path.o

.PHONY: check-four-color-quiz
check-four-color-quiz: build/four-color/quiz-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-quiz.py
check: check-four-color-quiz

build/four-color/quiz-match-certificate: $(COMMON) $(FOUR_COLOR_FINITARY_BASE) $(FOUR_COLOR_FINITARY_DEFINITIONS) build/definitions/four-color/structure.o build/definitions/four-color/bulk-tables.o build/definitions/four-color/ordered-trees.o build/definitions/four-color/encoding.o build/definitions/four-color/bit-tuple.o build/definitions/four-color/extension-code.o build/prover/four-color/experiment/quiz-match-certificate.o build/definitions/four-color/quiz.o build/definitions/four-color/quiz-match.o $(FOUR_COLOR_STRUCTURAL_PROOFS) build/prover/four-color/experiment/structure-proof.o build/prover/four-color/experiment/direct-ground.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o
	$(CXX) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

.PHONY: check-four-color-quiz-match
check-four-color-quiz-match: build/four-color/quiz-search.so build/four-color/quiz-match-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-quiz-match.py
check: check-four-color-quiz-match

build/four-color/guarded-bound-certificate: $(COMMON) $(FOUR_COLOR_FINITARY_BASE) $(FOUR_COLOR_FINITARY_DEFINITIONS) build/definitions/four-color/structure.o build/definitions/four-color/bulk-tables.o build/definitions/four-color/ordered-trees.o build/definitions/four-color/encoding.o build/definitions/four-color/bit-tuple.o build/definitions/four-color/extension-code.o build/prover/four-color/experiment/guarded-bound-certificate.o build/definitions/four-color/local-bound.o build/definitions/four-color/guarded-bound.o build/definitions/four-color/quiz.o build/definitions/four-color/quiz-match.o build/definitions/four-color/discharge.o build/definitions/four-color/discharge-catalog.o build/definitions/four-color/discharge-fit.o build/definitions/four-color/part-map.o build/definitions/four-color/parts.o $(FOUR_COLOR_STRUCTURAL_PROOFS) build/prover/four-color/experiment/structure-proof.o build/prover/four-color/experiment/direct-ground.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o
	$(CXX) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

.PHONY: check-four-color-guarded-bound
build/four-color/guarded-bound-certificate: build/definitions/four-color/source-bound.o build/definitions/four-color/assembly.o
build/four-color/guarded-bound-certificate: build/definitions/four-color/uniform-bound.o build/definitions/four-color/presentation-root.o build/definitions/four-color/presentation-scope.o build/definitions/four-color/part-split.o build/definitions/four-color/presentation.o build/definitions/four-color/hubcap.o build/definitions/four-color/hubcap-assembly.o build/definitions/four-color/discharge-score.o
check-four-color-guarded-bound: build/four-color/guarded-bound-certificate build/four-color/local-bound-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-guarded-bound.py
check: check-four-color-guarded-bound

.PHONY: check-four-color-source-bound
check-four-color-source-bound: build/four-color/guarded-bound-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-source-bound.py

FOUR_COLOR_ASSEMBLY_DEFINITIONS = $(FOUR_COLOR_FINITARY_DEFINITIONS) $(patsubst %,build/definitions/four-color/%.o,assembly presentation-root presentation-scope part-split presentation hubcap hubcap-assembly discharge-score local-bound guarded-bound quiz quiz-match discharge discharge-catalog discharge-fit part-map parts)
build/four-color/assembly-test: build/tests/four-color-assembly.o build/prover/four-color/assembly.o build/definitions/four-color/uniform-bound.o build/definitions/four-color/source-bound.o $(COMMON) $(FOUR_COLOR_FINITARY_BASE) $(FOUR_COLOR_ASSEMBLY_DEFINITIONS) $(CONTINUUM_DEFINITIONS) build/definitions/complex.o build/definitions/plane-topology.o build/definitions/four-color/four-color.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o
	$(CXX) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@
build/four-color/assembly-test: $(FOUR_COLOR_STRUCTURAL_PROOFS) build/prover/four-color/theorems.o build/prover/four-color/contracts.o build/prover/four-color/embedding.o build/prover/four-color/kempe.o build/prover/four-color/matchings.o build/prover/four-color/color-constraints.o build/prover/four-color/color-bits.o build/definitions/numerals.o build/prover/sets/theorems.o build/prover/sets/cardinals.o build/prover/arithmetic/theorems.o

.PHONY: check-four-color-proposal-archive check-four-color-final-assembly
.PHONY: four-color-replay-tools
.PHONY: check-four-color-server-setup
check-four-color-server-setup:
	python3 tests/test-four-color-server-setup.py

.PHONY: check-four-color-extract-proof
check-four-color-extract-proof:
	python3 tests/test-four-color-extract-proof.py

.PHONY: check-four-color-fold-stack
check-four-color-fold-stack: build/four-color/structure-certificate check-solution build/four-color/independent-check
	python3 tests/test-four-color-fold-stack.py

sat/cadical/build/cadical: sat/cadical/configure
	cd sat/cadical && ./configure
	$(MAKE) -C sat/cadical/build cadical

# Build the witness generators, proof exporter and both checkers.
build/four-color/quiz-search.so: prover/four-color/experiment/quiz-search.cpp build/.compile-flags
	@mkdir -p $(@D)
	$(CXX) $(CPPFLAGS) $(CFLAGS) -std=c++17 -fPIC -shared $< -o $@

build/four-color/host-preparation.so: prover/four-color/experiment/host-preparation.cpp build/.compile-flags
	@mkdir -p $(@D)
	$(CXX) $(CPPFLAGS) $(CFLAGS) -std=c++17 -fPIC -shared \
	    -I"$$(python3 -c 'import sysconfig; print(sysconfig.get_path("include"))')" \
	    -I"$$(python3 -c 'import sysconfig; print(sysconfig.get_path("platinclude"))')" $< -o $@

check-four-color-host-preparation: build/four-color/host-preparation.so
	python3 tests/test-four-color-host-preparation.py
.PHONY: check-four-color-host-preparation
check: check-four-color-host-preparation

four-color-replay-tools: build/four-color/host-preparation.so build/four-color/quiz-search.so build/four-color/bulk build/four-color/swap-cost build/four-color/family-blocks build/four-color/flip-certificate build/four-color/independent-check check-solution definitions/build-four-color-finitary-challenge sat/cadical/build/cadical

check-four-color-quiz-search: build/four-color/quiz-search.so build/four-color/host-preparation.so
	python3 tests/test-four-color-quiz-search.py
.PHONY: check-four-color-quiz-search
check: check-four-color-quiz-search
four-color-topological-replay-tools: four-color-replay-tools definitions/four-color/build-challenge build-axioms print-dump
check-four-color-topological-export: four-color-topological-replay-tools definitions/build-jordan-challenge
	python3 tests/test-four-color-topological-export.py
.PHONY: four-color-topological-replay-tools check-four-color-topological-export
check-four-color-proposal-archive: four-color-replay-tools build/four-color/presentation-certificate
	python3 tests/test-four-color-proposal-archive.py
check-four-color-final-assembly: build/four-color/assembly-test build/four-color/independent-check check-solution
	python3 tests/test-four-color-final-assembly.py
.PHONY: check-four-color-clean-challenge
check-four-color-clean-challenge: build-axioms print-dump definitions/build-four-color-finitary-challenge build/four-color/flip-certificate
	python3 tests/test-four-color-clean-challenge.py
.PHONY: check-four-color-final-input
check-four-color-final-input: four-color-replay-tools
	python3 tests/test-four-color-final-input.py
.PHONY: check-four-color-final-live check-four-color-final-multi
.PHONY: check-four-color-resources
check-four-color-resources:
	python3 tests/test-four-color-resources.py
	python3 tests/test-four-color-stream.py
.PHONY: check-four-color-prefix
check-four-color-prefix: four-color-replay-tools
	python3 tests/test-four-color-prefix.py
check-four-color-final-live check-four-color-final-multi: four-color-replay-tools
check-four-color-final-live:
	python3 tests/test-four-color-final-live.py
check-four-color-final-multi:
	UM4CT_COLLECT_TEMPORARIES=1 python3 tests/test-four-color-final-live.py --degree-count 2

build/four-color/hubcap-assembly-certificate: $(COMMON) $(FOUR_COLOR_FINITARY_BASE) $(FOUR_COLOR_FINITARY_DEFINITIONS) build/definitions/four-color/structure.o build/definitions/four-color/bulk-tables.o build/definitions/four-color/ordered-trees.o build/definitions/four-color/encoding.o build/definitions/four-color/bit-tuple.o build/definitions/four-color/extension-code.o build/prover/four-color/experiment/hubcap-assembly-certificate.o build/definitions/four-color/local-bound.o build/definitions/four-color/guarded-bound.o build/definitions/four-color/quiz.o build/definitions/four-color/quiz-match.o build/definitions/four-color/discharge.o build/definitions/four-color/discharge-catalog.o build/definitions/four-color/discharge-fit.o build/definitions/four-color/part-map.o build/definitions/four-color/parts.o build/definitions/four-color/hubcap.o build/definitions/four-color/hubcap-assembly.o build/definitions/four-color/discharge-score.o $(FOUR_COLOR_STRUCTURAL_PROOFS) build/prover/four-color/experiment/structure-proof.o build/prover/four-color/experiment/direct-ground.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o
	$(CXX) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

.PHONY: check-four-color-hubcap-assembly
check-four-color-hubcap-assembly: build/four-color/hubcap-assembly-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-hubcap-assembly.py
check: check-four-color-hubcap-assembly

# Build a comparison binary without replacing a running presentation exporter.
build/four-color/presentation-certificate build/four-color/presentation-candidate: build/definitions/four-color/presentation-root.o $(COMMON) $(FOUR_COLOR_FINITARY_BASE) $(FOUR_COLOR_FINITARY_DEFINITIONS) build/definitions/four-color/structure.o build/definitions/four-color/bulk-tables.o build/definitions/four-color/ordered-trees.o build/definitions/four-color/encoding.o build/definitions/four-color/bit-tuple.o build/definitions/four-color/extension-code.o build/prover/four-color/experiment/presentation-certificate.o build/definitions/four-color/presentation-scope.o build/definitions/four-color/part-split.o build/definitions/four-color/local-bound.o build/definitions/four-color/guarded-bound.o build/definitions/four-color/quiz.o build/definitions/four-color/quiz-match.o build/definitions/four-color/discharge.o build/definitions/four-color/discharge-catalog.o build/definitions/four-color/discharge-fit.o build/definitions/four-color/part-map.o build/definitions/four-color/parts.o build/definitions/four-color/hubcap.o build/definitions/four-color/hubcap-assembly.o build/definitions/four-color/discharge-score.o build/definitions/four-color/presentation.o $(FOUR_COLOR_STRUCTURAL_PROOFS) build/prover/four-color/experiment/structure-proof.o build/prover/four-color/experiment/direct-ground.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o
	$(CXX) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

.PHONY: check-four-color-presentation
check-four-color-presentation: build/four-color/presentation-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-presentation.py
check: check-four-color-presentation

.PHONY: check-four-color-presentation-scope
check-four-color-presentation-scope: build/four-color/presentation-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-presentation-import.py
	python3 tests/test-four-color-presentation-scope.py
check: check-four-color-presentation-scope

.PHONY: check-four-color-presentation-root
check-four-color-presentation-root: build/four-color/presentation-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-presentation-root.py
check: check-four-color-presentation-root

.PHONY: check-four-color-direct-structure
check-four-color-direct-structure: build/four-color/structure-certificate check-solution build/four-color/independent-check
	python3 tests/test-four-color-structural-certificates.py --direct
	python3 tests/test-four-color-encoding.py --direct
check: check-four-color-direct-structure

.PHONY: check-four-color-sparse-structure
check-four-color-sparse-structure: build/four-color/structure-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-structural-certificates.py --sparse
	python3 tests/test-four-color-encoding.py --sparse
check: check-four-color-sparse-structure

.PHONY: check-four-color-indexed-orbits
check-four-color-indexed-orbits: build/four-color/structure-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-structural-certificates.py --indexed-orbits
	python3 tests/test-four-color-encoding.py --indexed-orbits
check: check-four-color-indexed-orbits

.PHONY: check-four-color-native-consumers check-four-color-legacy-consumers
check-four-color-native-consumers: check-four-color-presentation-root check-four-color-quiz check-four-color-quiz-match check-four-color-local-bound check-four-color-guarded-bound check-four-color-hubcap-assembly check-four-color-presentation check-four-color-presentation-scope
check-four-color-legacy-consumers: build/four-color/quiz-certificate build/four-color/quiz-match-certificate build/four-color/local-bound-certificate build/four-color/guarded-bound-certificate build/four-color/hubcap-assembly-certificate build/four-color/presentation-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-quiz.py --legacy
	python3 tests/test-four-color-quiz-match.py --legacy
	python3 tests/test-four-color-local-bound.py --legacy
	python3 tests/test-four-color-guarded-bound.py --legacy
	python3 tests/test-four-color-hubcap-assembly.py --legacy
	python3 tests/test-four-color-presentation.py --legacy
	python3 tests/test-four-color-presentation-scope.py --legacy
	python3 tests/test-four-color-typed-splits.py --legacy

.PHONY: check-four-color-typed-splits
check-four-color-typed-splits: build/four-color/presentation-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-typed-splits.py
check-four-color-native-consumers: check-four-color-typed-splits
check: check-four-color-typed-splits

# The input compiler's assignment-layout obligation: no experimental axioms.
prover/prove-four-color-finitary: build/prover/four-color/color-constraints.o build/definitions/four-color/color-constraints.o
prover/prove-four-color-finitary: build/prover/four-color/color-bits.o
definitions/build-four-color-finitary-challenge: build/definitions/four-color/color-constraints.o
build/four-color/flip-certificate: build/definitions/four-color/color-constraints.o
build/four-color/flip-certificate: $(FOUR_COLOR_FINITARY_DEFINITIONS)
build/four-color/flip-certificate: $(TOPOLOGY_PROVER_LIBRARY) build/definitions/four-color/topological-audit.o
build/four-color/flip-certificate: build/definitions/four-color/clean-challenge.o
build/four-color/flip-certificate: build/prover/four-color/experiment/checkpoint.o build/proof-file.o
build/four-color/flip-certificate: build/definitions/four-color/color-bits.o
build/four-color/flip-certificate: build/definitions/four-color/semantic-input.o
build/four-color/flip-certificate: build/definitions/four-color/bit-path.o build/definitions/four-color/exclusion.o build/definitions/four-color/occurrence-input.o build/prover/four-color/occurrence-input.o
build/four-color/flip-certificate: build/definitions/four-color/reflection.o
build/four-color/flip-certificate: build/definitions/four-color/patch.o
build/four-color/flip-certificate: build/definitions/four-color/walkup.o
build/four-color/flip-certificate: build/prover/four-color/exclusion-catalog.o build/definitions/four-color/guarded-bound.o build/definitions/four-color/local-bound.o build/definitions/four-color/quiz-match.o build/definitions/four-color/quiz.o build/definitions/four-color/discharge.o build/definitions/four-color/discharge-catalog.o build/definitions/four-color/discharge-fit.o build/definitions/four-color/part-map.o build/definitions/four-color/parts.o
build/four-color/flip-certificate: build/definitions/four-color/source-bound.o build/definitions/four-color/uniform-bound.o build/definitions/four-color/assembly.o
build/four-color/flip-certificate: build/prover/four-color/assembly.o $(CONTINUUM_DEFINITIONS) build/definitions/complex.o build/definitions/plane-topology.o build/definitions/four-color/four-color.o
build/four-color/flip-certificate: build/definitions/four-color/presentation-root.o build/definitions/four-color/presentation-scope.o build/definitions/four-color/part-split.o build/definitions/four-color/hubcap.o build/definitions/four-color/hubcap-assembly.o build/definitions/four-color/discharge-score.o build/definitions/four-color/presentation.o
build/four-color/flip-certificate: build/prover/four-color/candidate-input.o build/prover/four-color/boundary-input.o \
    build/prover/four-color/bit-path.o build/prover/four-color/semantic-input.o build/prover/four-color/palette-compiler.o \
    build/definitions/four-color/boundary-input.o build/prover/four-color/experiment/boundary-input-laws.o \
    build/prover/four-color/color-bits.o build/prover/four-color/color-constraints.o \
    build/prover/four-color/theorems.o build/prover/four-color/contracts.o build/prover/four-color/embedding.o \
    build/prover/four-color/kempe.o build/prover/four-color/matchings.o
# List-valued path descriptors are C++; the pure C finitary definition
# builders and pair-only bit-tuple test do not need this module.
build/four-color/structure-certificate build/four-color/hubcap-certificate \
build/four-color/parts-certificate build/four-color/discharge-certificate \
build/four-color/local-bound-certificate build/four-color/quiz-certificate \
build/four-color/guarded-bound-certificate build/four-color/hubcap-assembly-certificate \
build/four-color/presentation-certificate build/four-color/presentation-candidate build/four-color/input-compiler-test \
build/four-color/color-clauses-test build/four-color/semantic-edges-test \
build/four-color/semantic-input-test build/four-color/bit-path-test: build/definitions/four-color/bit-path.o

build/four-color/bit-tuple-test: build/tests/four-color-bit-tuple.o build/definitions/four-color/bit-tuple.o build/prover/four-color/bit-tuple.o $(COMMON) $(DEFINITIONS) build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	@mkdir -p $(@D)
	$(CXX) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

check-four-color-bit-tuple: build/four-color/bit-tuple-test build/four-color/independent-check check-solution
	python3 tests/test-four-color-bit-tuple.py
.PHONY: check-four-color-bit-tuple
check: check-four-color-bit-tuple

build/four-color/input-compiler-test: build/tests/four-color-input-compiler.o build/prover/four-color/input-compiler.o build/prover/four-color/bit-tuple.o build/definitions/four-color/bit-tuple.o build/definitions/four-color/diagram-input.o build/definitions/four-color/extension-code.o $(COMMON) $(FOUR_COLOR_FINITARY_BASE) $(FOUR_COLOR_FINITARY_DEFINITIONS) build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	@mkdir -p $(@D)
	$(CXX) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

check-four-color-input-compiler: build/four-color/input-compiler-test build/four-color/independent-check check-solution
	python3 tests/test-four-color-input-compiler.py
.PHONY: check-four-color-input-compiler
check: check-four-color-input-compiler

build/four-color/color-clauses-test: build/tests/four-color-color-clauses.o build/definitions/four-color/bit-tuple.o build/definitions/four-color/diagram-input.o build/definitions/four-color/extension-code.o $(COMMON) $(FOUR_COLOR_FINITARY_BASE) $(FOUR_COLOR_FINITARY_DEFINITIONS) $(FOUR_COLOR_STRUCTURAL_PROOFS) build/prover/four-color/theorems.o build/prover/four-color/contracts.o build/prover/four-color/embedding.o build/prover/four-color/kempe.o build/prover/four-color/matchings.o build/prover/four-color/color-constraints.o build/prover/four-color/color-bits.o build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	@mkdir -p $(@D)
	$(CXX) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

check-four-color-color-clauses: build/four-color/color-clauses-test build/four-color/independent-check check-solution
	python3 tests/test-four-color-color-clauses.py
.PHONY: check-four-color-color-clauses
check: check-four-color-color-clauses

FOUR_COLOR_SEMANTIC_TEST_BASE = build/definitions/four-color/bit-tuple.o build/definitions/four-color/extension-code.o $(COMMON) $(FOUR_COLOR_FINITARY_BASE) $(FOUR_COLOR_FINITARY_DEFINITIONS) $(FOUR_COLOR_STRUCTURAL_PROOFS) build/prover/four-color/theorems.o build/prover/four-color/contracts.o build/prover/four-color/embedding.o build/prover/four-color/kempe.o build/prover/four-color/matchings.o build/prover/four-color/color-constraints.o build/prover/four-color/color-bits.o build/prover/four-color/experiment/structure-proof.o build/prover/four-color/experiment/direct-ground.o build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
build/four-color/semantic-edges-test: build/tests/four-color-semantic-edges.o $(FOUR_COLOR_SEMANTIC_TEST_BASE)
	@mkdir -p $(@D)
	$(CXX) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

check-four-color-semantic-edges: build/four-color/semantic-edges-test build/four-color/independent-check check-solution
	python3 tests/test-four-color-semantic-edges.py
.PHONY: check-four-color-semantic-edges
check: check-four-color-semantic-edges

build/four-color/semantic-input-test: build/tests/four-color-semantic-input.o build/definitions/four-color/diagram-input.o build/prover/four-color/semantic-input.o build/prover/four-color/palette-compiler.o build/prover/four-color/candidate-input.o build/prover/four-color/boundary-input.o build/prover/four-color/bit-path.o build/prover/four-color/bit-tuple.o build/prover/four-color/input-compiler.o build/prover/four-color/experiment/boundary-input-laws.o $(FOUR_COLOR_SEMANTIC_TEST_BASE)
	@mkdir -p $(@D)
	$(CXX) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

check-four-color-semantic-input: build/four-color/semantic-input-test build/four-color/independent-check check-solution
	python3 tests/test-four-color-semantic-input.py
.PHONY: check-four-color-semantic-input
check: check-four-color-semantic-input

build/four-color/bit-path-test: build/prover/sets/boolean-support.o build/prover/four-color/interpreter-laws.o build/prover/lists/theorems.o build/prover/sets/theorems.o build/prover/sets/cardinals.o build/prover/arithmetic/theorems.o build/definitions/numerals.o build/tests/four-color-bit-path.o build/prover/four-color/bit-path.o build/prover/four-color/bit-tuple.o build/definitions/four-color/bit-tuple.o $(COMMON) $(FOUR_COLOR_FINITARY_BASE) $(FOUR_COLOR_FINITARY_DEFINITIONS) build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	@mkdir -p $(@D)
	$(CXX) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

check-four-color-bit-path: build/four-color/bit-path-test build/four-color/independent-check check-solution
	python3 tests/test-four-color-bit-path.py
.PHONY: check-four-color-bit-path
check: check-four-color-bit-path

# Direct Boolean pattern witnesses for the experimental at-most compiler.
build/four-color/count-cubes-test: build/tests/four-color-count-cubes.o build/prover/four-color/cube-facts.o $(COMMON) $(DEFINITIONS) build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	$(CXX) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/four-color/count-groups-test: build/tests/four-color-count-groups.o build/prover/four-color/cube-facts.o build/prover/four-color/experiment/scalar-count.o build/definitions/four-color/scalar-count.o build/definitions/four-color/structure.o build/definitions/four-color/encoding.o build/definitions/four-color/ordered-trees.o build/definitions/four-color/bulk-tables.o build/definitions/four-color/bit-tuple.o $(COMMON) $(FOUR_COLOR_FINITARY_BASE) $(FOUR_COLOR_FINITARY_DEFINITIONS) $(FOUR_COLOR_STRUCTURAL_PROOFS) build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	$(CXX) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

.PHONY: check-four-color-scalar-count
check-four-color-scalar-count: build/four-color/count-cubes-test build/four-color/count-groups-test build/four-color/independent-check check-solution
	python3 tests/test-four-color-count-cubes.py
	python3 tests/test-four-color-count-groups.py

.PHONY: check-four-color-scalar-bound
check-four-color-scalar-bound: build/four-color/guarded-bound-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-scalar-bound.py

.PHONY: check-four-color-guarded-scalar
check-four-color-guarded-scalar: build/four-color/guarded-bound-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-guarded-scalar.py

.PHONY: check-four-color-source-containment
check-four-color-source-containment: build/four-color/guarded-bound-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-source-containment.py

.PHONY: check-four-color-signed-counts
.PHONY: check-four-color-catalog-extraction
check-four-color-catalog-extraction: build/four-color/guarded-bound-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-catalog-extraction.py

.PHONY: check-four-color-source-factoring
check-four-color-source-factoring: build/four-color/structure-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-source-factoring.py

.PHONY: check-four-color-rearrangement
check-four-color-rearrangement: build/four-color/structure-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-rearrangement.py

.PHONY: check-four-color-table-lengths
.PHONY: check-four-color-orbit-counts
.PHONY: check-four-color-cardinal-euler
check-four-color-cardinal-euler: build/four-color/structure-certificate build/four-color/guarded-bound-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-cardinal-euler.py

.PHONY: check-four-color-balanced-catalog
check-four-color-balanced-catalog: build/four-color/guarded-bound-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-balanced-catalog.py

# Bounded diagnostics for the source-certificate redesign. The construction
# audit is host-only; source profiling additionally runs both proof checkers.
.PHONY: check-four-color-construction-trace check-four-color-source-profile
check-four-color-construction-trace:
	timeout --kill-after=2s 20s python3 tests/test-four-color-construction-trace.py
check-four-color-source-profile: build/four-color/guarded-bound-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-source-profile.py

.PHONY: check-four-color-orbit-positions
check-four-color-orbit-positions: build/four-color/structure-certificate build/four-color/guarded-bound-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-orbit-positions.py

check-four-color-orbit-counts: build/four-color/structure-certificate build/four-color/guarded-bound-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-orbit-counts.py

check-four-color-table-lengths: build/four-color/structure-certificate build/four-color/guarded-bound-certificate build/four-color/independent-check check-solution
	UM4CT_TABLE_LENGTHS=2 UM4CT_TEST_REPORT=build/four-color/table-length-structure.json python3 tests/test-four-color-rearrangement.py
	UM4CT_TABLE_LENGTHS=2 python3 tests/test-four-color-catalog-extraction.py > build/four-color/table-length-catalog.json

check-four-color-signed-counts: build/four-color/guarded-bound-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-signed-counts.py

.PHONY: check-four-color-semantic-integration check-four-color-signed-live check-four-color-signed-prefix
.PHONY: check-proof-window
check-proof-window: build/tests/optimize-proof check-solution build/four-color/independent-check
	python3 tests/test-proof-window.py
.PHONY: check-four-color-window
check-four-color-window: four-color-replay-tools
	python3 tests/test-four-color-window.py
.PHONY: check-four-color-checkpoint
check-four-color-checkpoint: four-color-replay-tools
	python3 tests/test-four-color-checkpoint.py
.PHONY: check-four-color-finitary-export
check-four-color-finitary-export: four-color-replay-tools
	python3 tests/test-four-color-finitary-export.py
.PHONY: check-four-color-lazy-preparation
check-four-color-lazy-preparation: four-color-replay-tools
	python3 tests/test-four-color-lazy-preparation.py
.PHONY: check-four-color-template-sharing
check-four-color-template-sharing: four-color-replay-tools
	python3 tests/test-four-color-template-sharing.py
.PHONY: check-four-color-witness-retention
check-four-color-witness-retention: build/four-color/guarded-bound-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-diagnostic-input.py
	python3 tests/test-four-color-witness-retention.py
build/four-color/archive-audit: prover/four-color/experiment/archive-audit.cpp
	@mkdir -p $(@D)
	$(CXX) -O2 -g -Wall -Wextra -std=c++17 $< -o $@
.PHONY: check-four-color-archive-audit
check-four-color-archive-audit: build/four-color/archive-audit
	python3 tests/test-four-color-archive-audit.py
check-four-color-semantic-integration: build/four-color/hubcap-assembly-certificate build/four-color/presentation-certificate build/four-color/independent-check check-solution
	python3 tests/test-four-color-semantic-integration.py
check-four-color-signed-live: build/four-color/flip-certificate build/four-color/independent-check check-solution
	UM4CT_KERNEL_CALL_BUDGET=6000000 python3 tests/test-four-color-shared-source.py --signed-bounds
check-four-color-signed-prefix: four-color-replay-tools
	UM4CT_KERNEL_CALL_BUDGET=6000000 python3 tests/test-four-color-prefix.py --signed-bounds
