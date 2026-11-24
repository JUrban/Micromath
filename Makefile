# Micromath: build the programs used in README.md.
.DEFAULT_GOAL := all
CC = gcc
CFLAGS ?= -O2 -g -Wall -Wextra
CPPFLAGS += -I. -Isat

PROGRAMS := definitions/number-demo prover/prove-rationals definitions/build-rational-challenge definitions/build-arithmetic-challenge prover/prove-arithmetic  prover/prove-set-theory definitions/build-set-theory-challenge build-axioms print-dump definitions/build-cantor-bernstein-challenge prover/prove-cantor-bernstein check-solution proof-slots \
    sat/build-challenge sat/prove-lrat sat/disprove-model smt/build-challenge smt/build-lra-challenge smt/build-lia-challenge smt/prove-lra smt/prove-lia smt/check-conflicts smt/prove-cnf smt/prove-conflicts smt/prove-lrat tptp/build-challenge tptp/preprocess tptp/prove-ir

# Jordan statement bodies compile independently of the ordered registry.
JORDAN_DEFINITIONS = build/definitions/jordan.o $(patsubst %.c,build/%.o,$(wildcard definitions/jordan/*.c))

DEFINITION_CORE = build/definitions/definition.o build/definitions/auxiliary.o
DEFINITIONS = $(DEFINITION_CORE) build/definitions/functions.o build/definitions/cantor-bernstein.o build/definitions/set-theory.o build/definitions/cardinals.o build/definitions/arithmetic.o build/definitions/numerals.o build/definitions/pairs.o build/definitions/rationals.o

PROGRAMS += definitions/build-universe-challenge prover/prove-universes definitions/build-number-sets
PROGRAMS += definitions/build-real-challenge definitions/build-complex-challenge prover/prove-reals prover/prove-complex
PROGRAMS += prover/prove-topology definitions/build-jordan-challenge
PROGRAMS += definitions/build-list-challenge prover/prove-lists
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
definitions/build-jordan-challenge: build/definitions/lists.o build/kernel.o build/theorem-dump.o build/snapshot.o $(CONTINUUM_DEFINITIONS) build/definitions/complex.o build/definitions/plane-topology.o build/definitions/rectilinear.o build/definitions/grid.o $(JORDAN_DEFINITIONS) build/definitions/arithmetic-notation.o build/definitions/challenge-cli.o build/definitions/build-jordan-challenge.o
	$(CC) $(CFLAGS) $^ -o $@

.PHONY: check-jordan-definitions
check-jordan-definitions: build-axioms print-dump definitions/build-jordan-challenge
	python3 tests/test-jordan-definitions.py
check: check-jordan-definitions

TOPOLOGY_PROVER_LIBRARY = build/definitions/lists.o build/prover/lists/theorems.o $(COMMON) $(CONTINUUM_DEFINITIONS) build/prover/sets/cardinals.o build/prover/sets/ranks.o build/prover/sets/universe-index.o build/prover/sets/number-sets.o build/prover/sets/theorems.o build/prover/arithmetic/theorems.o build/prover/rationals/theorems.o build/prover/sets/regularity.o build/prover/reals/theorems.o build/proof-stream.o build/proof-file.o build/prover/core/export.o build/prover/core/record.o build/prover/core/theory-cli.o build/definitions/complex.o build/prover/complex/theorems.o build/definitions/plane-topology.o build/definitions/rectilinear.o build/definitions/grid.o $(JORDAN_DEFINITIONS) $(PROOF_UNITS_topology:%.c=build/%.o)
prover/prove-topology: $(TOPOLOGY_PROVER_LIBRARY) build/prover/prove-topology.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -lgmp -o $@

build/tests/test-coordinate-view: $(TOPOLOGY_PROVER_LIBRARY) build/tests/test-coordinate-view.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -lgmp -o $@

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
	python3 tests/test-jordan-arcs.py --package jordan

.PHONY: check-proof-dev
check-proof-dev: check-build-flags check-proof-search check-proof-compare check-proof-budget check-proof-plan check-jordan-modules build/tests/test-proof-profile build/tests/test-functions build-axioms definitions/build-cardinal-challenge prover/prove-cardinals check-solution print-dump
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
