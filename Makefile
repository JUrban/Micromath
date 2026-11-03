# Micromath: build the programs used in README.md.
.DEFAULT_GOAL := all
CC = gcc
CFLAGS ?= -g -Wall -Wextra
CPPFLAGS += -I. -Iprover -Isat

PROGRAMS := build-axioms print-dump build-cantor-bernstein-challenge prove-cantor-bernstein check-solution proof-slots \
    sat/build-challenge sat/prove-lrat sat/disprove-model smt/build-challenge smt/check-conflicts smt/prove-cnf smt/prove-conflicts smt/prove-lrat

BOOLEAN = build/kernel.o build/axiom-declarations.o build/axioms.o build/prover/theory.o \
    build/prover/proof-cache.o build/prover/proof-profile.o build/prover/proof-recipes.o \
    build/prover/proof-constants.o build/prover/setup-bool.o build/prover/proving-bool.o build/prover/proving-meet.o
BOOTSTRAP = $(BOOLEAN) build/prover/proof-recipes-standard.o build/prover/setup.o \
    build/prover/proving-ctx.o build/prover/proving-ite.o
COMMON = $(BOOTSTRAP) build/prover/proving-eq.o build/prover/proving-quant.o build/prover/proving-binder.o \
    build/prover/proving-set.o build/prover/proving-set-context.o build/prover/proving-logic.o \
    build/prover/proving-fol.o build/prover/proving-ite-rewrite.o

# Only proof-generating programs intercept kernel calls for recording.
RECORD_CALLS = new_node_opaque new_node_def rule_proj1 rule_proj2 rule_refl rule_substitute1 rule_substitute2 _set_thm
RECORD_FLAGS = $(foreach call,$(RECORD_CALLS),-Wl,--wrap=$(call))

.PHONY: all clean
all: $(PROGRAMS)

# Keep object/dependency files out of the source directories.
build/%.o: %.c
	@mkdir -p $(@D)
	$(CC) $(CPPFLAGS) $(CFLAGS) -MMD -MP -c $< -o $@

build-axioms: build/kernel.o build/axiom-declarations.o build/axioms.o \
    build/theorem-dump.o build/build-axioms.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

print-dump: build/kernel.o build/theorem-dump.o build/print-dump.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build-cantor-bernstein-challenge: build/kernel.o build/theorem-dump.o build/challenge-cantor-bernstein.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

sat/build-challenge: build/kernel.o build/theorem-dump.o build/sat/build-challenge.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

smt/build-challenge: build/kernel.o build/theorem-dump.o build/smt/build-challenge.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/smt/primo.o build/smt/congruence.o: CFLAGS += -O2
smt/check-conflicts: build/smt/primo.o build/smt/congruence.o build/smt/check-conflicts.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

smt/prove-cnf: build/smt/primo.o build/smt/congruence.o build/smt/abstraction.o build/smt/prove-cnf.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

smt/prove-conflicts: $(COMMON) build/smt/primo.o build/smt/congruence.o build/smt/proving-conflicts.o build/smt/prove-conflicts.o \
    build/theorem-dump.o build/proof-stream.o build/prover/proof-export.o build/prover/record-proof.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

smt/prove-lrat: $(COMMON) build/smt/primo.o build/smt/congruence.o build/smt/abstraction.o \
    build/smt/proving-conflicts.o build/smt/prove-lrat.o build/sat/clauses.o build/sat/proving-clauses.o \
    build/sat/equality.o build/sat/proving-signed.o build/sat/lrat.o build/theorem-dump.o build/proof-stream.o \
    build/prover/proof-export.o build/prover/record-proof.o build/proof-file.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

sat/prove-lrat: build/sat/encoding.o $(BOOLEAN) build/theorem-dump.o build/proof-stream.o \
    build/prover/proof-export.o build/prover/record-proof.o build/sat/clauses.o build/sat/prover.o \
    build/sat/proving-clauses.o build/sat/equality.o build/sat/proving-signed.o build/sat/lrat.o build/sat/prove-lrat.o build/proof-file.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

sat/disprove-model: build/sat/encoding.o $(BOOLEAN) build/theorem-dump.o build/proof-stream.o \
    build/prover/proof-export.o build/prover/record-proof.o build/proof-file.o build/sat/clauses.o \
    build/sat/prover.o build/sat/disprove-model.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

check-solution: build/kernel.o build/theorem-dump.o build/proof-stream.o build/check-solution.o \
    build/proof-file.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

proof-slots: build/kernel.o build/proof-stream.o build/proof-file.o build/proof-slots.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

prove-cantor-bernstein: $(COMMON) build/prover/proving-cantor-bernstein.o \
    build/prover/proving-cantor-bernstein-graph.o build/prover/proving-functions.o \
    build/prover/proving-cantor-bernstein-functions.o build/prover/proving-preimage-fixed.o \
    build/prover/proving-preimage.o build/theorem-dump.o build/proof-stream.o \
    build/prover/proof-export.o build/prover/record-proof.o build/prover/prove-cantor-bernstein.o \
    build/proof-file.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

include tests/Makefile

-include $(wildcard build/*.d build/prover/*.d build/sat/*.d build/smt/*.d build/tests/*.d build/tests/sat/*.d build/tests/support/*.d)

# User-generated .umd/.ump files and the local solver checkout are preserved.
clean:
	rm -rf build
	rm -f $(PROGRAMS)

# The same printer core is exercised directly by the C regression tests.
build/print-dump-library.o: print-dump.c print-dump.h theorem-dump.h
	@mkdir -p $(@D)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DPRINT_DUMP_LIBRARY -MMD -MP -c $< -o $@
