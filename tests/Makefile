# Regression tests and auxiliary test programs; included by the root Makefile.

build/tests/test: $(COMMON) build/tests/test.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/tests/test-ite: $(COMMON) build/tests/test-ite.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/tests/test-eq: $(COMMON) build/tests/test-eq.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/tests/test-ctx: $(COMMON) build/tests/test-ctx.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/tests/test-quant: $(COMMON) build/proof-stream.o build/prover/core/export.o \
    build/prover/core/record.o build/tests/test-quant.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/tests/test-binder-extensionality: $(COMMON) build/tests/test-binder-extensionality.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/tests/test-iunion-context: $(COMMON) build/proof-stream.o build/prover/core/export.o \
    build/prover/core/record.o build/tests/test-iunion-context.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/tests/test-set: $(COMMON) build/tests/test-set.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/tests/test-functions: $(COMMON) build/prover/cantor-bernstein/construction.o \
    build/prover/cantor-bernstein/graph.o build/prover/cantor-bernstein/functions.o \
    build/tests/test-functions.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/tests/test-proof-cache: $(COMMON) build/proof-stream.o build/prover/core/export.o \
    build/prover/core/record.o build/tests/test-proof-cache.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/tests/test-proof-equality: $(COMMON) build/proof-stream.o build/prover/core/export.o \
    build/prover/core/record.o build/tests/test-proof-equality.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/tests/test-proof-profile: build/prover/core/profile.o build/tests/test-proof-profile.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/tests/test-proof-budget: $(COMMON) build/proof-stream.o build/prover/core/export.o \
    build/prover/core/record.o build/tests/test-proof-budget.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

.PHONY: check-proof-budget
check-proof-budget: build/tests/test-proof-budget
	python3 tests/test-proof-budget.py

build/tests/test-proof-recipes: $(COMMON) build/proof-stream.o build/prover/core/export.o \
    build/prover/core/record.o build/tests/test-proof-recipes.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/tests/test-proof-constants: $(COMMON) build/proof-stream.o build/prover/core/export.o \
    build/prover/core/record.o build/tests/test-proof-constants.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/tests/test-math-recipes: $(COMMON) build/prover/cantor-bernstein/construction.o \
    build/prover/cantor-bernstein/graph.o build/prover/cantor-bernstein/functions.o \
    build/proof-stream.o build/prover/core/export.o build/prover/core/record.o \
    build/tests/test-math-recipes.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/tests/test-logic: $(COMMON) build/tests/test-logic.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/tests/test-theory: build/kernel.o build/prover/core/theory.o build/prover/core/profile.o build/tests/test-theory.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/tests/test-axioms: build/kernel.o build/axiom-declarations.o build/axioms.o \
    build/tests/test-axioms.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/tests/sat/prove-clauses: $(BOOLEAN) build/theorem-dump.o build/snapshot.o build/proof-stream.o \
    build/prover/core/export.o build/prover/core/record.o build/sat/clauses.o build/sat/prover.o \
    build/sat/proving-clauses.o build/tests/sat/prove-clauses.o build/proof-file.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/tests/sat/check-clauses: build/kernel.o build/theorem-dump.o build/snapshot.o build/proof-stream.o \
    build/sat/clauses.o build/tests/sat/check-clauses.o build/proof-file.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/tests/sat/test-equality: $(BOOLEAN) build/proof-stream.o build/prover/core/export.o \
    build/prover/core/record.o build/sat/equality.o build/tests/sat/test-equality.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/tests/optimize-proof: build/prover/core/theory.o build/kernel.o build/theorem-dump.o build/snapshot.o build/proof-stream.o \
    build/prover/core/export.o build/prover/core/profile.o build/prover/core/record.o \
    build/tests/support/optimize-proof.o build/proof-file.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/tests/test-theorem-dump: build/kernel.o build/print-dump-library.o build/print-context.o build/print-numerals.o build/theorem-dump.o build/snapshot.o \
    build/tests/test-theorem-dump.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/tests/test-print-theorems: build/kernel.o build/print-dump-library.o build/print-context.o build/print-numerals.o build/tests/test-print-theorems.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/tests/test-print-expanded: build/kernel.o build/print-dump-library.o build/print-context.o build/print-numerals.o build/tests/test-print-expanded.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/tests/test-setup: $(BOOTSTRAP) build/tests/test-setup.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/tests/test-fol: $(COMMON) build/tests/test-fol.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/tests/test-preimage: $(COMMON) build/prover/cantor-bernstein/construction.o \
    build/prover/cantor-bernstein/graph.o build/prover/cantor-bernstein/functions.o \
    build/prover/cantor-bernstein/function-form.o build/prover/cantor-bernstein/preimage-fixed.o \
    build/prover/cantor-bernstein/preimage.o build/tests/test-preimage.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/tests/test-ite-rewrite: $(COMMON) build/proof-stream.o build/prover/core/export.o \
    build/prover/core/record.o build/tests/test-ite-rewrite.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

check-universes: build-axioms print-dump definitions/build-cantor-bernstein-challenge prover/prove-cantor-bernstein check-solution sat/build-challenge sat/prove-lrat
	python3 tests/test-universes.py

check-fragments: build-axioms print-dump definitions/build-cantor-bernstein-challenge prover/prove-cantor-bernstein check-solution
	python3 tests/test-fragments.py

check-sat: check-proof-compression sat/build-challenge build/tests/sat/prove-clauses \
    build/tests/sat/check-clauses sat/prove-lrat sat/disprove-model build/tests/sat/test-equality build/tests/sat/test-signed \
    check-solution build-axioms print-dump build/tests/sat/test-lrat-plan
	./build/tests/sat/test-lrat-plan
	python3 tests/sat/test-encoding.py
	python3 tests/sat/test-clauses.py
	./build/tests/sat/test-equality
	./build/tests/sat/test-signed
	python3 tests/sat/test-lrat.py
	python3 tests/sat/test-model.py
	python3 tests/sat/test-foundation.py

check-proof-compression: sat/build-challenge build/tests/sat/prove-clauses \
    build/tests/sat/check-clauses sat/prove-lrat check-solution build-axioms \
    build/tests/optimize-proof
	python3 tests/test-proof-compression.py

check-proof-export: build/tests/optimize-proof check-solution
	python3 tests/test-proof-export.py

.PHONY: check-proof-slots
check-proof-slots: proof-slots
	python3 tests/test-proof-slots.py

build/tests/prove-inconsistency: $(BOOLEAN) build/theorem-dump.o build/snapshot.o build/proof-stream.o \
    build/prover/core/export.o build/prover/core/record.o build/tests/prove-inconsistency.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

check-replay: check-solution definitions/build-cantor-bernstein-challenge build-axioms print-dump build/tests/prove-inconsistency
	python3 tests/test-proof-replay.py

check-cantor-bernstein-replay: check-replay check-proof-export prover/prove-cantor-bernstein \
    build/tests/test-functions build/tests/test-preimage
	./build/tests/test-functions
	! ./build/tests/test-functions bad-projection-value
	! ./build/tests/test-functions bad-projection-member
	! ./build/tests/test-functions bad-projection-guard
	! ./build/tests/test-functions bad-image-body
	./build/tests/test-preimage
	python3 tests/test-cantor-bernstein-replay.py

check-dump: build/tests/test-theorem-dump build-axioms print-dump
	./build/tests/test-theorem-dump
	python3 tests/test-print-dump.py
	python3 tests/test-print-options.py

.PHONY: check-smt
check-smt: smt/build-challenge smt/check-conflicts smt/prove-cnf smt/prove-conflicts smt/prove-lrat check-solution build-axioms print-dump
	python3 tests/smt/test-encoding.py
	python3 tests/smt/test-conflicts.py
	python3 tests/smt/test-solver.py
	python3 tests/smt/test-conflict-proofs.py
	python3 tests/smt/test-full-proof.py

check: check-determinism check-file-errors check-fragments check-universes check-sat check-smt check-proof-slots build/tests/test-ite-rewrite \
    check-dump check-cantor-bernstein-replay build/tests/test-proof-cache \
    build/tests/test-proof-equality build/tests/test-proof-profile build/tests/test-proof-recipes \
    build/tests/test-proof-constants build/tests/test-math-recipes build/tests/test-print-expanded \
    build/tests/test-print-theorems build-axioms build/tests/test-axioms build/tests/test-setup \
    build/tests/test build/tests/test-ite build/tests/test-eq build/tests/test-ctx \
    build/tests/test-quant build/tests/test-binder-extensionality build/tests/test-iunion-context build/tests/test-set build/tests/test-logic build/tests/test-theory \
    build/tests/test-fol
	./build/tests/test-proof-cache
	./build/tests/test-proof-profile
	./build/tests/test-ite-rewrite
	! ./build/tests/test-ite-rewrite bad-selection
	! ./build/tests/test-ite-rewrite bad-condition
	! ./build/tests/test-ite-rewrite bad-chain
	! ./build/tests/test-ite-rewrite bad-operation
	! ./build/tests/test-ite-rewrite bad-round
	! ./build/tests/test-ite-rewrite bad-meet-round
	! ./build/tests/test-ite-rewrite bad-meet-opaque
	! ./build/tests/test-ite-rewrite bad-nested-opaque
	! ./build/tests/test-ite-rewrite bad-opaque
	! ./build/tests/test-ite-rewrite bad-support
	! ./build/tests/test-ite-rewrite bad-truth
	./build/tests/test-proof-equality
	! ./build/tests/test-proof-equality bad-guard
	! ./build/tests/test-proof-equality bad-argument
	! ./build/tests/test-proof-equality bad-reverse
	./build/tests/test-proof-recipes
	! ./build/tests/test-proof-recipes bad-comp
	! ./build/tests/test-proof-recipes bad-right-comp
	! ./build/tests/test-proof-recipes bad-binary-comp
	! ./build/tests/test-proof-recipes bad-round
	./build/tests/test-proof-constants
	./build/tests/test-math-recipes
	! ./build/tests/test-math-recipes bad-inverse
	! ./build/tests/test-math-recipes bad-quant-one
	! ./build/tests/test-math-recipes bad-quant-two
	! ./build/tests/test-math-recipes bad-quant-three
	! ./build/tests/test-math-recipes bad-quant-all
	! ./build/tests/test-math-recipes bad-set-image-one
	! ./build/tests/test-math-recipes bad-set-image-two
	! ./build/tests/test-math-recipes bad-set-select-one
	! ./build/tests/test-math-recipes bad-set-select-two
	./build/tests/test-print-expanded
	./build/tests/test-print-theorems
	./build/tests/test-axioms
	./build/tests/test-axioms memoization
	! ./build/tests/test-axioms repeat
	! ./build/tests/test-axioms overwrite-axiom
	! ./build/tests/test-axioms overwrite-definition
	! ./build/tests/test-axioms overwrite-derived
	./build/tests/test-setup
	./build/tests/test-setup duplicate-import
	! ./build/tests/test-setup bad-import
	./build/tests/test
	./build/tests/test-ite
	./build/tests/test-eq
	./build/tests/test-ctx
	./build/tests/test-quant
	./build/tests/test-binder-extensionality
	./build/tests/test-iunion-context
	./build/tests/test-set
	./build/tests/test-logic
	! ./build/tests/test-logic bad-close
	! ./build/tests/test-logic bad-round
	! ./build/tests/test-logic bad-weaken
	! ./build/tests/test-logic bad-eq-rewrite-guard
	! ./build/tests/test-logic bad-eq-rewrite-source
	! ./build/tests/test-logic bad-eq-argument
	! ./build/tests/test-logic bad-congruence-guard
	! ./build/tests/test-logic bad-apply-guard
	! ./build/tests/test-logic bad-apply-argument
	! ./build/tests/test-logic bad-contradiction-guard
	! ./build/tests/test-logic bad-contradiction-claims
	! ./build/tests/test-logic bad-refute-guard
	! ./build/tests/test-logic bad-refute-claims
	! ./build/tests/test-logic bad-meet-chain
	! ./build/tests/test-logic bad-meet-conjoin
	! ./build/tests/test-logic bad-meet-refute
	! ./build/tests/test-logic bad-cases-guard
	! ./build/tests/test-logic bad-cases-result
	! ./build/tests/test-logic bad-witness
	! ./build/tests/test-logic bad-inverse
	! ./build/tests/test-logic bad-set-inverse
	! ./build/tests/test-logic bad-membership
	./build/tests/test-theory
	./build/tests/test-fol
	! ./build/tests/test-fol bad-operator-unary
	! ./build/tests/test-fol bad-operator-mask
	! ./build/tests/test-fol bad-application-endpoint
	! ./build/tests/test-fol bad-all
	! ./build/tests/test-fol bad-exists
	! ./build/tests/test-fol bad-atoms
	! ./build/tests/test-fol bad-rebased
	! ./build/tests/test-fol bad-extract
	! ./build/tests/test-fol bad-round
	! ./build/tests/test-fol bad-fold
	! ./build/tests/test-fol bad-align-guard
	! ./build/tests/test-fol bad-align-eta
	! ./build/tests/test-fol bad-align-shape
	! ./build/tests/test-fol bad-bounded-limit
	! ./build/tests/test-fol bad-bounded-boundary
	! ./build/tests/test-fol bad-bounded-guard
	! ./build/tests/test-fol bad-bounded-eta

check-file-errors: build-axioms definitions/build-cantor-bernstein-challenge prover/prove-cantor-bernstein print-dump check-solution \
    build/tests/optimize-proof sat/build-challenge sat/disprove-model sat/prove-lrat \
    build/tests/sat/prove-clauses build/tests/sat/check-clauses
	python3 tests/test-file-errors.py

.PHONY: tests check-universes check-fragments check-sat check-proof-compression check-proof-export check-replay check-cantor-bernstein-replay check-dump check check-file-errors
tests: build/tests/test build/tests/test-ite build/tests/test-eq build/tests/test-ctx \
    build/tests/test-quant build/tests/test-set \
    build/tests/test-functions build/tests/test-proof-cache build/tests/test-proof-equality \
    build/tests/test-proof-profile build/tests/test-proof-recipes build/tests/test-proof-constants \
    build/tests/test-math-recipes build/tests/test-logic build/tests/test-theory \
    build/tests/test-axioms build/tests/sat/prove-clauses build/tests/sat/check-clauses \
    build/tests/sat/test-equality build/tests/optimize-proof build/tests/test-theorem-dump \
    build/tests/test-print-theorems build/tests/test-print-expanded build/tests/test-setup \
    build/tests/test-fol build/tests/test-preimage \
    build/tests/test-ite-rewrite

.PHONY: check-determinism
check-determinism: $(PROGRAMS)
	python3 tests/test-deterministic-builders.py

# Every signed leaf polarity is derived from Boolean axioms and replayed.
build/tests/sat/test-signed: $(BOOLEAN) build/proof-stream.o build/prover/core/export.o \
    build/prover/core/record.o build/sat/equality.o build/tests/sat/test-signed.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/tests/sat/test-lrat-plan: $(BOOLEAN) build/proof-stream.o build/prover/core/export.o \
    build/prover/core/record.o build/sat/equality.o $(SAT_LRAT) build/tests/sat/test-lrat-plan.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/tests/test-lemma-store: $(BOOLEAN) build/proof-stream.o build/prover/core/export.o \
    build/prover/core/record.o build/tests/test-lemma-store.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

.PHONY: check-axiom-lookup
check-axiom-lookup: all build/tests/test-lemma-store
	python3 tests/test-axiom-lookup.py

check: check-axiom-lookup

build/tests/test-definitions: $(COMMON) $(DEFINITIONS) build/prover/core/definition-state.o \
    build/prover/cantor-bernstein/theorem.o build/prover/cantor-bernstein/construction.o \
    build/prover/cantor-bernstein/graph.o build/prover/cantor-bernstein/functions.o \
    build/prover/cantor-bernstein/function-form.o build/prover/cantor-bernstein/preimage-fixed.o \
    build/prover/cantor-bernstein/preimage.o build/proof-stream.o build/prover/core/export.o \
    build/prover/core/record.o build/tests/test-definitions.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

.PHONY: check-definitions
check-definitions: all build/tests/test-definitions
	python3 tests/test-definitions.py

check: check-definitions

build/tests/test-state: $(BOOLEAN) build/proof-stream.o build/prover/core/export.o \
    build/prover/core/record.o build/tests/test-state.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

.PHONY: check-state
check-state: all build/tests/test-state
	python3 tests/test-state.py

check: check-state

build/tests/test-metadata-index: build/kernel.o build/theorem-dump.o build/snapshot.o build/tests/test-metadata-index.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

.PHONY: check-metadata-index
check-metadata-index: build/tests/test-metadata-index
	./build/tests/test-metadata-index

check: check-metadata-index

.PHONY: check-set-theory
check-set-theory: definitions/build-set-theory-challenge prover/prove-set-theory build-axioms print-dump check-solution
	python3 tests/test-set-theory.py

check: check-set-theory

.PHONY: check-arithmetic
check-arithmetic: build-axioms print-dump check-solution definitions/build-arithmetic-challenge prover/prove-arithmetic
	python3 tests/test-arithmetic.py
check: check-arithmetic

# Numeral construction is independent of proving code.
build/tests/test-numerals: build/kernel.o build/theorem-dump.o build/snapshot.o $(DEFINITIONS) build/tests/test-numerals.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

.PHONY: check-numerals
check-numerals: build/tests/test-numerals definitions/number-demo build-axioms print-dump
	python3 tests/test-numerals.py

check-dump: check-numerals

build/tests/test-numeral-add: $(COMMON) $(DEFINITIONS) build/prover/sets/theorems.o build/prover/arithmetic/theorems.o build/proof-stream.o build/prover/core/export.o build/prover/core/record.o build/tests/test-numeral-add.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

.PHONY: check-numeral-add
check-numeral-add: build/tests/test-numeral-add build-axioms check-solution
	python3 tests/test-numeral-add.py
check-arithmetic: check-numeral-add

.PHONY: check-numeral-mul
check-numeral-mul: build/tests/test-numeral-add build-axioms check-solution
	python3 tests/test-numeral-add.py --mul
check-arithmetic: check-numeral-mul

.PHONY: check-digicons
check-digicons: check-numerals build/tests/test-numeral-add build-axioms check-solution
	python3 tests/test-digicons-arithmetic.py
check-arithmetic: check-digicons

.PHONY: check-rationals
check-rationals: build-axioms print-dump definitions/build-rational-challenge
	python3 tests/test-rationals.py
.PHONY: check-rational-proofs
check-rational-proofs: build-axioms definitions/build-rational-challenge prover/prove-rationals check-solution
	python3 tests/test-rational-proofs.py
check: check-rationals

.PHONY: check-lra-encoding
check-lra-encoding: build-axioms print-dump smt/build-lra-challenge
	python3 tests/smt/test-lra-encoding.py
check: check-lra-encoding

.PHONY: check-numeral-signed
check-numeral-signed: build/tests/test-numeral-add build-axioms check-solution
	python3 tests/test-numeral-signed.py
check-arithmetic: check-numeral-signed

build/tests/test-rational-calculation: $(COMMON) $(DEFINITIONS) build/prover/sets/theorems.o build/prover/arithmetic/theorems.o build/prover/rationals/theorems.o build/proof-stream.o build/prover/core/export.o build/prover/core/record.o build/tests/test-rational-calculation.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -lgmp -o $@

.PHONY: check-rational-calculation
check-rational-calculation: build/tests/test-rational-calculation build-axioms check-solution
	python3 tests/test-rational-calculation.py
check-rational-proofs: check-rational-calculation

build/tests/smt/test-lra-clauses: $(COMMON) $(DEFINITIONS) build/smt/lra-encoding.o build/smt/lra-boolean.o build/tests/smt/test-lra-clauses.o build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

.PHONY: check-lra-clauses
check-lra-clauses: build-axioms smt/build-lra-challenge build/tests/smt/test-lra-clauses check-solution
	python3 tests/smt/test-lra-clauses.py
check: check-lra-clauses

build/tests/smt/test-lra-normalize: $(COMMON) $(DEFINITIONS) build/prover/sets/theorems.o build/prover/arithmetic/theorems.o build/prover/rationals/theorems.o build/smt/lra-encoding.o build/smt/lra-normalize.o build/smt/linear-normalize.o build/tests/smt/test-lra-normalize.o build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -lgmp -o $@

.PHONY: check-lra
check-lra: build-axioms smt/build-lra-challenge smt/prove-lra check-solution
	python3 tests/smt/test-lra.py
check: check-lra

build/tests/test-certificate-reader: $(COMMON) $(DEFINITIONS) build/smt/lra-encoding.o build/tests/smt/test-certificate-reader.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

.PHONY: check-certificate-reader
check-certificate-reader: build/tests/test-certificate-reader
	python3 tests/smt/test-certificate-reader.py
check-lia check-lra: check-certificate-reader

.PHONY: check-lra-normalize
check-lra-normalize: build-axioms smt/build-lra-challenge build/tests/smt/test-lra-normalize check-solution
	python3 tests/smt/test-lra-normalize.py
check-lra: check-lra-normalize

build/tests/test-lia-laws: $(COMMON) $(DEFINITIONS) build/prover/sets/theorems.o build/prover/arithmetic/theorems.o build/tests/smt/test-lia-laws.o build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/tests/test-lia-normalize-cache: $(COMMON) $(DEFINITIONS) build/prover/sets/theorems.o build/prover/arithmetic/theorems.o build/smt/lra-encoding.o build/smt/lia-normalize.o build/smt/linear-normalize.o build/tests/smt/test-lia-normalize-cache.o build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -lgmp -o $@

.PHONY: check-lia
check-lia: build-axioms print-dump smt/build-lia-challenge smt/prove-lia build/tests/test-lia-laws build/tests/test-lia-normalize-cache check-solution
	python3 tests/smt/test-lia.py
check: check-lia

.PHONY: check-tptp
check-tptp: build-axioms print-dump tptp/build-challenge
	python3 tptp/test-encoding.py
check: check-tptp

build/tests/tptp/check-preprocess: build/kernel.o build/snapshot.o build/theorem-dump.o build/proof-stream.o build/tptp/test-replay.o
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

.PHONY: check-tptp-preprocess
check-tptp-preprocess: build-axioms tptp/build-challenge tptp/preprocess build/tests/tptp/check-preprocess
	python3 tptp/test-preprocess.py
check: check-tptp-preprocess

build/tests/test-boolean-prover: $(BOOLEAN) build/proof-stream.o build/prover/core/export.o build/prover/core/record.o build/tests/test-boolean-prover.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@
.PHONY: check-boolean-prover
check-boolean-prover: build/tests/test-boolean-prover
	./build/tests/test-boolean-prover
check: check-boolean-prover

build/tests/test-replay-options: $(TPTP_ENGINE) build/tests/tptp/test-replay-options.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

.PHONY: check-tptp-ir
check-tptp-ir: build/tests/test-replay-options build-axioms tptp/build-challenge tptp/prove-ir check-solution build/tests/test-term-layout build/tests/test-model-substitution build/tests/test-formula-order build/tests/test-fol-planning
	python3 tptp/test-replay-options.py
	python3 tptp/test-ir.py
	python3 tptp/test-clause-path.py
	./build/tests/test-term-layout
	./build/tests/test-model-substitution
	./build/tests/test-formula-order
	./build/tests/test-fol-planning
	python3 tptp/test-definitions.py
	python3 tptp/test-motives.py
	python3 tptp/test-proof-forms.py
	python3 tptp/test-avatar.py
	python3 tptp/test-avatar.py --extra-assumptions
	python3 tptp/test-avatar-propagation.py
	python3 tptp/test-replay-lemmas.py
	python3 tptp/test-extra-model.py
check: check-tptp-ir

build/tests/test-term-layout: build/tests/tptp/test-term-layout.o build/tptp/term-layout.o build/tptp/ir.o
	$(CC) $(CFLAGS) $(LDFLAGS) $^ -o $@

build/tests/test-formula-order: $(COMMON) build/tptp/formula-order.o build/tests/tptp/test-formula-order.o \
    build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

build/tests/test-fol-planning: $(COMMON) build/tests/test-fol-planning.o \
    build/proof-stream.o build/prover/core/export.o build/prover/core/record.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

# Unary-filter reconstruction, checked with the independent unchanged kernel.
.PHONY: check-sat-filters
check-sat-filters: sat/prove-lrat sat/build-challenge build-axioms check-solution build/tests/sat/test-lrat-plan
	MICROMATH_SAT_FILTERS=1 ./build/tests/sat/test-lrat-plan
	MICROMATH_SAT_FILTERS=1 python3 tests/sat/test-lrat.py
	python3 tests/sat/test-filters.py
	python3 tests/sat/test-filter-goals.py
	python3 tests/sat/test-filter-small.py
	python3 tests/sat/test-filter-lifetimes.py
	python3 tests/sat/test-filter-lazy.py
	python3 tests/sat/test-filter-input.py
	python3 tests/sat/test-filter-policy.py

build/tests/test-model-substitution: $(COMMON) build/tptp/model-substitution.o build/tptp/split-guards.o build/tptp/extra-model.o \
    build/proof-stream.o build/prover/core/export.o build/prover/core/record.o \
    build/tests/tptp/test-model-substitution.o
	$(CC) $(CFLAGS) $(LDFLAGS) $(RECORD_FLAGS) $^ -o $@

# Exercise the same fixtures and exact small-clause costs with CNF in literals.
.PHONY: check-sat-filters-embedded
check-sat-filters-embedded:
	MICROMATH_FILTER_EMBED_CNF=1 $(MAKE) check-sat-filters

.PHONY: check-python-axioms
check-python-axioms: build-axioms definitions/build-cantor-bernstein-challenge prover/prove-cantor-bernstein check-solution
	python3 tests/test-python-axioms.py

check: check-python-axioms

.PHONY: check-cardinal-definitions
check-cardinal-definitions: build-axioms print-dump definitions/build-cardinal-challenge
	python3 tests/test-cardinal-definitions.py
check: check-cardinal-definitions

.PHONY: check-cardinal-proofs
check-cardinal-proofs: build-axioms definitions/build-cardinal-challenge prover/prove-cardinals definitions/build-set-theory-challenge prover/prove-set-theory definitions/build-arithmetic-challenge prover/prove-arithmetic check-solution
	python3 tests/test-cardinal-proofs.py
check: check-cardinal-proofs

.PHONY: check-ranks
check-ranks: build-axioms print-dump check-solution definitions/build-rank-challenge prover/prove-ranks definitions/build-set-theory-challenge prover/prove-set-theory
	python3 tests/test-ranks.py
check: check-ranks
