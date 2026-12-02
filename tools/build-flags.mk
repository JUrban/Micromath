# Compile configuration dependencies. FORCE checks their contents, but unchanged
# stamps retain their timestamps so neither objects nor executables rebuild.
# Target-private CFLAGS prevent a debug family's flags leaking into prerequisites.
PROOF_DEBUG ?=
PROOF_DEBUG_CFLAGS ?= -O0 -g3 -Wall -Wextra
PROOF_UNITS_topology = prover/topology/theorems.c prover/topology/support.c prover/topology/walk-lists.c prover/topology/coordinate-view.c prover/topology/component-separation.c prover/topology/separator-crossing.c prover/topology/sequence-order.c prover/topology/trapped.c prover/topology/bounded-region.c \
    prover/jordan/edge-traversal.c prover/jordan/edge-sets.c prover/jordan/edge-parity.c prover/jordan/simple-transforms.c prover/jordan/crosscuts.c prover/jordan/k33.c prover/jordan/embeddings.c prover/jordan/short-arms.c prover/jordan/arc-complement.c prover/jordan/arc-exterior.c prover/jordan/subarcs.c prover/topology/closed-cover.c prover/topology/component-count.c prover/topology/corridors.c prover/topology/rectilinear-joining.c prover/jordan/complementary-arcs.c prover/jordan/first-contact.c prover/jordan/square-boundary.c prover/jordan/annulus.c prover/jordan/accessibility.c prover/jordan/arc-surgery.c prover/jordan/outer-crosscut.c prover/jordan/two-crosscuts.c prover/jordan/five-arcs.c prover/jordan/five-arcs-k33.c prover/jordan/cycle-surgery.c prover/jordan/two-connected.c prover/jordan/frame-view.c prover/jordan/grid-integration.c prover/jordan/vertex-sides.c prover/jordan/boundary.c prover/jordan/finite-chains.c prover/jordan/uniform-grid.c prover/jordan/subdivision.c prover/jordan/curve-sampling.c prover/jordan/neighborhood-chain.c prover/jordan/filled-blocks.c prover/jordan/metric-family.c prover/jordan/sample-blocks.c prover/jordan/sample-grid.c prover/jordan/polygon-witness.c prover/jordan/crossings.c \
    prover/jordan/vertical-crossings.c prover/jordan/cyclic-parity.c prover/jordan/path-parity.c prover/jordan/edge-labels.c prover/jordan/row-traversal.c
PROOF_UNITS_topology += prover/topology/oriented-lines.c
PROOF_UNITS_topology += prover/topology/signed-segments.c
PROOF_UNITS_topology += prover/topology/affine-clearance.c
PROOF_UNITS_topology += prover/topology/local-separation.c
PROOF_UNITS_topology += prover/jordan/theta.c
PROOF_UNITS_topology += prover/jordan/theta-regions.c
PROOF_UNITS_topology += prover/jordan/curve-chains.c
PROOF_UNITS_topology += prover/jordan/drawn-paths.c
PROOF_UNITS_topology += prover/graphs/vertex-paths.c
PROOF_UNITS_topology += prover/jordan/ear-splice.c
PROOF_UNITS_topology += prover/topology/regions.c
PROOF_UNITS_cardinals = prover/sets/cardinals.c
PROOF_UNITS_arithmetic = prover/arithmetic/theorems.c
PROOF_UNITS_sets = prover/sets/theorems.c
PROOF_UNITS_reals = prover/reals/theorems.c
PROOF_UNITS_complex = prover/complex/theorems.c
PROOF_UNITS_rationals = prover/rationals/theorems.c
PROOF_UNITS_universes = prover/sets/universe-index.c
PROOF_UNITS_lists = prover/lists/theorems.c
PROOF_UNITS_four-color-finitary = prover/four-color/theorems.c prover/four-color/kempe.c prover/four-color/matchings.c prover/four-color/scans.c prover/four-color/flips.c prover/four-color/compatibility.c prover/four-color/observations.c prover/four-color/covers.cpp
PROOF_UNITS_four-color-finitary += prover/four-color/map-transport.c prover/four-color/map-coloring.c prover/four-color/map-geometry.c
PROOF_UNITS_four-color-finitary += prover/four-color/map-mirror.c
PROOF_UNITS_four-color-finitary += prover/four-color/ring-indices.c
PROOF_UNITS_four-color-finitary += prover/four-color/ring-mirror.c
PROOF_UNITS_four-color-finitary += prover/four-color/ring-rotation.c
PROOF_UNITS_four-color-finitary += prover/four-color/reflection-native.c
PROOF_UNITS_four-color-finitary += prover/four-color/embedding-mirror.c
PROOF_UNITS_four-color-finitary += prover/four-color/embedding-transport.c
PROOF_UNITS_four-color-finitary += prover/four-color/patch.c
PROOF_UNITS_four-color-finitary += prover/four-color/patch-coloring.c
PROOF_UNITS_four-color-finitary += prover/four-color/patch-restriction.c
PROOF_UNITS_four-color-finitary += prover/four-color/patch-trace.c
PROOF_UNITS_four-color-finitary += prover/four-color/permutation-skip.c
PROOF_UNITS_four-color-finitary += prover/four-color/walkup.c
PROOF_UNITS_four-color-finitary += prover/four-color/walkup-count.c
PROOF_UNITS_four-color-finitary += prover/four-color/swap-orbits.c
PROOF_UNITS_four-color-finitary += prover/four-color/walkup-components.c
PROOF_UNITS_four-color-finitary += prover/four-color/walkup-component-count.c
PROOF_UNITS_four-color-finitary += prover/four-color/walkup-euler.c
PROOF_UNITS_four-color-finitary += prover/four-color/walkup-planarity.c
PROOF_UNITS_four-color-finitary += prover/four-color/cyclic-planarity.c
PROOF_UNITS_four-color-finitary += prover/four-color/paired-walkup.c
PROOF_UNITS_four-color-finitary += prover/four-color/ring-reroot.c
PROOF_UNITS_four-color-finitary += prover/four-color/orbit-three.c
PROOF_UNITS_four-color-finitary += prover/four-color/perimeter-path.c
PROOF_UNITS_four-color-finitary += prover/four-color/paired-perimeter.c
PROOF_UNITS_four-color-finitary += prover/four-color/paired-coloring.c
PROOF_UNITS_four-color-finitary += prover/four-color/paired-trace.c
PROOF_UNITS_four-color-finitary += prover/four-color/walkup-path.c
PROOF_UNITS_four-color-finitary += prover/four-color/three-dart-map.c
PROOF_UNITS_four-color-finitary += prover/four-color/moebius-path.c
PROOF_UNITS_four-color-finitary += prover/four-color/counterexample-sizes.c
PROOF_UNITS_four-color-finitary += prover/four-color/map-restriction.c
PROOF_FAMILIES = four-color-finitary lists topology cardinals arithmetic sets reals complex rationals universes
ifneq ($(strip $(filter-out $(PROOF_FAMILIES),$(PROOF_DEBUG))),)
$(error Unknown PROOF_DEBUG family: $(PROOF_DEBUG))
endif

# Shell quoting preserves literal quotes, dollar signs and backticks in flags.
flags_quote = '$(subst ','"'"',$(1))'
define record_compile_flags
	@mkdir -p $(@D)
	@printf '%s\n' $(call flags_quote,$(CC)) $(call flags_quote,$(CPPFLAGS)) $(call flags_quote,$(CFLAGS)) > $@.tmp
	@cmp -s $@.tmp $@ || mv $@.tmp $@
	@rm -f $@.tmp
endef
.PHONY: FORCE_COMPILE_FLAGS
FORCE_COMPILE_FLAGS:
build/.compile-flags: FORCE_COMPILE_FLAGS
	$(record_compile_flags)

# The family stamp exists even in optimized mode, so plain make safely restores
# optimized objects after a debug build. Core/library objects use only base flags.
define proof_family_flags
$(addprefix build/,$(patsubst %.cpp,%.o,$(PROOF_UNITS_$(1):.c=.o))): private override CFLAGS := $(if $(filter $(1),$(PROOF_DEBUG)),$(PROOF_DEBUG_CFLAGS),$(CFLAGS))
$(addprefix build/,$(patsubst %.cpp,%.o,$(PROOF_UNITS_$(1):.c=.o))): build/.proof-flags-$(1)
build/.proof-flags-$(1): private override CFLAGS := $(if $(filter $(1),$(PROOF_DEBUG)),$(PROOF_DEBUG_CFLAGS),$(CFLAGS))
build/.proof-flags-$(1): FORCE_COMPILE_FLAGS
	$$(record_compile_flags)
endef
$(foreach family,$(PROOF_FAMILIES),$(eval $(call proof_family_flags,$(family))))
