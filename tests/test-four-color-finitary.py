"""Finitary definitions, binder scopes, and ordinary-theory proof replay."""
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BUILDER = ROOT / 'definitions/build-four-color-finitary-challenge'
PROVER = ROOT / 'prover/prove-four-color-finitary'
NAMES = ['bulk-readback', 'bulk-readback-block', 'bulk-range-length', 'bulk-list-valid', 'bulk-fold-default', 'bulk-rule-fork', 'bulk-fold-fork', 'bulk-fold-agreement', 'bulk-fold-solution', 'bulk-rule-leaf', 'bulk-fold-leaf', 'bulk-fold-valuation', 'bulk-rule-locality'] + ['embedding-patch-geometry', 'embedding-patch-arities', 'embedding-patch-radius', 'embedding-dart-valid', 'embedding-patch-valid', 'embedding-mirror-region', 'embedding-mirror-rlink', 'embedding-mirror-adjacent', 'embedding-mirror-face-closure', 'embedding-mirror-path', 'embedding-mirror-at-radius', 'embedding-mirror-radius', 'embedding-mirror-rlink-connected', 'embedding-mirror-embeddable', 'embedding-mirror-kernel-step', 'embedding-mirror-preembedding', 'embedding-mirror-occurrence', 'embedding-occurs-normal-ring', 'embedding-occurs-ambient-valid', 'reflection-rows', 'reflection-reverse-index', 'reflection-ring', 'reflection-map', 'reflection-patch', 'reflection-soundness', 'patch-boundary-subset', 'patch-cover-overlap', 'patch-reverse-shape', 'patch-reverse-value', 'patch-reverse-range', 'patch-boundary-images', 'patch-disk-seam', 'patch-remainder-seam', 'patch-boundary-lengths', 'patch-boundary-match', 'patch-seam-step', 'patch-disk-edge-boundary', 'patch-seam', 'patch-disk-face-off-boundary', 'patch-remainder-face-off-boundary', 'patch-mixed-face', 'patch-disk-face-simple', 'patch-glue-disk-value', 'patch-glue-remainder-value', 'patch-glue-coloring', 'patch-restrict-disk-value', 'patch-restrict-remainder-value', 'patch-disk-color-face', 'patch-restrict-colorings', 'boundary-color-word', 'boundary-color-value', 'patch-agreement-trace', 'patch-trace-agreement', 'patch-colorability', 'embedding-pre-typed', 'embedding-pre-faces', 'embedding-pre-arities', 'embedding-pre-cover', 'embedding-pre-connected', 'embedding-occurs-patch', 'embedding-occurs-pre'] + ['contract-kernel-disjoint-band', 'contract-valid-off-ring', 'contract-valid-sparse', 'contract-valid-size', 'contract-valid-triad', 'contract-endpoints-empty', 'contract-size-empty', 'contract-coloring-face', 'diagram-matching-witness-data', 'color-matching-matrix-empty', 'diagram-decode-graph', 'diagram-decode-ring', 'diagram-bad-valid', 'diagram-invalid-good', 'diagram-model-empty', 'color-predecessors-empty', 'color-move-coverage-empty', 'color-move-cover-empty', 'color-code-append-empty', 'color-code-head-empty', 'diagram-path-empty', 'diagram-seeds-empty', 'diagram-interior-empty', 'diagram-edge-irreflexive', 'diagram-colors-partition', 'minimal-map-noncolorable', 'minimal-map-eligible',
         'to-finite-map-identity', 'to-color-word-identity', 'to-color-identity',
         'to-color-word-idempotent', 'to-trace-idempotent',
         'diagram-vanishing-folds', 'boolean-support-or-zero', 'diagram-interior-support', 'boolean-support-and', 'boolean-support-not', 'boolean-support-rounded', 'finite-boolean-support', 'unordered-edge-color-transport', 'diagram-extension-exclusion', 'diagram-supported-coloring', 'diagram-supported-trace', 'diagram-support-boundary-edges', 'diagram-supported-boundary-value', 'color-word-trace-proper', 'color-xor-diagonal', 'color-bit-reconstruction', 'color-xor-bits', 'color-xor-cancel', 'diagram-deterministic-step', 'diagram-deterministic-run', 'diagram-deterministic-scan', 'diagram-color-scan-empty', 'diagram-color-scan-cons', 'diagram-boundary-words', 'diagram-support-cross', 'diagram-support-interior', 'diagram-support-function', 'diagram-support-vertex', 'diagram-vertices-finite', 'diagram-support-exists', 'diagram-support-boundary', 'diagram-support-disjoint', 'diagram-support-edge', 'diagram-support-codecs', 'diagram-decoded-codecs', 'diagram-extension-witness', 'diagram-extension-at-good', 'diagram-extension-good', 'matching-involution',
         'kempe-cover-hit', 'kempe-palette-hit', 'diagram-palette-good', 'diagram-cover-good',
         'diagram-code-cover-good', 'diagram-code-palette-good',
         'matching-selection-closure', 'matching-chord-selection',
         'matching-selection-complement',
         'function-conjugate-value', 'function-conjugate-domain', 'function-conjugate-function',
         'map-relabel-valid', 'map-relabel-values', 'map-relabel-empty', 'map-relabel-identity',
         'orbit-relabel', 'map-relabel-component', 'orbit-family-relabel', 'map-relabel-component-family',
         'map-coloring-clamped-value', 'map-coloring-clamped-finite', 'map-coloring-node', 'map-coloring-node-nonfixed',
         'map-paired-coloring-restrict', 'map-paired-coloring-lift-fixed', 'map-paired-coloring-lift-external',
         'map-paired-trace-fixed', 'map-paired-trace-external', 'map-xor-coloring-value', 'map-xor-coloring', 'map-relabel-colorable', 'map-relabel-euler',
         'orbit-relabel-cardinality',
         'map-relabel-plain', 'map-relabel-bridgeless', 'map-relabel-precubic', 'map-relabel-eligible',
         'map-relabel-minimal', 'map-relabel-normal',
         'map-inverse-values', 'map-mirror-node-value', 'map-mirror-valid', 'map-mirror-involution',
         'map-mirror-coloring', 'map-mirror-colorable',
         'map-mirror-closed', 'map-mirror-component', 'map-mirror-components',
         'map-mirror-planar', 'map-mirror-connected', 'map-mirror-node-cardinality', 'map-node-face-edge', 'map-node-face-inverse-edge', 'map-mirror-face-back', 'map-mirror-bridgeless', 'map-mirror-precubic',
         'map-mirror-eligible', 'map-mirror-minimal',
         'ring-reverse-index-involution', 'ring-reverse-cyclic-index',
         'ring-mirror-shape', 'ring-mirror-at', 'ring-mirror-range',
         'ring-mirror-steps', 'ring-mirror-node-cycle', 'ring-mirror-perimeter',
         'map-face-orbit-step', 'map-mirror-face-orbit', 'ring-mirror-face-orbit',
         'ring-mirror-simple', 'ring-mirror-arities', 'ring-mirror-quasicubic',
         'ring-mirror-kernel',
         'ring-cyclic-inverse',
         'ring-rotate-shape', 'ring-rotate-at', 'ring-rotate-range',
         'ring-rotate-by-head-value', 'ring-rotate-by-properties', 'ring-reroot-at', 'map-node-perimeter-orbit', 'map-node-perimeter-cycle', 'permutation-orbit-two', 'permutation-orbit-three',
         'map-bridgeless-node-nonfixed', 'map-suppress-two-valid', 'map-suppress-two-node', 'map-suppress-two-face',
         'map-suppress-two-edge', 'map-suppress-two-orbits', 'map-suppress-two-eligible', 'map-suppress-two-colorable',
         'map-node-order-two-or-three', 'map-minimal-cubic',
         'ring-rotate-perimeter', 'ring-rotate-simple', 'ring-rotate-quasicubic', 'ring-rotate-trace', 'color-reverse-trace', 'color-reverse-word', 'color-trace-shift-at',
         'matching-selection-transport', 'matching-inverse-transport', 'matching-shift-transport', 'matching-shift-forward', 'matching-transport',
         'matching-carrier', 'matching-restriction',
         'matching-chord-restriction', 'matching-even', 'matching-selection-union',
         'matching-edge-selection', 'matching-first-split', 'matching-first-decomposition', 'matching-first-round-trip', 'matching-disjoint-union', 'matching-separated-union', 'matching-single-chord', 'matching-enclosed-union', 'matching-first-reconstruction', 'matching-first-recovery', 'matching-pair-reconstruction',
         'color-program-identity-emit', 'color-program-identity-advance', 'color-program-identity', 'color-program-state-cons', 'color-program-cons', 'diagram-fold-empty', 'diagram-weighted-empty', 'diagram-compatibility-empty', 'diagram-observation-empty', 'diagram-fold-singleton', 'diagram-check-cons', 'diagram-model-definition', 'diagram-path-cons', 'diagram-observation-cons', 'diagram-compatibility-cons', 'diagram-weighted-recurrences', 'diagram-trace-selectors', 'diagram-weighted-bases', 'diagram-scan-cons', 'diagram-scan-scale', 'diagram-weighted-scale', 'diagram-weighted-step-scale', 'diagram-weighted-trace', 'diagram-weighted-cons', 'diagram-fold-concat', 'diagram-fold-cons']


NAMES = ['graph-contract-edge', 'palette-normal-prefix', 'diagram-candidate-contract'] + NAMES
NAMES = ['color-cases', 'color-distinct'] + [f'color-codec-{i}' for i in range(4)] + ['color-edge-clauses', 'color-contract-clauses'] + NAMES
position=NAMES.index('color-xor-cancel')+1
NAMES[position:position]=['color-xor-commutative','color-xor-associative','color-xor-zero',
    'color-xor-prefix-zero','color-xor-prefix-head','color-trace-xor-empty','color-trace-xor-cons','color-trace-xor-closed',
    'color-active-count-empty','color-active-count-cons','color-count-zero-length','color-count-zero-ticks']
position=NAMES.index('color-count-zero-ticks')+1
NAMES[position:position]=['color-trace-xor-normalized','color-trace-support-cons','color-xor-target',
    'color-count-cons-components','color-count-fixed-heads','color-count-positive','color-count-positive-ticks']
NAMES.insert(NAMES.index('diagram-decoded-codecs')+1, 'diagram-rounded-codecs')
NAMES[NAMES.index('color-predecessors-empty')+1:NAMES.index('color-predecessors-empty')+1] = ['color-predecessors-round','color-predecessors-semantic','color-sufficient-flips']
NAMES.insert(NAMES.index('color-move-coverage-empty'),'color-matching-factor-fold')
position=NAMES.index('matching-carrier')+1
NAMES[position:position]=['matching-set-finite','matching-set-membership',
    'matching-empty','matching-set-empty','color-matching-factor-empty','color-matching-product-fold',
    'color-matching-factor-upper-bound','color-matching-factor-cons-bound','color-matching-factor-cons','color-matching-factor-weighted-bound',
    'color-matching-product-round','color-matching-factor-round','color-move-coverage-round','color-mask-selection-member',
    'color-mask-bit-member','color-mask-valid-selection','color-mask-trace','color-chord-round',
    'color-row-realization','color-matrix-realization','color-chord-valuation',
    'color-matching-factor-selected','color-matching-coverage-reflection',
    'matching-oriented-selection','matching-oriented-equality',
    'color-matching-product-interval','color-matching-chord-restrict','color-matching-chord-zero-mate','color-matching-chord-shift','color-matching-product-shift','color-matching-product-cut','color-matching-product-subgraph','color-matching-product-join','color-matching-product-decomposition',
    'color-matching-choices-empty','color-matching-choices-last','color-matching-suffix-cons',
    'color-matching-first-weight','color-matching-first-offset','color-matching-cons-slices','color-matching-cons-join',
    'color-matching-choices-shift','color-matching-choices-next','color-matching-chord-normalized','color-matching-product-normalized','color-matching-factor-normalized',
    ]
position=NAMES.index('color-move-coverage-empty')+1
NAMES[position:position]=['color-move-coverage-cons','color-move-coverage-concat','color-move-cover-definition']
position=NAMES.index('color-sufficient-flips')+1
NAMES[position:position]=['color-predecessors-cons','color-predecessors-append','color-predecessors-palette']
position = NAMES.index('color-code-head-empty') + 1
NAMES[position:position] = ['color-code-head-cons', 'color-code-append-normalized',
                          'color-code-append-cons', 'color-mask-empty', 'color-mask-cons',
                          'color-chord-rows-zero', 'color-chord-rows-shift',
                          'color-mask-cons-zero', 'color-mask-cons-one', 'color-mask-ports-empty',
                          'color-mask-ports-cons', 'color-mask-action-empty', 'color-mask-action-shape', 'color-mask-action-cons', 'color-mask-program-empty',
                          'color-reverse-index-last','color-reverse-index-step','color-reverse-index-bound','color-reverse-index-translate','color-reverse-index-partition','color-reverse-index-offset','color-mask-program-cons','color-mask-program-bits',
                          'color-mask-program-normalized','color-mask-program-decomposition','color-nonzero-membership','color-mask-program-rows','color-mask-program-empty-tail','color-mask-program-advance',
                          'color-mask-program-emit','color-program-normalized','color-mask-program-action']
position = NAMES.index('diagram-boundary-words')
NAMES[position:position] = ['color-path-trace-shape', 'color-path-trace-empty',
                          'color-path-trace-cons', 'color-path-trace-cyclic', 'color-incoming-from-shape', 'color-incoming-from-empty',
    'color-incoming-from-cons', 'color-incoming-trace-forward', 'color-incoming-from-last',
                          'color-member', 'color-word-empty', 'color-word-cons',
                          'diagram-weighted-word-empty', 'diagram-weighted-word-cons',
                          'diagram-scan-witness',
                          'diagram-compatibility-weights-shape',
                          'diagram-observation-weights-shape',
                          'diagram-compatibility-weights-value',
                          'diagram-observation-weights-value',
                          'diagram-compatibility-scalar', 'diagram-compatibility-witness',
                          'diagram-observation-scalar', 'diagram-observation-witness',
                          'diagram-observation-guard',
                          'color-palette-inverse', 'color-palette-affine', 'color-palette-valid', 'color-palette-trace', 'diagram-observation-point', 'diagram-observation-trace', 'diagram-observation-exclusion',
                          'diagram-word-coloring-function', 'diagram-word-coloring-boundary',
                          'diagram-word-coloring-interior-value', 'diagram-word-coloring-interior',
                          'diagram-compatible-neighbor',
                          'diagram-word-coloring-cross',
                          'diagram-word-coloring-boundary-edges', 'diagram-word-coloring-trace',
                          'diagram-word-coloring-proper',
                          'diagram-word-extension',
                          'diagram-seed-row-sound',
                          'diagram-seed-sound',
                          'diagram-model-semantic',
                          'diagram-empty-observation',
                          'diagram-weighted-word-refine', 'color-trace-list', 'trace-space-list', 'trace-space-shape', 'trace-active-views',
                          'color-word-space', 'color-trace-space',
                          'diagram-scan-cyclic-witness']

MAP_ORBIT_NAMES = [
    'orbit-subset', 'orbit-self', 'orbit-outside', 'orbit-least',
    'orbit-transitive', 'orbit-closed', 'orbit-fixed-singleton', 'orbit-step-decomposition', 'orbit-comparable-points',
    'orbit-finite', 'permutation-inverse', 'permutation-closed-carrier', 'permutation-closed-inverse', 'orbit-inverse', 'orbit-family-inverse',
    'permutation-closed-restriction',
    'permutation-closed-complement', 'delete-dart-carrier-member', 'delete-dart-carrier-size', 'skip-orbit-empty', 'skip-orbit-family', 'skip-orbit-count', 'map-walkup-e-skip-counts', 'permutation-skip-value', 'permutation-skip-closed', 'permutation-skip-left-inverse', 'permutation-skip-valid', 'permutation-skip-inverse', 'permutation-skip-orbit', 'permutation-skip-singleton', 'permutation-skip-fixed', 'permutation-skip-bypass', 'permutation-skip-unchanged', 'map-walkup-e-edge-value', 'map-walkup-e-step', 'map-walkup-e-valid', 'map-walkup-e-two-fixed', 'map-cycle-valid', 'map-cycle-orbits', 'map-walkup-n-valid', 'map-walkup-f-valid', 'map-walkup-e-unchanged', 'map-walkup-e-values', 'map-walkup-n-values', 'map-walkup-f-values', 'map-walkup-e-loop-edge', 'map-walkup-e-edge-swap', 'map-walkup-e-edge-join', 'map-walkup-e-edge-count', 'map-closed-node-face', 'map-orbits-in-component', 'map-walkup-e-closed-subset', 'map-walkup-e-component-restrict', 'map-walkup-e-component-region', 'map-clink-closure', 'map-walkup-e-clink-region', 'component-class-image', 'map-walkup-e-seed-joins', 'map-walkup-e-component-partition', 'map-walkup-e-component-seeds', 'map-walkup-e-affected-count', 'map-walkup-e-component-count', 'map-walkup-e-dart-count', 'map-walkup-n-dart-count', 'map-walkup-f-dart-count', 'map-walkup-e-euler-left', 'map-walkup-e-euler-right', 'map-euler-empty', 'map-walkup-e-euler-order', 'map-euler-inequality', 'map-planarity-euler', 'map-walkup-e-planar', 'map-cycle-component', 'map-cycle-components', 'map-cycle-planar', 'map-walkup-n-planar', 'map-walkup-f-planar', 'map-paired-walkup-valid', 'map-paired-walkup-edge', 'map-paired-walkup-node', 'map-paired-walkup-plain', 'map-paired-walkup-size', 'map-paired-walkup-node-orbit', 'map-paired-perimeter-vertices', 'map-paired-perimeter-geometry', 'map-paired-perimeter-fixed-links', 'map-paired-perimeter-external-links', 'permutation-swap-orbits', 'permutation-swap-unaffected', 'permutation-swap-count', 'orbit-symmetric', 'orbit-equal',
    'orbit-predecessor',
    'orbit-disjoint-or-equal', 'orbit-family-finite', 'orbit-family-union',
    'orbit-family-members', 'orbit-cardinality', 'orbit-family-cardinality',
    'map-from-functions', 'structure-map-valid', 'indexed-structure-map-valid',
    'map-empty-valid', 'map-empty-carrier-colorable', 'map-empty-colorable',
    'map-counterexample-valid', 'map-bad-size-member', 'map-counterexample-bad-sizes',
    'map-counterexample-exists-minimal', 'minimal-counterexample-reduction',
    'orbit-invariant', 'orbit-sequence-reachable',
    'orbit-representative-cardinality', 'map-normal-valid', 'map-restriction-valid',
    'map-restriction-values', 'map-restriction-walkup', 'map-restriction-orbits', 'map-restriction-planar',
    'map-restriction-eligible', 'map-restriction-component-smaller', 'map-colorable-components', 'map-minimal-connected',
    'map-same-fields-component', 'map-same-fields-components', 'map-same-fields-planar', 'map-permutations',
    'trace-space-finite', 'color-word-distinct-trace', 'map-boundary-trace-valid',
    'map-trace-family-finite', 'map-trace-family-member', 'map-trace-family-empty',
    'ring-rotate-back-shape', 'ring-rotate-back-at', 'ring-rotate-back-inverses', 'color-incoming-trace-space',
    'map-boundary-incoming-valid', 'map-incoming-trace-family-member', 'map-incoming-trace-family-forward',
    'color-nonzero-xor-third', 'color-palette-affine-on', 'color-word-palette-trace-on',
    'map-palette-coloring-values', 'map-trace-family-palette',
    'natural-cyclic-indices', 'cyclic-index-graph-value', 'cyclic-index-graph-permutation',
    'matching-cyclic-conjugation',
    'list-active-count-rank', 'list-active-rank-cons', 'list-active-count-cons',
    'list-active-rank-snoc-prefix', 'list-active-rank-bound', 'list-active-count-snoc',
    'ring-rotate-cons', 'boundary-colors-rotate', 'map-trace-family-rotate',
    'map-incoming-trace-family-rotate',
    'trace-active-list', 'trace-flip-shape', 'trace-flip-value',
    'list-active-rotate-count', 'list-active-rotate-index', 'trace-flip-rotate',
    'trace-matching-rotate', 'trace-switch-rotate', 'ring-rotate-concat', 'ring-rotate-period',
    'map-incoming-trace-family-rotate-point', 'map-incoming-trace-family-rotate-by',
    'map-incoming-trace-family-unrotate-point', 'map-incoming-trace-family-reroot-switch',
    'map-perimeter-trace-shapes', 'map-perimeter-reduce-trace',
    'list-port-flip-shape', 'list-port-flip-value', 'trace-port-flip', 'list-port-flip-cons',
    'list-tail-mask-value', 'matching-selection-edges', 'matching-prepend-pair',
    'matching-prepend-pair-selection', 'trace-matching-duplicate', 'map-perimeter-fixed-switch',
    'matching-leading-mates',
    'list-port-flip-mask-agreement', 'matching-smooth-interval', 'matching-smooth-interval-selection',
    'matching-smooth-leading', 'matching-smooth-leading-selection', 'trace-matching-merge',
    'map-paired-trace-external-prefix', 'map-perimeter-external-switch', 'map-perimeter-switch-step',
    'map-incoming-trace-family-switch-typed',
    'boundary-colors-normalized', 'map-incoming-trace-family-normalized', 'map-trace-family-normalized',
    'map-perimeter-normalization', 'map-incoming-trace-family-switch',
    'map-perimeter-kempe-closed', 'map-perimeter-good-trace-hit',
    'map-disk-seed', 'map-disk-step', 'map-disk-node-closed',
    'orbit-simple-path', 'orbit-simple-path-in-orbit', 'orbit-list-cycle-range',
    'map-disk-contour-values', 'map-rlink-ring-face-indices', 'map-rlink-ring-face-unique', 'map-disk-contour-segment',
    'map-disk-contour-ring-forward', 'map-disk-contour-seed-forward',
    'map-rlink-ring-successor', 'map-rlink-ring-successor-orbit', 'map-disk-contour-ring-cover',
    'orbit-simple-cycle-range', 'map-disk-contour-cycle',
    'orbit-simple-path-step', 'orbit-simple-path-predecessor', 'orbit-simple-path-backward',
    'map-disk-contour-face-interval', 'map-disk-face-advance', 'map-disk-face-segment-contained',
    'map-disk-face-disjoint-contained', 'map-clink-extension-singleton',
    'map-contour-exterior-seed', 'map-contour-exterior-step', 'map-disk-contour-node-exit',
    'orbit-simple-path-approach', 'map-contour-exterior-face-return',
    'map-disk-edge-ring-contact', 'map-disk-edge-contact',
    'map-disk-contour-return-impossible', 'map-disk-edge-closed',
    'map-from-edge-node', 'permutation-restrict-closed', 'permutation-disjoint-union',
    'map-snip-carrier-partitions', 'map-snip-disk-valid', 'map-snip-remainder-valid',
    'map-snip-disk-face-transport', 'map-snip-disk-face-orbit', 'map-snip-disk-edge-cycle',
    'map-snip-remainder-perimeter', 'map-snip-patch-valid', 'patch-dart-count',
    'map-snip-remainder-face-value', 'map-snip-remainder-first-return',
    'orbit-first-return', 'map-snip-remainder-face-orbit',
    'map-snip-disk-face-ring-hit', 'map-snip-disk-face-exact',
    'orbit-projected-family-count', 'map-rlink-ring-face-count', 'map-snip-face-count',
    'orbit-closed-agreement', 'orbit-closed-block-count', 'map-closed-edge-node', 'map-connected-component',
    'map-snip-remainder-plain', 'map-snip-edge-node-count', 'map-snip-boundary-orbits',
    'map-snip-disk-component', 'map-snip-remainder-component', 'map-snip-planarity',
    'map-rlink-ring-reverse', 'map-rlink-ring-next-face', 'map-rlink-ring-edge-pair',
    'map-snip-reverse-cut', 'map-snip-reverse-boundary', 'map-coloring-face-orbit',
    'map-snip-reverse-carrier', 'map-snip-reverse-representative', 'map-snip-reverse-pull-edge',
    'map-snip-reverse-face-pull', 'map-snip-reverse-extend-coloring', 'map-snip-reverse-restrict-coloring',
    'map-snip-reverse-cotrace', 'map-snip-reverse-trace-family',
    'map-snip-remainder-node-orbit', 'map-snip-remainder-quasicubic',
    'map-snip-remainder-kempe-closed', 'map-snip-disk-kempe-closed',
    'map-sew-disk-boundary', 'map-sew-remainder-boundary',
    'map-sew-injections', 'map-sew-carrier-partitions', 'map-sew-field-laws', 'map-sew-patch-valid', 'patch-plain',
    'patch-disk-face-step-orbit', 'patch-disk-face-orbit', 'patch-remainder-face-step-orbit', 'patch-remainder-face-orbit',
    'patch-disk-face-interior', 'patch-face-count', 'map-closed-edge-face', 'patch-connected-components',
    'orbit-image-transport', 'patch-edge-node-count', 'patch-planar-from-sides',
    'patch-bridgeless-sides', 'patch-bridgeless-from-sides', 'patch-precubic',
    'map-snip-disk-precubic', 'map-snip-disk-plain-off-seam', 'map-connected-from-singleton',
    'replacement-edge-fields', 'replacement-triangle-fields', 'replacement-four-fields',
    'replacement-five-fields', 'replacement-wheel-fields', 'replacement-matching-four-ports',
    'replacement-edge-perimeters', 'replacement-triangle-perimeters', 'replacement-four-perimeters',
    'replacement-five-perimeters', 'replacement-wheel-perimeters',
    'replacement-edge-face-table', 'replacement-triangle-face-table', 'replacement-four-face-table',
    'replacement-five-face-table', 'replacement-wheel-face-table',
    'replacement-edge-component', 'replacement-triangle-component', 'replacement-four-component',
    'replacement-five-component', 'replacement-wheel-component',
    'replacement-edge-orbit-counts', 'replacement-triangle-orbit-counts', 'replacement-four-orbit-counts',
    'replacement-five-orbit-counts', 'replacement-wheel-orbit-counts',
    'replacement-edge-geometry', 'replacement-triangle-geometry', 'replacement-four-geometry',
    'replacement-five-geometry', 'replacement-wheel-geometry',
    'color-trace-value', 'replacement-four-trace', 'replacement-five-trace', 'replacement-wheel-trace',
    'color-path-trace-xor', 'color-trace-xor-zero', 'trace-space-xor-zero',
    'replacement-two-trace-shape', 'replacement-three-trace-shape',
    'replacement-four-trace-shape', 'replacement-five-trace-shape',
    'trace-palette-rows', 'map-boundary-edge-trace-valid', 'map-edge-trace-family-member',
    'replacement-two-trace-compatibility', 'replacement-three-trace-compatibility',
    'replacement-four-constant-switch', 'replacement-four-basis-palettes', 'replacement-four-trace-compatibility',
    'replacement-five-basis-support', 'replacement-five-support-switch',
    'replacement-five-support-overlap', 'replacement-five-trace-compatibility',
    'map-rlink-ring-reverse-band', 'map-snip-reverse-strict-faces', 'map-snip-reverse-nontrivial',
    'map-snip-nontrivial-proper', 'map-snip-remainder-strict-face-count',
    'orbit-uniform-count', 'map-plain-edge-count', 'map-perimeter-node-count',
    'map-quasicubic-euler', 'map-snip-remainder-dart-count', 'map-snip-remainder-lower-bound',
    'patch-replacement-smaller', 'map-snip-replacement-colorable',
    'patch-colorability-trace-families', 'map-snip-replacement-trace-hit',
    'replacement-two-basis-hits', 'replacement-three-basis-hits',
    'replacement-two-edge-boundary-chordless', 'replacement-three-edge-boundary-chordless',
    'map-snip-opposite-trace-glue', 'map-snip-birkhoff-two', 'map-snip-birkhoff-three',
    'replacement-four-basis-hits', 'replacement-five-basis-hits',
    'map-snip-edge-region', 'map-snip-chord-region-partition', 'map-snip-chord-band-contained',
    'map-snip-chord-face-transfer', 'map-snip-chord-witness', 'map-rlink-ring-from-face-match',
    'replacement-four-chord-shortens', 'replacement-five-chord-shortens',
    'map-snip-birkhoff-four-chordless', 'map-snip-birkhoff-five-chordless',
    'map-snip-birkhoff-four', 'map-snip-birkhoff-five',
    'map-edge-face-distinct', 'map-minimal-node-third-face',
    'replacement-two-rlink-ring', 'map-double-dart',
    'orbit-cycle-word', 'map-spoke-inverse', 'map-minimal-spoke-node',
    'map-spoke-ring-shape', 'map-spoke-ring-range', 'map-spoke-ring-next',
    'map-disk-node-least', 'map-spoke-ring-band', 'map-spoke-ring-simple',
    'map-spoke-disk-interior', 'map-snip-strict-points-nontrivial',
    'replacement-three-rlink-ring', 'map-spoke-ring-chordless',
    'map-independent-face-classes-colorable', 'map-rlink-ring-two-positions',
    'map-spoke-face-arity', 'map-minimal-node-third-adjacent',
    'map-spoke-adjacent-edge-rim', 'map-spoke-adjacent-common-count',
    'replacement-four-rlink-ring', 'map-minimal-four-cycle-chord',
    'map-spoke-ring-no-face-triangle', 'map-spoke-common-count-max',
    'map-ring-kernel-face-closed', 'embedding-occurs-face-image',
    'embedding-occurs-face-injective', 'embedding-occurs-central-triangle',
    'map-rlink-path-retarget-start', 'embedding-occurs-central-cover',
    'embedding-occurs-central-walk',
    'map-rlink-path-linear', 'map-rlink-path-simplify', 'map-rlink-path-close',
    'embedding-occurs-central-cycle',
    'embedding-occurs-central-edge', 'embedding-occurs-exceptional-proper',
    'map-disk-node-kernel-side', 'embedding-occurs-oriented-exception',
    'map-disk-rlink-side', 'embedding-occurs-rooted-exception',
    'embedding-occurs-splice-data', 'embedding-occurs-second-child-nohit',
    'map-disk-rlink-arc-outside', 'map-disk-rlink-arc-inside',
    'embedding-occurs-second-child-contact',
    'embedding-occurs-first-child', 'embedding-occurs-exception-descent',
    'embedding-occurs-kernel-edge-preserving',
    'map-simple-node-ring-face-indices', 'map-simple-node-ring-face-unique',
    'map-simple-node-ring-orbit', 'embedding-patch-perimeter-edge-off',
    'embedding-patch-kernel-radius-path', 'embedding-patch-perimeter-edge-ring',
    'embedding-patch-perimeter-edge-disk',
    'ring-rotate-by-rlink', 'map-rlink-ring-reroot-at',
    'map-rlink-ring-proper-unpaired', 'map-snip-chord-cut', 'map-snip-chord-cut-strict',
    'orbit-period-two-count', 'map-rlink-ring-proper-rim-length', 'map-disk-rim-invariance',
    'embedding-patch-source-empty-child', 'embedding-patch-source-disk-nonempty',
    'map-snip-chord-cut-bands', 'embedding-patch-source-chordless',
    'embedding-patch-perimeter-dart-count', 'embedding-patch-kernel-incidence-bounds',
    'map-ring-kernel-face-contained', 'embedding-occurs-kernel-face-step',
    'embedding-occurs-lift-face-dart', 'embedding-occurs-kernel-rlink',
    'embedding-occurs-kernel-path-image', 'embedding-occurs-kernel-face-predecessor',
    'embedding-occurs-hom-ring-intro', 'embedding-occurs-hom-ring-proper',
    'embedding-hom-face-labels', 'embedding-occurs-kernel-path-collision',
    'ring-reverse-adjacent-index', 'map-rlink-mirror-path', 'ring-mirror-snoc',
    'embedding-occurs-hom-ring-closing-image', 'embedding-occurs-kernel-path-prefix-mates',
    'embedding-occurs-mirror-kernel-word-image', 'embedding-occurs-hom-ring-reverse',
    'map-snip-short-ring-small-side', 'map-disk-strict-face-small-count',
    'embedding-occurs-short-hom-ring-side',
    'embedding-occurs-empty-hom-ring-contact', 'embedding-occurs-hom-ring-reflect-link',
    'embedding-occurs-empty-hom-ring-child', 'embedding-occurs-empty-hom-ring-close',
    'map-snip-pentagon-spoke-cycle', 'embedding-occurs-spoke-link-lift', 'embedding-occurs-spoke-link-close',
    'embedding-occurs-pentagon-hom-ring-close', 'embedding-occurs-short-hom-ring-close',
    'embedding-occurs-kernel-full-path', 'embedding-occurs-kernel-full', 'embedding-occurs-kernel-injective',
    'embedding-patch-off-perimeter-node', 'embedding-patch-kernel-off-perimeter',
    'embedding-patch-off-perimeter-kernel-cases', 'embedding-occurs-extension-values',
    'embedding-occurs-extension-edge', 'embedding-occurs-extension-node', 'embedding-occurs-extension-injective',
    'ring-list-cyclic-successor', 'map-perimeter-complement-valid', 'map-perimeter-complement-rim',
    'embedding-patch-disk-data', 'map-perimeter-complement-carrier',
    'embedding-occurs-patch-footprint', 'embedding-occurs-actual-patch',
    'map-perimeter-complement-component', 'patch-planar-sides', 'embedding-occurs-remainder-geometry',
    'embedding-occurs-exterior-closed', 'embedding-patch-disk-coloring', 'embedding-patch-disk-colors',
    'map-perimeter-exterior-seam', 'patch-reverse-involution', 'embedding-occurs-seam-glue',
    'embedding-occurs-exterior-orientation', 'map-diagram-coloring-pullback', 'embedding-occurs-diagram-good-contradiction',
    'structure-diagram-label-rows', 'encoding-diagram-labeling', 'encoding-occurs-good-contradiction',
    'map-closed-carrier', 'component-subset', 'component-self',
    'component-outside', 'component-least', 'component-transitive',
    'component-closed', 'component-closed-complement', 'component-symmetric',
    'component-equal', 'component-disjoint-or-equal', 'component-finite',
    'component-family-members', 'component-family-union',
    'component-family-finite', 'component-cardinality',
    'component-family-cardinality', 'component-ranked-cover',
    'component-family-singleton', 'structure-connected',
    'indexed-structure-connected',
    'structure-endpoint-sparse',
    'indexed-structure-endpoint-sparse',
    'structure-map-radius',
    'structure-map-triad',
    'indexed-structure-map-triad',
    'structure-graph-labels',
    'indexed-structure-graph-labels',
    'structure-directed-labels',
    'indexed-structure-directed-labels',
    'structure-neighbor-symmetry',
    'indexed-structure-neighbor-symmetry',
    'structure-edge-distinct',
    'indexed-structure-edge-distinct',
    'structure-neighbor-distinct',
    'indexed-structure-neighbor-distinct',
    'structure-soundness',
    'indexed-structure-soundness',
    'structure-face-labels',
    'structure-adjacency-cardinality',
    'encoding-ring-labels',
    'encoding-names',
    'encoding-group-cardinality',
    'encoding-degree-cardinality',
    'encoding-cross-degree-cardinality',
    'encoding-vertices',
    'encoding-edges-subset',
    'encoding-group-injective',
    'structure-count-injective',
    'structure-cyclic-no-two-cycle',
    'encoding-neighbors-injective',
    'encoding-cross-injective',
    'encoding-neighbor-incidences',
    'encoding-neighbor-condition',
    'indexed-encoding-neighbor-condition',
    'encoding-soundness',
    'indexed-encoding-soundness',
    'encoding-edges-equal',
    'encoding-incidence-exhaustion',
    'encoding-cross-incidences',
    'encoding-edge-cardinality',
    'encoding-internal-unique',
    'encoding-boundary-unique',
    'structure-contract-label-bounds',
    'indexed-structure-contract-label-bounds',
    'encoding-contract',
    'indexed-encoding-contract',
    'structure-ring-labels',
    'indexed-structure-ring-labels',
    'structure-contract-labels',
    'indexed-structure-contract-labels',
    'structure-map-contract',
    'indexed-structure-map-contract',
    'structure-incidence-cardinality',
    'structure-map-endpoints',
    'indexed-structure-map-endpoints',
    'structure-map-embeddable',
    'indexed-structure-map-embeddable',
    'indexed-structure-map-radius',
    'map-face-band-complement',
    'structure-intersection-disjoint',
    'structure-intersection-cardinality',
    'structure-occurrence-membership',
    'structure-occurrence-cardinality',
    'structure-node-head-cardinality',
    'structure-face-head-cardinality',
    'structure-edge-head-cardinality',
    'structure-cycle-index-orbit',
    'structure-cycle-member-orbit',
    'structure-cycle-orbit-image',
    'indexed-orbit-head',
    'indexed-orbit-head-position',
    'indexed-cycle-invariant',
    'indexed-cycle-enumeration',
    'structure-cycle-bijection',
    'indexed-cycle-bijection',
    'structure-node-table-cycles',
    'structure-face-table-cycles',
    'indexed-structure-node-table-cycles',
    'indexed-structure-face-table-cycles',
    'structure-map-bridgeless',
    'indexed-structure-map-bridgeless',
    'structure-map-patch-geometry',
    'indexed-structure-map-patch-geometry',
    'structure-map-simple-ring',
    'indexed-structure-map-simple-ring',
    'structure-map-arities',
    'indexed-structure-map-arities',
    'structure-map-plain-connected',
    'indexed-structure-map-plain-connected',
    'structure-map-planar',
    'indexed-structure-map-planar',
    'structure-edge-orbit-count', 'indexed-structure-edge-orbit-count',
    'structure-node-orbit-count', 'structure-face-orbit-count',
    'indexed-structure-node-orbit-count', 'indexed-structure-face-orbit-count',
]
position = NAMES.index('to-finite-map-identity') + 1
NAMES[position:position] = MAP_ORBIT_NAMES
position = NAMES.index('map-walkup-f-values') + 1
NAMES[position:position] = (
    [f'map-walkup-{kind}-normalized-values' for kind in 'enf']
    + ['map-rotation-products', 'map-node-inverse-normalized', 'map-three-dart-nonplanar',
       'map-moebius-covers-if-minimal', 'map-planar-jordan-step', 'map-planar-jordan']
    + [f'map-walkup-{kind}-{law}' for law in ('clink', 'clink-path') for kind in 'enf']
    + ['map-walkup-n-path-predecessor', 'map-walkup-f-path-bypass', 'map-walkup-n-path-unchanged']
)
position = NAMES.index('map-node-perimeter-orbit') + 1
NAMES[position:position] = ['map-clink-extend', 'map-face-pair-seed-exists', 'map-face-pair-segment-exists',
                           'map-perimeter-select', 'map-perimeter-selected-reduction']


def run(*args, data=None, cwd=ROOT):
    r = subprocess.run([str(x) for x in args], input=data, capture_output=True, cwd=cwd)
    assert r.returncode == 0, (globals().get('name', 'setup'), args, r.stdout.decode(), r.stderr.decode())
    return r.stdout


def printed(path, mode='--math'):
    return run(ROOT / 'print-dump', mode, path).decode()


assert 'Usage:' in run(BUILDER, '--help').decode()
actual = [l.split()[0] for l in run(BUILDER, '--list').decode().splitlines()]
assert actual == NAMES, dict(missing=sorted(set(actual)-set(NAMES)),
                             obsolete=sorted(set(NAMES)-set(actual)),
                             order_only=set(actual) == set(NAMES))
with tempfile.TemporaryDirectory(prefix='four-color-finitary-', dir=ROOT / 'build') as directory:
    d = Path(directory)
    base, all_defs, repeat = d / 'base.umd', d / 'all.umd', d / 'repeat.umd'
    run(ROOT / 'build-axioms', '--fragment', 'finitary', base)
    run(BUILDER, '--all', base, all_defs)
    run(BUILDER, '--all', all_defs, repeat)
    assert all_defs.read_bytes() == repeat.read_bytes()
    assert run(BUILDER, '--all', '-', '-', data=base.read_bytes()) == all_defs.read_bytes()
    axioms = lambda path: [l for l in printed(path, '--named').splitlines() if l.startswith('axiom ')]
    assert axioms(base) == axioms(all_defs)
    text = printed(all_defs)
    assert not any(name in text for name in ['rawUniv', 'complexes', 'reals', 'experiment.'])
    # The combined dump may print a named patch projection in a map or graph
    # contract. Check its definition before restoring the projection spelling.
    for alias, projection in [('patchAmbient', 'X0'), ('patchRemainderMap', 'X110')]:
        assert f'def ({alias} X) = {projection}' in text.splitlines()
        text = text.replace(f'({alias} X)', projection)
    text = text.replace('(p1 X0)', 'X01')
    assert 'colorMatchingChoices' in text
    assert not any(name in text for name in ['colorMatchingPartnerRun', 'colorMatchingPartnerStep', 'colorMatchingPartners'])
    # N F E = identity, on the carrier; all three permutations must be exact.
    assert '(permutationOn X0 X10)' in text and '(permutationOn X0 X110)' in text and '(permutationOn X0 X111)' in text
    assert '(graphApply X110 (graphApply X111 (graphApply X10 b0))) = b0' in text
    # The orbit point remains b0 under the binder for the closed subset b1.
    assert '(b1. b0 ∈ b1)' in text
    # Components count as twice their cardinality, also for empty/disconnected maps.
    assert '(intAdd (natCard (mapComponents X)) (natCard (mapComponents X)))' in text
    assert '(not (mapColorable X))' in text
    assert '((natCard (mapDarts b0)) ∈ (natCard (mapDarts X)))' in text
    assert 'def (toFiniteMap X) = ite (isFiniteMap X) (X, emptyFiniteMap)' in text
    assert 'def (toColorWord X) = ite (isColorWord X) (X, 0)' in text
    assert 'def (diagramExtends X Y) = diagramExtensionAtTrace X (toTrace Y)' in text
    # The raw goodness interface does not normalize a flipped trace away.
    assert 'def (diagramGoodAtTrace X Y) = ((Y ∈ (traceSpace (listLength X1)))' in text
    assert 'def (matchingCover X Y) = allImpl (b0. noncrossingMatching X b0)' in text
    carrier_definition = next(l for l in text.splitlines()
                              if l.startswith('def (noncrossingMatchingOn X Y) ='))
    assert '(permutationOn X Y)' in carrier_definition
    assert 'toNat' not in carrier_definition  # retain actual port indices
    # No fictitious pairing of boundary vertices: ports are active edge positions,
    # and the mask index is the number of preceding active positions.
    assert '(natCard ((traceActive (toTrace X) (toKempeDirection Y0)) ∩ b0)) ∈ Y1' in text
    assert 'existsAnd (b1. noncrossingMatching (natCard (traceActive b0_0 b0_1)) b1)' in text
    assert '(b2. (traceFlip b0_0 (b0_1, b2)) ∈ Y)' in text
    assert '(b0. existsAnd (b1. b1 ∈ b0) (b1. diagramExtensionAtTrace X b1))' in text
    assert 'def (diagramDecode X) = ((diagramCodeGraph X), (diagramCodeRing X))' in text
    assert 'def (graphContractColoring X Y) = allImpl (b0. (upair b0_0 b0_1) ∈ X01)' in text
    assert '((toColor (graphApply Y b0_0)) = (toColor (graphApply Y b0_1))) = ((upair b0_0 b0_1) ∈ X1)' in text
    assert 'def (paletteSeenBefore X Y) = existsAnd (b0. b0 ∈ (toNat X1))' in text
    assert 'def (paletteNormal X Y) = allImpl (b0. b0 ∈ (listLength X)) (b0. palettePrefix (X, b0) Y)' in text
    assert '(graphContractColoring ((diagramCodeGraph X0), X10) Y)' in text
    assert '(paletteNormal X11 Y)' in text
    assert '(injectiveFun (diagramCodeRing X))' in text
    assert '(2 ∈ (listLength (diagramCodeRing X)))' in text
    assert 'upair (1, (p0 b0)) (0, b1)' in text
    assert 'def (diagramModelGood X Y) = ((diagramSeedEvaluation X1 (X0, (0, Y))) || (diagramCodeGood X0 Y))' in text
    assert 'def (colorMatchingMatrix X Y) = naturalRecursion (0, X)' in text
    assert '(allImpl (b1. b1 ∈ b0) (b1. not (diagramExtensionAtTrace (diagramDecode X) b1)))' in text
    assert '(b1. (traceFlip X1 (Y, b1)) ∈ (diagramBadFamily X0 X1))' in text
    assert 'def (mapContractSparse X Y) = mapSparse X (mapContractDarts X Y)' in text
    assert '(injectiveFun (functionGraph (listLength (toList Y)) (b0. mapNodeOrbit X (graphApply (toList Y) b0))))' in text
    assert '(((listLength Y) = (succ (succ 2))) => (mapContractTriadExists X Y))' in text
    assert '(b0. mapContractTriad (X0, (mapContractDarts X0 Y)) b0)' in text
    assert '(b0. mapFaceAdjacent X0 (Y, b0))' in text
    # Occurrence has the exact source/target/region layout and does not assume
    # injectivity of h. Restricted connectivity starts at node(face(x)), not x.
    assert 'def (mapFaceAdjacent X Y) = existsAnd (b0. b0 ∈ (mapFaceOrbit X Y0)) (b0. (graphApply (mapEdge X) b0) ∈ (mapFaceOrbit X Y1))' in text
    assert 'def (mapConfigurationOccurs X Y) = ((mapEmbeddable X0 X1) && (mapPreembedding (X0, (Y0, (mapRingKernel X0 X1))) Y1))' in text
    assert 'def (mapPreembeddingTyped X Y) = allImpl (b0. b0 ∈ (mapDarts X0)) (b0. (graphApply Y b0) ∈ (mapDarts X10))' in text
    assert '(graphApply Y (graphApply (mapFace X0) b0)) = (graphApply (mapFace X10) (graphApply Y b0))' in text
    assert '(natCard (mapFaceOrbit X0 b0)) = (natCard (mapFaceOrbit X10 (graphApply Y b0)))' in text
    assert '(mapFaceClosure X0 (mapEdgeCentral (X0, X10) Y))' in text
    assert 'def (mapRlinkConnected X Y) = allImpl (b0. (b0_0 ∈ (mapRegion X Y)) && (b0_1 ∈ (mapRegion X Y))) (b0. existsAnd (b1. (funImage (toList b1)) ⊆ (mapRegion X Y)) (b1. mapRlinkPath X ((graphApply (mapNode X) (graphApply (mapFace X) b0_0)), (listSnoc b1 b0_1))))' in text
    assert '(b1. mapAtRadiusTwo (X, (mapRegion X Y)) (b0, b1))' in text
    pre = next(l for l in text.splitlines() if l.startswith('def (mapPreembedding X Y) ='))
    assert 'injectiveFun' not in pre
    for name in NAMES:
        challenge, proof, state = d / 'challenge.umd', d / 'proof.ump', d / 'state.umd'
        run(BUILDER, name, base, challenge)
        run(PROVER, challenge, proof, '--save-state', state)
        assert b'challenge proven' in run(ROOT / 'check-solution', challenge, proof)
        # A separately implemented checker, with no prover or definition linkage.
        assert b'challenge proven' in run(ROOT / 'build/four-color/independent-check',
                                         data=proof.read_bytes(), cwd=d)
        run(PROVER, state, proof)
        assert b'challenge proven' in run(ROOT / 'check-solution', state, proof)
    # Named pair views can differ after loading earlier library results. This
    # chain previously passed fresh but failed at a subset-membership boundary.
    previous = base
    for name in ['bulk-fold-solution', 'bulk-fold-agreement', 'bulk-rule-fork', 'bulk-fold-fork', 'bulk-fold-default', 'bulk-list-valid', 'bulk-range-length', 'bulk-readback-block', 'bulk-readback']:
        run(BUILDER, name, previous, challenge)
        run(PROVER, challenge, proof, '--save-state', state)
        assert b'challenge proven' in run(ROOT / 'check-solution', challenge, proof)
        assert b'challenge proven' in run(ROOT / 'build/four-color/independent-check',
                                         data=proof.read_bytes(), cwd=d)
        previous = state
    # Isolate the new finite-support proof from the pre-existing raw cardinal
    # preparation path (whose named natural-number views require recipes).
    # All prerequisites are proved and checked, never assumed; the support
    # theorems themselves are absent from this state.
    support_base = base
    for index, (family, name) in enumerate([
            ('cardinal', 'finite-induction'), ('cardinal', 'finite-image'),
            ('cardinal', 'finite-union'), ('cardinal', 'natural-cardinality'),
            ('list', 'list-image-finite'), ('list', 'list-length-natural')]):
        run(ROOT / f'definitions/build-{family}-challenge', name, support_base, challenge)
        support_base = d / f'support-preparation-{index}.umd'
        executable = 'prove-cardinals' if family == 'cardinal' else 'prove-lists'
        run(ROOT / f'prover/{executable}', challenge, proof, '--save-state', support_base)
        assert b'challenge proven' in run(ROOT / 'check-solution', challenge, proof)
        assert b'challenge proven' in run(ROOT / 'build/four-color/independent-check',
                                         data=proof.read_bytes(), cwd=d)
    # The scalar wrapper's raw test should exercise its new transport, not the
    # existing cold raw integer-addition path inside weighted scan induction.
    # Check those two prerequisite laws normally, keeping the wrapper absent.
    scalar_base = base
    for index, name in enumerate(['diagram-scan-cons', 'diagram-scan-scale']):
        run(BUILDER, name, scalar_base, challenge)
        scalar_base = d / f'scalar-preparation-{index}.umd'
        run(PROVER, challenge, proof, '--save-state', scalar_base)
        assert b'challenge proven' in run(ROOT / 'check-solution', challenge, proof)
        assert b'challenge proven' in run(ROOT / 'build/four-color/independent-check',
                                         data=proof.read_bytes(), cwd=d)
    # Regression for automatic arity proofs of named constant dependencies:
    # the seed theorem transports traceSpace and nonzeroColors under binders.
    for name in ['diagram-vanishing-folds', 'boolean-support-or-zero', 'diagram-interior-support', 'boolean-support-and', 'boolean-support-not', 'boolean-support-rounded', 'finite-boolean-support', 'unordered-edge-color-transport', 'diagram-extension-exclusion', 'diagram-supported-coloring', 'diagram-supported-trace', 'diagram-support-boundary-edges', 'diagram-supported-boundary-value', 'color-word-trace-proper', 'color-xor-diagonal', 'color-bit-reconstruction', 'color-xor-bits', 'color-xor-cancel', 'diagram-deterministic-step', 'diagram-deterministic-run', 'diagram-deterministic-scan', 'diagram-color-scan-empty', 'diagram-color-scan-cons', 'diagram-boundary-words', 'diagram-support-cross', 'diagram-support-interior', 'diagram-support-function', 'diagram-support-vertex', 'diagram-vertices-finite', 'diagram-support-exists', 'diagram-support-boundary', 'diagram-support-disjoint', 'diagram-support-edge', 'diagram-support-codecs', 'diagram-decoded-codecs', 'diagram-extension-witness', 'diagram-extension-at-good', 'diagram-extension-good', 'diagram-cover-good', 'matching-chord-selection', 'matching-restriction', 'matching-selection-union', 'matching-edge-selection']:
        run(BUILDER, name, base, challenge)
        if name in ('finite-boolean-support', 'unordered-edge-color-transport', 'diagram-extension-exclusion', 'diagram-supported-coloring', 'diagram-supported-trace', 'diagram-support-boundary-edges', 'diagram-supported-boundary-value', 'color-word-trace-proper', 'color-xor-diagonal', 'diagram-boundary-words', 'diagram-support-cross', 'diagram-support-interior', 'diagram-support-function', 'diagram-support-vertex', 'diagram-vertices-finite', 'diagram-support-exists'):
            run(BUILDER, name, support_base, challenge)
        print(f'Four-color raw proof: {name}', flush=True)
        if name == 'diagram-color-scan-cons':
            run(BUILDER, name, scalar_base, challenge)
        run(PROVER, challenge, proof, '--no-cache', '--no-recipes')
        assert b'challenge proven' in run(ROOT / 'check-solution', challenge, proof)
        assert b'challenge proven' in run(ROOT / 'build/four-color/independent-check',
                                         data=proof.read_bytes(), cwd=d)
    # Disable caches only after preparing the pre-existing cardinal theory.
    # This exercises the NEW halves/evenness derivation, not reuse of its result.
    # Cold recipe-disabled construction of the old recursion/cardinality chain
    # has separate named/raw natural and membershipRecursion alignment issues.
    current = base
    for index, name in enumerate(['finite-parity-disjoint-union',
                                  'set-parity-invariant', 'finite-subset']):
        run(ROOT / 'definitions/build-cardinal-challenge', name, current, challenge)
        current = d / f'cardinal-preparation-{index}.umd'
        run(ROOT / 'prover/prove-cardinals', challenge, proof, '--save-state', current)
        assert b'challenge proven' in run(ROOT / 'check-solution', challenge, proof)
    run(ROOT / 'definitions/build-cardinal-challenge', 'finite-involution-even', current, challenge)
    run(ROOT / 'prover/prove-cardinals', challenge, proof, '--no-cache', '--no-recipes',
        '--save-state', state)
    assert b'challenge proven' in run(ROOT / 'check-solution', challenge, proof)
    assert b'challenge proven' in run(ROOT / 'build/four-color/independent-check',
                                     data=proof.read_bytes(), cwd=d)
    run(BUILDER, 'matching-even', state, challenge)
    run(PROVER, challenge, proof, '--no-cache', '--no-recipes')
    assert b'challenge proven' in run(ROOT / 'check-solution', challenge, proof)
    assert b'challenge proven' in run(ROOT / 'build/four-color/independent-check',
                                     data=proof.read_bytes(), cwd=d)
print(f'Four-color finitary: {len(NAMES)} fresh/reused proofs, both checkers, no admissions; binder/normalization/stream tests passed')
