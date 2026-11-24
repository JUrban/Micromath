"""Prove/replay the metric, open-set, constant-continuity and elementary connectedness batch, with separate algebra preparation.
Only two rolling preparation states are retained, not one dump per dependency.
"""
import json
import runpy
import re
import subprocess
from pathlib import Path

out = Path('build/jordan/proofs')
out.mkdir(parents=True, exist_ok=True)


def run(*args):
    p = subprocess.run(list(map(str, args)), capture_output=True)
    assert p.returncode == 0, (args, p.stdout.decode(), p.stderr.decode())
    return p


def counts(result, proof):
    m = re.search(rb'Exported (\d+) of (\d+) kernel steps', result.stderr)
    assert m, result.stderr
    return dict(exported=int(m[1]), generated=int(m[2]), bytes=proof.stat().st_size)


base = out / 'axioms.umd'
run('./build-axioms', '--universes', '1', base)
state = base
prep = {}
# Named algebra prerequisites. Their own dependencies are established once and
# saved. New ordered-field/metric helper recipes are counted in topology below.
real_names = [
    'real-normalize-valid', 'real-normalize-idempotent', 'real-normalize',
    'real-add-comm', 'real-add-assoc', 'real-add-zero', 'real-add-inverse',
    'real-neg-add', 'real-neg-valid', 'real-sub-valid',
    'real-max-valid', 'real-max-comm', 'real-max-assoc', 'real-max-idempotent',
    'real-le-linear', 'real-le-antisymmetric', 'real-le-transitive',
]
complex_names = [
    'cpx-real-valid', 'cpx-imag-valid', 'cpx-pair-real', 'cpx-pair-imag',
    'cpx-pair-roundtrip', 'cpx-pair-injective',
]
for index, (topic, name) in enumerate([('real', n) for n in real_names] + [('complex', n) for n in complex_names]):
    challenge, proof = out / 'preparation.umd', out / 'preparation.ump'
    saved = out / ('preparation-state-' + str(index % 2) + '.umd')
    run('./definitions/build-' + topic + '-challenge', name, state, challenge)
    p = run('./prover/prove-' + ('reals' if topic == 'real' else topic), challenge, proof, '--save-state', saved)
    assert run('./check-solution', challenge, proof).stdout == b'challenge proven\n'
    prep[name] = counts(p, proof)
    state = saved

report = {'algebra_preparation': prep, 'topology': {}, 'fresh': {}}
names = ['distance-symmetric', 'distance-zero', 'distance-triangle', 'distance-nonnegative', 'ball-open', 'open-empty', 'open-plane', 'open-union', 'open-intersection', 'open-bigunion', 'continuous-constant', 'open-relative', 'relative-open-ambient', 'relative-open-self', 'relative-open-empty', 'connected-empty', 'connected-singleton', 'relative-open-restrict', 'relative-open-transitive', 'relative-open-union', 'connected-union', 'continuous-nonexpansive', 'distance-real-axis', 'nonexpansive-real-axis', 'continuous-real-axis', 'interval-membership', 'interval-endpoints', 'interval-nonempty', 'interval-supremum', 'relative-open-radius', 'absolute-strict-upper', 'ball-real-axis', 'real-left-ball', 'real-right-ball', 'real-right-neighbor', 'interval-connected', 'relative-open-local', 'continuous-preimage-open', 'continuous-image-connected', 'continuous-interval-image', 'continuous-curve-image', 'connected-by-subsets', 'real-axis-connected', 'nonexpansive-horizontal', 'nonexpansive-vertical', 'continuous-horizontal', 'continuous-vertical', 'plane-connected', 'compact-empty', 'compact-singleton', 'finite-subcover-restrict', 'finite-subcover-union', 'compact-union', 'finite-subcover-member', 'finite-subcover-adjoin', 'interval-singleton', 'interval-compact', 'finite-subcover-indexed', 'open-envelope', 'relative-open-envelope', 'compact-relative-cover', 'continuous-image-compact', 'distance-positive', 'balls-disjoint', 'plane-hausdorff', 'point-separated-empty', 'point-separated-subset', 'point-separated-union', 'point-separated-finite', 'compact-point-separation', 'compact-closed', 'bounded-empty', 'bounded-subset', 'bounded-union', 'bounded-ball', 'bounded-finite-union', 'compact-bounded', 'positive-radius-split', 'uniform-nonexpansive', 'finite-positive-lower-bound', 'continuous-local-oscillation', 'compact-ball-cover-radius', 'compact-uniform', 'continuous-interval-uniform', 'continuous-curve-uniform', 'closed-point-ball', 'ball-complement-gap', 'compact-closed-separation', 'compact-metric-separation', 'compact-remove-open', 'compact-relative-complement', 'compact-curve-inverse', 'maximum-nonexpansive', 'minimum-nonexpansive', 'clamp-valid', 'reverse-valid', 'clamp-nonexpansive', 'reverse-distance', 'real-graph-map', 'real-graph-value', 'real-graph-nonexpansive', 'clamp-curve-nonexpansive', 'reverse-parameter-nonexpansive', 'clamp-curve-continuous', 'reverse-parameter-continuous', 'clamp-range', 'clamp-fixed', 'reverse-involution', 'reparam-value', 'reparam-map', 'continuous-reparam-nonexpansive', 'continuous-clamped', 'continuous-reversed', 'reverse-range', 'clamped-value', 'reversed-value', 'reversed-endpoints', 'clamped-image', 'reversed-image', 'positive-radius-scale', 'continuous-lipschitz', 'absolute-product-upper', 'affine-value', 'affine-lipschitz', 'affine-continuous', 'compose-value', 'continuous-compose', 'affine-real-continuous', 'continuous-affine-reparam', 'glue-value', 'glue-map', 'continuous-glue-cut', 'continuous-glue', 'unit-midpoint', 'continuous-concat', 'concat-value', 'concat-endpoints', 'concat-parameters', 'concat-half-left', 'concat-half-right', 'concat-image', 'path-subset', 'path-reversed', 'path-concat', 'path-image-connected', 'path-joined-symmetric', 'path-joined-transitive', 'constant-value', 'path-constant', 'path-joined-reflexive', 'curve-endpoints', 'path-endpoints', 'path-joined-endpoints', 'path-joined-subset', 'path-component-subset', 'path-component-self', 'path-component-equal', 'path-connected', 'unit-product', 'continuous-prefix', 'prefix-value', 'prefix-endpoints', 'prefix-image', 'path-prefix', 'path-image-joined', 'path-image-component', 'path-component-path-connected', 'path-component-connected', 'segment-parameter-continuous', 'segment-parameter-value', 'segment-parameter-endpoints', 'segment-parameter-range', 'real-continuous-value', 'horizontal-value', 'vertical-value', 'horizontal-segment-continuous', 'vertical-segment-continuous', 'horizontal-segment-value', 'vertical-segment-value', 'horizontal-segment-endpoints', 'vertical-segment-endpoints', 'maximum-strict-upper', 'interval-strict-bounds', 'interval-distance-bound', 'ball-coordinates', 'horizontal-segment-ball', 'vertical-segment-ball', 'horizontal-path-ball', 'vertical-path-ball', 'ball-point-coordinates', 'ball-corner', 'ball-path-joined', 'ball-path-connected', 'ball-connected', 'path-component-open', 'path-component-outside', 'path-component-complement-open', 'connected-subset-component', 'open-connected-path-connected', 'path-component-disjoint', 'two-path-components', 'continuous-curve-compact', 'continuous-curve-complement-open', 'jordan-from-path-components', 'axis-curve-continuous', 'axis-curve-endpoints', 'axis-trace-endpoints', 'axis-trace-connected', 'axis-trace-compact', 'axis-trace-joined', 'zero-walk-trace', 'zero-walk-valid', 'zero-walk-endpoints', 'walk-start-in-trace', 'walk-in-start', 'rectilinear-joined-reflexive', 'edge-walk-endpoints', 'edge-walk-valid', 'edge-walk-trace', 'rectilinear-joined-edge', 'walk-subset', 'rectilinear-joined-subset', 'append-walk-function', 'append-walk-old-value', 'append-walk-end', 'append-walk-domain', 'append-walk-range', 'append-walk-valid', 'append-walk-start', 'append-walk-trace', 'append-walk-in', 'rectilinear-joined-append', 'axis-trace-ball', 'ball-corner-edges', 'ball-rectilinear-joined', 'ball-rectilinear-extension', 'rectilinear-component-subset', 'rectilinear-component-self', 'rectilinear-component-open', 'rectilinear-component-complement-open', 'connected-subset-rectilinear-component', 'open-connected-rectilinear-joined', 'open-path-joined-rectilinear', 'grid-neighbor-symmetric', 'next-coordinate-interval', 'grid-edge-aligned', 'grid-neighbor-members', 'grid-neighbor-interval', 'grid-edge-vertices', 'vertical-segment-coordinates', 'horizontal-segment-coordinates', 'grid-neighbor-span', 'grid-neighbor-distinct', 'complex-coordinate-equality', 'grid-edge-vertex-endpoint', 'axis-trace-complex', 'grid-edge-orientation', 'grid-edge-trace-fixed', 'grid-transverse-intersection', 'next-coordinate-upper-bound', 'next-coordinate-unique', 'next-coordinate-overlap', 'grid-neighbor-ordered', 'grid-neighbor-same-span', 'grid-neighbor-overlap', 'grid-vertical-trace', 'grid-horizontal-trace', 'grid-vertical-intersection', 'grid-horizontal-intersection', 'grid-edge-intersection', 'real-least-singleton', 'real-least-unique', 'real-least-insert', 'finite-real-minimum-exists', 'real-minimum-choice', 'finite-real-minimum', 'upper-coordinates-membership', 'next-coordinate-from-least', 'finite-next-coordinate', 'finite-next-coordinate-bounded', 'next-coordinate-tail', 'finite-upper-coordinates', 'next-coordinate-cardinality', 'interval-split', 'zero-walk-edges', 'append-walk-edges', 'zero-coordinate-walk', 'append-coordinate-walk', 'walk-endpoints-range', 'coordinate-walk-endpoints', 'advance-coordinate-walk', 'complete-coordinate-walk', 'finite-coordinate-walk', 'coordinate-walk-step', 'coordinate-walk-monotone', 'walk-vertex-range', 'coordinate-walk-vertex-bounds', 'coordinate-walk-range-bounds', 'interval-between-members', 'coordinate-walk-spans', 'segment-parameter-inverse', 'segment-parameter-covers', 'horizontal-segment-covers', 'vertical-segment-covers', 'map-walk-graph', 'map-walk-value', 'map-walk-endpoints', 'map-walk-range', 'map-walk-edges', 'map-walk-valid', 'horizontal-walk-valid', 'vertical-walk-valid', 'horizontal-grid-edge', 'vertical-grid-edge', 'horizontal-grid-walk-edges', 'vertical-grid-walk-edges', 'walk-trace-containment', 'horizontal-walk-endpoints', 'vertical-walk-endpoints', 'horizontal-segment-contains', 'vertical-segment-contains', 'horizontal-grid-trace-containment', 'vertical-grid-trace-containment', 'horizontal-coordinate-walk-containment', 'vertical-coordinate-walk-containment', 'finite-horizontal-grid-refinement', 'finite-vertical-grid-refinement', 'reverse-walk-graph', 'reverse-walk-value', 'reverse-walk-endpoints', 'reflected-index-bounds', 'reflected-index-involution', 'reflected-index-adjacency', 'reverse-walk-edges', 'reverse-walk-range', 'reverse-walk-valid', 'segment-parameter-reversal', 'horizontal-segment-reversal', 'vertical-segment-reversal', 'axis-trace-symmetric', 'walk-edge-in-trace', 'walk-end-in-trace', 'reverse-walk-trace-subset', 'reverse-walk-reflected-edge', 'reverse-walk-trace', 'reverse-walk-in', 'grid-edge-symmetric', 'reverse-grid-walk-edges', 'finite-horizontal-grid-refinement-any-order', 'finite-vertical-grid-refinement-any-order', 'finite-axis-grid-refinement', 'concat-walk-graph', 'concat-walk-length-natural', 'concat-walk-value', 'sum-index-partition', 'sum-index-left', 'sum-index-shift', 'concat-walk-left-value', 'concat-walk-right-value', 'concat-walk-end', 'concat-walk-prefix-value', 'concat-walk-start', 'concat-walk-range', 'sum-index-successor', 'concat-walk-edges', 'concat-walk-valid', 'walk-contained-edges', 'concat-walk-in', 'concat-walk-trace-parts', 'concat-walk-trace', 'finite-walk-grid-refinement', 'coordinate-grid-finite', 'coordinate-grid-real', 'coordinate-grid-member', 'walk-vertices-finite', 'walk-coordinate-grid', 'walk-grid-refinement', 'walk-family-vertices-finite', 'walk-family-vertices-member', 'walk-family-grid-refinement', 'slice-walk-graph', 'slice-walk-length-natural', 'slice-walk-value', 'slice-walk-endpoints', 'sum-index-strict', 'natural-interval-inclusion', 'slice-walk-edges', 'slice-walk-range', 'slice-walk-valid', 'walk-vertex-in-trace', 'slice-walk-trace-subset', 'slice-walk-in', 'walk-gap-indices', 'erase-walk-loop', 'erase-walk-loop-edges', 'walk-simple-reduction', 'walk-simple-grid-refinement', 'vertex-simple-injective', 'grid-edges-disjoint-endpoints', 'simple-grid-disjoint-edges', 'grid-edge-endpoints', 'grid-edges-shared-endpoint', 'separated-successor-pairs', 'simple-grid-nonadjacent-edges', 'simple-grid-adjacent-edges', 'concat-parameter-recovery', 'curve-join-parameters', 'concat-injective', 'arc-concat', 'segment-parameter-recovery', 'segment-parameter-injective', 'horizontal-segment-arc', 'vertical-segment-arc', 'arc-reversed', 'segment-parameter-injective-any-order', 'horizontal-segment-arc-any-order', 'vertical-segment-arc-any-order', 'grid-neighbor-separated', 'grid-edge-arc', 'grid-edges-excluded-endpoint', 'simple-grid-earlier-edge', 'simple-grid-prefix-intersection', 'prefix-trace-zero', 'prefix-trace-successor', 'grid-edge-prefix-arc', 'simple-grid-prefix-arc-step', 'simple-grid-walk-arc', 'walk-arc-path', 'walk-distinct-endpoints-nonzero', 'rectilinear-joined-arc', 'open-connected-arc-joined', 'open-path-joined-arc', 'arc-joined-subset', 'arc-joined-symmetric', 'curve-cycle-parameters', 'half-unit-bounds', 'concat-cycle-injective', 'arc-cycle', 'grid-edges-distinct-intersection', 'simple-grid-closing-edge-intersection', 'simple-grid-closing-intersection', 'grid-polygon-intersection', 'grid-polygon-curve', 'grid-polygon-compact', 'grid-polygon-complement-open', 'grid-lines-membership', 'open-rectangle-membership', 'grid-edge-trace-lines', 'grid-cell-lines-disjoint', 'grid-cell-edge-disjoint', 'grid-vertex-lines', 'grid-walk-trace-lines', 'grid-polygon-lines', 'grid-cell-polygon-disjoint', 'open-rectangle-open', 'rectangle-coordinates', 'horizontal-segment-rectangle', 'vertical-segment-rectangle', 'horizontal-path-rectangle', 'vertical-path-rectangle', 'rectangle-corner', 'rectangle-path-joined', 'rectangle-path-connected', 'rectangle-connected', 'path-connected-subset-component', 'grid-cell-polygon-complement', 'grid-cell-polygon-component', 'rectangle-nonempty', 'grid-cell-nonempty', 'closure-contains', 'closure-monotone', 'closure-component', 'interval-interior-approximation', 'rectangle-closure-point', 'rectangle-closed-closure', 'grid-cell-closed-closure', 'grid-cell-boundary-component', 'grid-cells-common-boundary-component', 'edge-interior-membership', 'grid-edge-interior-vertex', 'grid-edge-interior-disjoint', 'disjoint-complement-subset', 'grid-polygon-omitted-edge', 'omitted-edge-polygon-complement', 'grid-cells-unused-edge-component', 'horizontal-edge-interior-point', 'vertical-edge-interior-point', 'closed-rectangle-coordinates', 'horizontal-common-side-witness', 'vertical-common-side-witness', 'horizontal-grid-cell-crossing', 'vertical-grid-cell-crossing', 'path-component-common-point', 'path-component-common-subset', 'finite-sequence-constant', 'finite-path-component-chain', 'path-component-members-joined', 'grid-cell-point-member', 'horizontal-cell-points-joined', 'vertical-cell-points-joined', 'adjacent-cell-points-joined', 'finite-cell-component-chain', 'right-halfplane-path-joined', 'right-halfplane-path-connected', 'left-halfplane-path-joined', 'left-halfplane-path-connected', 'upper-halfplane-path-joined', 'upper-halfplane-path-connected', 'lower-halfplane-path-joined', 'lower-halfplane-path-connected', 'rectangle-exterior-halfplanes', 'rectangle-exterior-connected', 'rectangle-exterior-nonempty', 'plane-complement-antitone', 'rectangle-exterior-component', 'rectangle-other-components-inside', 'closed-rectangle-bounded', 'rectangle-exterior-unbounded', 'rectangle-unbounded-component', 'origin-ball-closed-square', 'bounded-square-enclosure', 'bounded-unbounded-component', 'compact-unbounded-component', 'grid-polygon-unbounded-component', 'grid-cell-boundary-joined', 'grid-closed-cell-component', 'grid-cells-common-boundary-equal', 'finite-predicate-chain', 'finite-predicate-crossing', 'finite-real-crossing', 'coordinate-walk-crossing', 'finite-grid-bracket', 'finite-grid-cell-cover', 'finite-grid-component-cover', 'grid-cells-membership', 'grid-cells-finite', 'grid-cells-valid', 'grid-cell-record-geometry', 'grid-cell-record-validity', 'grid-cell-record-member', 'finite-grid-set-cover', 'finite-grid-set-component-cover', 'next-coordinate-union', 'next-coordinate-padding', 'grid-neighbor-padding', 'grid-vertex-padding', 'grid-edge-padding', 'grid-polygon-padding', 'padded-grid-finite', 'padded-grid-frame', 'origin-ball-open-square', 'bounded-open-square-enclosure', 'grid-polygon-enclosure', 'rectangle-open-in-closed', 'next-coordinate-restrict', 'grid-neighbor-restrict', 'grid-edge-restrict', 'coordinate-grid-contained', 'grid-walk-vertices', 'grid-polygon-vertex-image', 'grid-polygon-coordinate-contained', 'grid-polygon-finite-grid', 'grid-polygon-framed', 'closed-rectangle-open-square-enclosure', 'plane-subset-complement-cover', 'bounded-nested-squares', 'grid-polygon-frame', 'component-enclosure-cover', 'framed-grid-component-cover', 'grid-polygon-component-cover', 'ray-crossing-symmetric', 'polygon-crossings-finite', 'polygon-parity-rounded', 'polygon-edge-close', 'polygon-edge-step', 'grid-polygon-indexed-edges', 'ray-crossing-origin-invariant', 'polygon-crossings-membership', 'ray-crossing-horizontal-excluded', 'ray-crossing-right-excluded', 'ray-crossing-rightward', 'polygon-crossings-rightward', 'ray-crossing-lost', 'ray-crossing-trace', 'ray-crossing-lost-intersection', 'ray-crossing-disjoint-move', 'polygon-edge-trace-contained', 'polygon-crossings-disjoint-move', 'polygon-parity-disjoint-move', 'polygon-crossings-single-loss', 'polygon-parity-single-loss', 'polygon-parity-isolated-crossing', 'vertical-ray-crossing-step', 'polygon-edge-first', 'polygon-edge-injective', 'simple-walk-no-reverse-edges', 'simple-walk-closing-distinct', 'polygon-edge-unoriented-injective', 'polygon-indexed-intersection', 'polygon-indexed-interior-disjoint', 'polygon-other-edges-finite', 'polygon-edge-trace-compact', 'polygon-edge-local-isolation', 'polygon-other-trace-inclusion', 'polygon-parity-other-trace-crossing', 'point-separated-ball', 'polygon-edge-isolating-ball', 'axis-trace-avoiding-ball', 'horizontal-ball-straddle', 'horizontal-avoiding-straddle', 'vertical-isolated-crossing', 'polygon-vertical-local-parity', 'polygon-indexed-containment', 'polygon-trace-split-cover', 'axis-trace-vertical-coordinate', 'polygon-vertical-complement-parity', 'ray-crossing-height-form', 'ray-crossing-height-invariant', 'polygon-crossings-invariant', 'real-threshold-gap', 'ray-crossing-vertical-gap', 'polygon-crossings-vertical-gap', 'polygon-parity-vertical-gap', 'polygon-crossings-two-changes', 'polygon-parity-two-changes', 'real-threshold-change', 'ray-crossing-vertical-change', 'horizontal-edge-vertical-intersection', 'horizontal-edge-gap-sides', 'horizontal-edge-endpoint-change', 'ray-crossing-endpoint-change']
names += ['ray-endpoint-change-rounded', 'polygon-endpoint-value',
          'polygon-endpoint-step', 'polygon-endpoint-close',
          'polygon-crossings-cycle', 'polygon-parity-upward-move',
          'polygon-parity-vertical-move']
names += ['polygon-parity-aligned-move', 'polygon-parity-walk', 'polygon-parity-rectilinear-joined', 'polygon-parity-path-joined', 'polygon-parity-component']
names += ['open-separated-components', 'open-separated-disconnected', 'polygon-opposite-parity-separated', 'polygon-vertical-distinct-components', 'polygon-vertical-complement-disconnected']
names += ['finite-sequence-antitone', 'finite-cycle-nonincreasing-constant', 'finite-sequence-minimum', 'grid-neighbor-le-next', 'grid-edge-horizontal', 'grid-edge-distinct', 'grid-horizontal-fork', 'polygon-edge-indices', 'polygon-incoming-edge', 'grid-polygon-height-nonconstant', 'grid-polygon-upward-edge', 'grid-polygon-vertical-witness', 'grid-polygon-distinct-components', 'grid-polygon-complement-disconnected']
names += runpy.run_path(str(Path(__file__).with_name('test-jordan-boundary.py')))['CHALLENGES']
names += ['two-path-components-from-bound', 'grid-polygon-jordan-from-bound']
implemented = {l.split()[0] for l in run('./prover/prove-topology', '--list').stdout.decode().splitlines() if l.endswith('implemented')}
assert set(names) <= implemented, set(names) - implemented
names += sorted(implemented - set(names))
for name in names:
    # Completeness is existing real analysis, prepared only when first needed.
    # Account for it separately from the interval-specific argument.
    prerequisites = {'interval-supremum': ['real-sup-valid', 'real-sup-upper', 'real-sup-least'],
                     'real-right-neighbor': ['real-rational-density'],
                     'compact-empty': ['finite-empty'], 'compact-singleton': ['finite-singleton'],
                     'finite-subcover-union': ['finite-subset', 'finite-disjoint-union', 'finite-union'],
                     'interval-compact': ['real-sup-approximation'],
                     'finite-subcover-indexed': ['finite-image-section'],
                     'point-separated-finite': ['finite-union-closure'],
                     'positive-radius-scale': ['real-min-mul-nonnegative', 'real-mul-assoc', 'real-mul-one', 'real-mul-zero', 'real-mul-comm', 'real-inverse-positive', 'real-mul-inverse', 'real-mul-valid', 'real-inv-valid'],
                     'affine-lipschitz': ['real-distributive'],
                     'reflected-index-bounds': ['int-nonnegative-natural'],
                     'concat-walk-length-natural': ['natural-add-interval']}.get(name, [])
    if prerequisites:
        for index, dependency in enumerate(prerequisites):
            challenge, proof = out / 'preparation.umd', out / 'preparation.ump'
            saved = out / ('late-preparation-state-' + str(index % 2) + '.umd')
            topic = 'cardinal' if dependency.startswith('finite-') else 'arithmetic' if (dependency.startswith('int-') or dependency == 'natural-add-interval') else 'real'
            run('./definitions/build-' + topic + '-challenge', dependency, state, challenge)
            p = run('./prover/prove-' + topic + ('' if topic == 'arithmetic' else 's'), challenge, proof, '--save-state', saved)
            assert run('./check-solution', challenge, proof).stdout == b'challenge proven\n'
            prep[dependency] = counts(p, proof)
            state = saved
    challenge, proof = out / 'topology.umd', out / 'topology.ump'
    saved = out / ('topology-state-1.umd' if state == out / 'topology-state-0.umd' else 'topology-state-0.umd')
    run('./definitions/build-jordan-challenge', name, state, challenge)
    p = run('./prover/prove-topology', challenge, proof, '--save-state', saved, '--profile')
    (out / (name + '.log')).write_bytes(p.stderr)
    assert run('./check-solution', challenge, proof).stdout == b'challenge proven\n'
    report['topology'][name] = counts(p, proof)
    # Saved named theorem: selecting it again must not repeat its proof.
    reused = out / 'reused.ump'
    p = run('./prover/prove-topology', saved, reused)
    assert counts(p, reused)['exported'] == 4
    assert run('./check-solution', saved, reused).stdout == b'challenge proven\n'
    state = saved
    fresh, cert = out / 'fresh.umd', out / 'fresh.ump'
    run('./definitions/build-jordan-challenge', name, base, fresh)
    p = run('./prover/prove-topology', fresh, cert)
    assert run('./check-solution', fresh, cert).stdout == b'challenge proven\n'
    report['fresh'][name] = counts(p, cert)

# The interval compactness proof will use this general real-analysis interface.
# Measure its preparation separately, and test it fresh as well as from state.
helper = 'real-sup-approximation'
challenge, proof, saved = (out / (helper + suffix) for suffix in ['.umd', '.ump', '-theory.umd'])
run('./definitions/build-real-challenge', helper, state, challenge)
p = run('./prover/prove-reals', challenge, proof, '--save-state', saved)
assert run('./check-solution', challenge, proof).stdout == b'challenge proven\n'
if helper not in prep:
    prep[helper] = counts(p, proof)
else:
    assert counts(p, proof)['exported'] == 4
p = run('./prover/prove-reals', saved, out / 'helper-reused.ump')
assert counts(p, out / 'helper-reused.ump')['exported'] == 4
assert run('./check-solution', saved, out / 'helper-reused.ump').stdout == b'challenge proven\n'
run('./definitions/build-real-challenge', helper, base, out / 'helper-fresh.umd')
p = run('./prover/prove-reals', out / 'helper-fresh.umd', out / 'helper-fresh.ump')
assert run('./check-solution', out / 'helper-fresh.umd', out / 'helper-fresh.ump').stdout == b'challenge proven\n'
report['fresh_analysis_helpers'] = {helper: counts(p, out / 'helper-fresh.ump')}
state = saved

# Finite witness selection and predicate closure are shared cardinal prerequisites.
# Keep its cost separate from topology, and check both binder transport and
# reconstruction from bare axioms before relying on a saved copy.
report['fresh_cardinal_helpers'] = {}
for helper in ['finite-image-section', 'finite-union-closure']:
    challenge, proof, saved = (out / (helper + suffix) for suffix in ['.umd', '.ump', '-theory.umd'])
    run('./definitions/build-cardinal-challenge', helper, state, challenge)
    p = run('./prover/prove-cardinals', challenge, proof, '--save-state', saved)
    assert run('./check-solution', challenge, proof).stdout == b'challenge proven\n'
    if helper not in prep:
        prep[helper] = counts(p, proof)
    else:
        assert counts(p, proof)['exported'] == 4
    assert prep[helper]['exported'] < (14000 if helper == 'finite-union-closure' else 10000), prep[helper]
    p = run('./prover/prove-cardinals', saved, out / 'selection-reused.ump')
    assert counts(p, out / 'selection-reused.ump')['exported'] == 4
    assert run('./check-solution', saved, out / 'selection-reused.ump').stdout == b'challenge proven\n'
    run('./definitions/build-cardinal-challenge', helper, base, out / 'selection-fresh.umd')
    p = run('./prover/prove-cardinals', out / 'selection-fresh.umd', out / 'selection-fresh.ump')
    assert run('./check-solution', out / 'selection-fresh.umd', out / 'selection-fresh.ump').stdout == b'challenge proven\n'
    report['fresh_cardinal_helpers'][helper] = counts(p, out / 'selection-fresh.ump')
    state = saved

# These dependency orders exposed different named/expanded cyclic-trace forms.
# Fresh checks keep a saved library from masking that representation boundary.
report['fresh_component_separation'] = {}
for helper in ['polygon-opposite-parity-separated', 'polygon-vertical-distinct-components']:
    challenge, proof = out / 'component-fresh.umd', out / 'component-fresh.ump'
    run('./definitions/build-jordan-challenge', helper, base, challenge)
    p = run('./prover/prove-topology', challenge, proof)
    assert run('./check-solution', challenge, proof).stdout == b'challenge proven\n'
    report['fresh_component_separation'][helper] = counts(p, proof)

# This dependency order first requests named graph application and cyclic-edge
# uniqueness after the constructors already have fold scopes / cached laws.
report['fresh_polygon_witness'] = {}
for helper in ['grid-polygon-height-nonconstant', 'grid-polygon-complement-disconnected']:
    challenge, proof = out / 'polygon-witness-fresh.umd', out / 'polygon-witness-fresh.ump'
    run('./definitions/build-jordan-challenge', helper, base, challenge)
    p = run('./prover/prove-topology', challenge, proof)
    assert run('./check-solution', challenge, proof).stdout == b'challenge proven\n'
    report['fresh_polygon_witness'][helper] = counts(p, proof)

# Do not let an unavailable challenge be mistaken for an implemented theorem.
for unavailable in ['polygon-crossing-obstruction']:
    run('./definitions/build-jordan-challenge', unavailable, state, out / 'unproved.umd')
    p = subprocess.run(['./prover/prove-topology', str(out / 'unproved.umd'), str(out / 'unproved.ump')], capture_output=True)
    assert p.returncode != 0 and b'not implemented' in p.stderr
report['totals'] = {section: {k: sum(v[k] for v in report[section].values()) for k in ['exported', 'generated', 'bytes']}
                    for section in ['algebra_preparation', 'topology']}
(out / 'costs.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'topology': report['topology'], 'totals': report['totals']}, indent=2))
