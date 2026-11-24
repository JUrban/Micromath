"""Check arc analysis/consumers; do not mistake an enclosure premise for a proof."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

root = Path(__file__).resolve().parents[1]
names = [
    'arc-compact', 'arc-uniform', 'arc-inverse-continuous',
    'arc-compact-avoidance', 'injective-curve-disjoint-images',
    'arc-compact-subsets-separated', 'interval-contained',
    'separated-intervals-disjoint', 'arc-separated-subintervals',
    'arc-two-point-clearance', 'arc-scaled-clearance',
    'grid-enclosure-avoiding-path',
    'enclosures-complement-connected',
]
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--package', choices=('analysis', 'surgery', 'finite', 'consumer', 'splice', 'connectivity', 'nonempty', 'closed-minimum', 'cycle-cuts', 'ears', 'pruning', 'surrounding', 'marked-cuts', 'chain-surgery', 'chain', 'uniform-grid', 'block-families', 'block-windows', 'sample-grid', 'subdivision', 'neighborhood', 'nonseparation', 'subarcs', 'complementary', 'first-contact', 'accessibility', 'closed-targets', 'protected-arm', 'disjoint-star', 'windows', 'access-family', 'terminal-tails', 'access-splitting', 'jordan-upper-bound', 'coordinate-extrema', 'coordinate-span', 'outer-crosscut', 'two-crosscuts', 'five-arcs', 'five-arcs-k33', 'component-count', 'jordan'), default='analysis')
p.add_argument('--report', type=Path)
p.add_argument('--state', type=Path)
a = p.parse_args()
if a.package == 'surgery':
    names = ['polygon-parity-components', 'three-cycle-joining']
elif a.package == 'finite':
    names = ['grid-edge-no-leaves-star-other', 'grid-edge-degree-two-no-leaves',
             'grid-edge-no-leaves-other-end', 'grid-edge-no-leaves-cycle',
             'grid-edge-cycle-contained']
if a.package == 'connectivity':
    names = ['grid-avoiding-joined-reflexive', 'grid-avoiding-joined-transitive',
             'grid-avoiding-joined-monotone', 'grid-family-vertex-union',
             'grid-two-connected-union', 'grid-avoiding-joined-first',
             'grid-two-connected-no-leaves', 'grid-two-connected-cycle']
if a.package == 'nonempty':
    names = ['one-step-walk-trace', 'nonempty-grid-arms-length',
             'nonempty-grid-arms-polygon', 'nonempty-three-arcs-grid-polygons',
             'nonempty-three-arcs-grid-separators', 'nonempty-three-arcs-grid-separation']
if a.package == 'cycle-cuts':
    names = ['grid-polygon-cut-arms', 'grid-walk-avoiding', 'grid-polygon-avoiding-indices',
             'grid-polygon-avoiding-vertex', 'grid-polygon-cut-vertices']
if a.package == 'ears':
    names = ['walk-first-hit-index', 'grid-edge-external-contact',
             'grid-walk-first-contact', 'grid-two-connected-ear']
if a.package == 'pruning':
    names = ['path-component-monotone', 'dense-connected-trapped', 'trapped-pruning',
             'dense-core-sides', 'grid-edge-core', 'grid-edge-barrier-sides',
             'grid-prune-edge', 'grid-prune-geometry', 'grid-polygon-two-connected',
             'grid-avoiding-joined-symmetric', 'grid-walk-first-contact-exterior',
             'grid-prune-access', 'grid-interior-pruning']
if a.package == 'surrounding':
    names = ['simple-grid-walk-geometry', 'compact-separated-trapped',
             'grid-theta-trapped-cycle', 'grid-two-connected-cycle-reduction',
             'grid-two-connected-surrounding']
if a.package == 'marked-cuts':
    names = ['grid-family-joined-reflexive', 'grid-family-joined-transitive',
             'grid-family-joined-symmetric', 'simple-walk-split',
             'grid-component-shortest-bridge', 'walk-boundary-vertices',
             'grid-family-edge-joined', 'grid-component-crosscut',
             'grid-walk-family-edges', 'grid-marked-edge-crosscut']
if a.package == 'chain-surgery':
    names = ['three-cycle-trapped-cover', 'grid-cycle-bridge-decrease',
             'grid-trapping-cycle-minimum']
if a.package == 'chain':
    names = ['simple-grid-closing-polygon', 'grid-cycle-two-edge-cut',
             'polygon-cut-parity', 'grid-cycle-single-cut-impossible',
             'grid-edge-label-congruence', 'grid-joined-class-transport',
             'grid-cycle-separator-contacts', 'grid-two-connected-joined',
             'grid-cycle-separated-bridge', 'grid-two-connected-shared-edge',
             'grid-three-family-nontrapping', 'grid-chain-nontrapping']
if a.package == 'uniform-grid':
    names = ['uniform-coordinate-successor', 'uniform-coordinate-order',
             'uniform-axis-finite', 'uniform-axis-member', 'uniform-axis-next',
             'uniform-axis-bracket', 'uniform-axis-size-bound',
             'uniform-bracket-close', 'uniform-grid-padding', 'uniform-grid-cover',
             'uniform-coordinate-four-steps', 'uniform-grid-interior-indices']
if a.package == 'block-families':
    names = ['four-edge-grid-polygon', 'grid-cell-boundary-polygon',
             'grid-cell-boundary-two-connected', 'four-edge-grid-trace',
             'grid-edge-in-family-support', 'four-edge-grid-sides',
             'grid-cell-boundary-sides', 'grid-block-two-connected',
             'interval-weak-bounds', 'horizontal-segment-closed-rectangle',
             'vertical-segment-closed-rectangle', 'axis-trace-closed-rectangle',
             'grid-cell-boundary-trace', 'grid-block-support']
if a.package == 'block-windows':
    names = ['uniform-window-cover', 'uniform-window-bound']
if a.package == 'sample-grid':
    names = ['uniform-window-valid', 'uniform-window-steps', 'close-index-upper',
             'grid-block-core-contained', 'grid-block-core-valid',
             'grid-blocks-common-cell', 'metric-block-cover', 'metric-block-bound',
             'uniform-window-metric', 'uniform-window-core-span',
             'uniform-block-valid', 'uniform-block-overlap', 'sample-axis-data',
             'sample-grid-block', 'sample-grid-overlap']
if a.package == 'subdivision':
    names = ['natural-reciprocal-small', 'uniform-subdivision-control',
             'subdivision-endpoints', 'subdivision-step', 'subdivision-order',
             'subdivision-cover', 'interval-diameter', 'subdivision-index-bounds',
             'subdivision-cell-geometry', 'arc-coarse-subdivision',
             'arc-subdivision-separated', 'metric-separation-radius',
             'finite-metric-separation', 'arc-subdivision-common-separation',
             'grid-chain-connected']
if a.package == 'accessibility':
    names = ['arc-terminal-prefix', 'concat-boundary-prefix', 'subarc-contained',
             'arc-follow-boundary', 'jordan-curve-access']
if a.package == 'access-family':
    names = ['arc-joined-path-joined', 'curve-outside-prefix-joined',
             'outside-prefix-separated', 'three-component-access-family']
if a.package == 'jordan':
    names = ['jordan-curve']
if a.package == 'component-count':
    names = ['two-path-components-from-bounds', 'jordan-two-path-components']
if a.package == 'five-arcs-k33':
    names = ['five-arcs-k33-embedding', 'jordan-complement-disconnected']
if a.package == 'five-arcs':
    names = ['disjoint-crosscuts-join', 'connected-complement-five-arcs']
if a.package == 'two-crosscuts':
    names = ['closed-curve-two-crosscuts']
if a.package == 'outer-crosscut':
    names = ['closed-set-outer-crosscut', 'closed-curve-outer-crosscut']
if a.package == 'coordinate-span':
    names = ['right-halfplane-open', 'left-halfplane-open', 'upper-halfplane-open',
             'lower-halfplane-open', 'connected-real-intermediate',
             'connected-imag-intermediate', 'arc-decomposition-not-horizontal',
             'arc-decomposition-not-vertical', 'closed-curve-positive-span']
if a.package == 'coordinate-extrema':
    names = ['continuous-dominated', 'continuous-real-coordinate',
             'continuous-negative-real-coordinate', 'continuous-imag-coordinate',
             'continuous-negative-imag-coordinate', 'compact-real-minimum',
             'real-curve-minimum',
             'curve-coordinate-extrema', 'closed-curve-coordinate-extrema']
if a.package == 'jordan-upper-bound':
    names = ['jordan-at-most-two-components']
if a.package == 'access-splitting':
    names = ['arc-outside-after', 'private-access-split', 'three-component-six-stars']
if a.package == 'terminal-tails':
    names = ['last-contact-restriction', 'access-private-terminal-tails']
if a.package == 'windows':
    names = ['closed-curve-cut-points', 'closed-curve-three-windows']
if a.package == 'disjoint-star':
    names = ['arc-endpoints-distinct', 'protected-arcs-disjoint-star',
             'three-arcs-disjoint-star']
if a.package == 'protected-arm':
    names = ['arc-split-interior', 'two-arcs-recenter', 'three-arcs-protected-arm']
if a.package == 'closed-targets':
    names = ['arc-trim-closed-targets', 'arc-between-closed-targets',
             'arc-follow-boundary-contained', 'arc-follow-boundary', 'two-arcs-join']
if a.package == 'first-contact':
    names = ['curve-contact-compact', 'curve-contact-nonempty',
             'closed-real-first-contact', 'first-contact-restriction']
if a.package == 'complementary':
    names = ['connected-closed-cover', 'arc-connected-endpoints',
             'closed-curve-two-arcs', 'arc-in-decomposition',
             'complementary-boundary-subarc']
if a.package == 'subarcs':
    names = ['interval-arc', 'subarc-endpoints', 'subarc-image', 'arc-subarc',
             'parameter-span-endpoints', 'curve-image-delete-pair',
             'subarc-interior-image', 'closed-curve-parameter-equality',
             'closed-interval-arc', 'closed-wrapped-subarc']
if a.package == 'nonseparation':
    names = ['compact-finite-union', 'grid-family-support-compact',
             'arc-exterior-witness', 'arc-complement-path-joined',
             'arc-complement-connected']
if a.package == 'neighborhood':
    names = ['arc-neighborhood-chain']
if a.package == 'closed-minimum':
    names = ['closed-real-minimum-exists', 'closed-real-minimum', 'compact-interval-minimum']
if a.package == 'splice':
    names = ['walk-simple-splice']
if a.package == 'consumer':
    names = ['open-avoiding-set-path']
if a.report:
    report = a.report.resolve()
    if report.is_dir():
        report /= 'report.json'
else:
    report = root / 'build/proof-dev' / ('arc-test-' + str(time.time_ns())) / 'report.json'
    cmd = [sys.executable, 'tools/proof-dev.py', 'topology', *names,
           '--mode', 'verify', '--profile', '--output', str(report.parent)]
    if a.state:
        cmd += ['--state', str(a.state.resolve())]
    subprocess.run(cmd, cwd=root, check=True)
data = json.loads(report.read_text())
assert data['status'] == 'passed' and data['family'] == 'topology'
assert [r['challenge'] for r in data['results']] == names
for result in data['results']:
    for mode in ('continuation', 'fresh', 'reuse'):
        assert result[mode]['independently_checked']
    assert result['reuse']['exported'] == 4

# Real challenge files must fail honestly while the geometric construction is
# missing. These are actual statements, not opaque axioms or placeholders.
with tempfile.TemporaryDirectory(prefix='arc-status-', dir=root/'build') as temp:
    challenge, proof = Path(temp)/'challenge.umd', Path(temp)/'solution.ump'
    for name in ('arc-grid-enclosure', 'arc-point-accessible'):
        subprocess.run([str(root/'definitions/build-jordan-challenge'), name,
                        data['final_state'], str(challenge)], check=True)
        r = subprocess.run([str(root/'prover/prove-topology'), str(challenge), str(proof)],
                           capture_output=True, text=True)
        assert r.returncode != 0 and 'not implemented' in r.stderr, (name, r.stderr)
        assert not proof.exists() or proof.stat().st_size == 0
print(f'Arc {a.package} package checked in all modes; deferred statements still rejected')
