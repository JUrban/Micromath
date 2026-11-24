"""Check crosscut foundations without mistaking them for the alternating theorem."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import time

root = Path(__file__).resolve().parents[1]
packages = {}
packages['separator'] = ['path-endpoints-joined', 'path-avoids-obstacle',
         'path-separator-crossing', 'path-union-separator-crossing',
         'grid-crosscut-arc', 'grid-crosscut-interior-disjoint']
packages['construction'] = ['slice-zero-trace', 'grid-cycle-cut',
    'two-arcs-grid-polygon', 'polygon-crosscut-auxiliary',
    'arc-interior-connected', 'arc-interior-nonempty',
    'walk-arc-interior-equality', 'walk-arc-interior-connected',
    'grid-crosscut-interior-connected', 'grid-crosscut-interior-nonempty',
    'grid-crosscut-side', 'connected-union-separator-crossing']
packages['assembly'] = ['three-crosscuts-share-side', 'grid-k33-crossing-reduction']
packages['local-sides'] = ['framed-grid-boundary-components'] + [
    'grid-vertex-' + direction + '-transfer' for direction in
    ('south-north', 'east-west', 'south-east', 'east-north', 'north-west', 'west-south')]
packages['transfer'] = ['grid-crosscut-opposite-component', 'grid-polygon-restrict',
                        'two-polygons-common-grid']
packages['edge-bridge'] = ['walk-edge-set-support', 'polygon-edge-set-support',
    'walk-edge-set-finite', 'polygon-edge-set-finite', 'edge-set-support-union',
    'edge-set-polygon-jordan', 'polygon-edge-set-typed', 'edge-star-union',
    'grid-edge-set-incidence', 'polygon-crosscut-edge-separator',
    'nontrivial-walk-edge-set-support']
packages['edge-traversal'] = [
    'grid-edge-endpoints-selected', 'grid-edge-vertices-finite',
    'polygon-edge-family', 'grid-edge-vertices-member',
    'append-walk-simple', 'append-walk-vertex-image',
    'zero-walk-simple', 'zero-walk-vertex-image',
    'grid-edge-path-append', 'grid-edge-path-exists',
    'grid-edge-maximal-path', 'grid-edge-star-neighbor',
    'grid-edge-star-other', 'polygon-edge-set-contained',
    'grid-edge-path-cycle-suffix', 'grid-edge-path-other-end',
    'grid-edge-cycle-contained', 'grid-edge-trace-equality',
    'polygon-edge-trace-injective', 'polygon-star-at-index',
    'polygon-support-grid-index', 'polygon-edge-degree-two',
    'grid-edge-degree-two-substar', 'grid-edge-common-vertex',
    'grid-edge-cycle-saturated', 'grid-edge-cycle-traversal',
    'structural-edge-set-jordan', 'polygon-edge-connected',
    'polygon-edge-cycle',
]
packages['attachment-incidence'] = [
    'edge-star-monotone', 'edge-star-empty',
    'grid-edge-degree-two-local', 'grid-edge-degree-two-away',
    'grid-crosscut-boundary-star', 'edge-star-support',
    'polygon-crosscut-star-transfer',
]
packages['auxiliary-containment'] = ['grid-edge-interior-nonempty', 'same-edge-trace', 'grid-edge-support-reflection', 'grid-edge-family-union', 'walk-edge-family', 'polygon-crosscut-edge-containment', 'polygon-crosscut-auxiliary-contained']
packages['theta-comparison'] = [
    'edge-crossings-union', 'edge-crossings-finite', 'edge-parity-union',
    'edge-parity-three-paths', 'ray-crossing-same-edge',
    'grid-edge-selected-crossing', 'polygon-edge-crossings', 'polygon-edge-parity',
    'grid-point-label-closure', 'polygon-edge-component-closure',
    'grid-polygon-parity-witness', 'polygon-component-trap',
    'polygon-opposite-parity-point', 'three-cycle-crosscut-obstruction',
]
packages['theta-construction'] = ['grid-edge-support-equality', 'two-arcs-grid-polygon-edges', 'reverse-walk-edge-set', 'three-arcs-grid-polygons', 'grid-edge-families-apart', 'nontrivial-grid-walk-endpoints', 'simple-walk-endpoints-distinct', 'three-arcs-grid-separators', 'arc-interior-closure', 'walk-arc-interior-closure', 'grid-crosscut-interior-closure', 'connected-closure-component', 'grid-crosscut-attachment-component']
packages['theta-geometric-core'] = ['grid-edge-midpoint-interior', 'three-arcs-grid-separation', 'three-arcs-grid-connected-obstruction', 'simple-grid-prefix-vertex']
packages['theta-k33'] = ['grid-k33-obstruction']
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--package', choices=packages, default='separator')
parser.add_argument('--report', type=Path, help='validate an existing verification run')
parser.add_argument('--state', type=Path, help='initial theory for a new run')
args = parser.parse_args()
names = packages[args.package]
if args.report:
    report = args.report.resolve()
    if report.is_dir():
        report /= 'report.json'
else:
    out = root / 'build/proof-dev' / ('crosscut-test-' + str(time.time_ns()))
    command = [sys.executable, str(root / 'tools/proof-dev.py'), 'topology', *names,
               '--mode', 'verify', '--profile', '--no-build', '--output', str(out)]
    if args.state:
        command += ['--state', str(args.state.resolve())]
    subprocess.run(command, cwd=root, check=True)
    report = out / 'report.json'
data = json.loads(report.read_text())
assert data['status'] == 'passed' and data['family'] == 'topology'
assert [r['challenge'] for r in data['results']] == names
for result in data['results']:
    for mode in ('continuation', 'fresh', 'reuse'):
        assert result[mode]['independently_checked']
    assert result['reuse']['exported'] == 4
ledger = subprocess.run([sys.executable, 'tools/proof-plan.py',
                         'prover/jordan/theta-plan.json' if args.package.startswith('theta-') else 'prover/jordan/crossing-plan.json', '--json',
                         '--report', str(report)], cwd=root, check=True,
                        capture_output=True, text=True)
status = json.loads(ledger.stdout)
if not args.package.startswith('theta-'):
    assert status['nodes']['polygon-crossing-obstruction']['builder'] == 'unavailable'
for name in names:
    if name in status['nodes']:
        assert status['nodes'][name]['observations'][0]['modes'] == ['continuation', 'fresh', 'reuse']
# A real challenge dump must fail proof generation while its geometry is absent.
out = root / 'build/jordan/crosscut-status'
out.mkdir(parents=True, exist_ok=True)
challenge, proof = out / 'challenge.umd', out / 'solution.ump'
subprocess.run([str(root / 'definitions/build-jordan-challenge'),
                'polygon-crossing-obstruction', data['final_state'], str(challenge)], check=True)
result = subprocess.run([str(root / 'prover/prove-topology'), str(challenge), str(proof)],
                        capture_output=True, text=True)
assert result.returncode != 0 and 'not implemented' in result.stderr
if args.package.startswith('theta-'):
    assert status['nodes']['grid-k33-obstruction']['builder'] == 'implemented'
    assert status['nodes']['k33-three-path-adapter']['builder'] == 'implemented'
challenge.unlink(missing_ok=True)
proof.unlink(missing_ok=True)
if args.package == 'theta-k33':
    print('Original grid K3,3 checked in all modes; independent alternating-crosscut target remains unavailable')
else:
    print(f'{len(names)} crosscut foundations checked in all modes; alternating-crosscut target remains unavailable')
