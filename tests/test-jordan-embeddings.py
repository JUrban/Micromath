"""Labelled K3,3 contracts and checked grid, collar, and trimming packages."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

root = Path(__file__).resolve().parents[1]
names = ['nonempty-three-arcs-grid-connected-obstruction',
         'grid-k33-family-obstruction']
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--package', choices=('grid','collars','trimming','coordinates','annulus','fan','network','corridors','realization','grid-realization','nonplanarity','six-stars','assembler'), default='grid')
p.add_argument('--report', type=Path)
p.add_argument('--state', type=Path)
a = p.parse_args()
if a.package == 'collars':
    names = ['arc-remote-halves', 'k33-vertex-avoidance', 'k33-vertex-collars']
if a.package == 'trimming':
    names = ['first-contact-open-boundary', 'arc-trimmed-middle',
             'square-neighborhood', 'k33-trimmed-middles']
if a.package == 'coordinates':
    names = ['simple-closed-clamped', 'rectangle-boundary-simple',
             'rectangle-boundary-image', 'square-boundary-loop',
             'closed-curve-half-parameter', 'square-boundary-coordinates',
             'square-boundary-radius', 'square-boundary-value-radius',
             'square-boundary-ports']
if a.package == 'annulus':
    names = ['maximum-nonnegative-scale', 'absolute-nonnegative-scale',
             'plane-similarity-distance', 'plane-similarity-radius',
             'plane-similarity-injective', 'plane-similarity-mixed-bound',
             'scaled-curve-value', 'scaled-curve-map',
             'continuous-scaled-unit-curve', 'unit-square-global-radius',
             'segment-half-range', 'segment-parameter-ordered',
             'annulus-radius-formula', 'annulus-connector-radius',
             'annulus-connector-endpoints', 'annulus-connector-injective',
             'annulus-connector-arc', 'annulus-connector-interior',
             'square-annulus-connectors']
if a.package == 'fan':
    names = ['plane-similarity-surjective', 'closed-square-metric',
             'open-square-metric', 'scaled-square-coordinates',
             'annulus-trace-radial', 'square-port-frame',
             'square-spoke-value', 'square-spoke-endpoints',
             'square-spoke-radius', 'square-spoke-trace-ray',
             'square-spokes-meet', 'spoke-connector-contact',
             'curve-image-extensionality', 'square-spoke-axes',
             'ordered-square-fan', 'square-three-arm-fan']
if a.package == 'network':
    names = ['square-fan-arm-geometry', 'k33-fan-assignment',
             'k33-straight-ended-network']
if a.package == 'corridors':
    names = ['metric-tube-open', 'metric-tube-contains', 'metric-tube-near',
             'finite-compact-corridors', 'k33-disjoint-corridors']
if a.package == 'realization':
    names = ['connected-subset-rectilinear-joined', 'protected-rectilinear-joining',
             'k33-rectilinear-realization']
if a.package == 'grid-realization':
    names = ['walk-family-simple-grid-refinement', 'k33-grid-realization']
if a.package == 'assembler':
    names = ['k33-rectilinear-realization', 'k33-grid-realization']
if a.package == 'six-stars':
    names = ['three-arc-star-arms', 'six-stars-k33-embedding']
if a.package == 'nonplanarity':
    names = ['continuous-k33-obstruction']
if a.report:
    report = a.report / 'report.json' if a.report.is_dir() else a.report
else:
    report = root / 'build/proof-dev' / ('embedding-test-' + str(time.time_ns())) / 'report.json'
    command = [sys.executable, 'tools/proof-dev.py', 'topology', *names,
               '--mode', 'verify', '--universes', '1', '--profile',
               '--output', str(report.parent)]
    if a.state:
        command += ['--state', str(a.state.resolve())]
    subprocess.run(command, cwd=root, check=True)
data = json.loads(report.read_text())
assert data['status'] == 'passed' and data['family'] == 'topology'
assert [r['challenge'] for r in data['results']] == names
for result in data['results']:
    for mode in ('continuation', 'fresh', 'reuse'):
        assert result[mode]['independently_checked']
    assert result['reuse']['exported'] == 4

# Inspect small definition-only dumps, not the whole retained proof theory.
# Check the original labelled contracts, including the final implication.
# The full Jordan theorem must still remain unavailable.
with tempfile.TemporaryDirectory(prefix='embedding-contract-', dir=root/'build') as temp:
    base, challenge, proof = [Path(temp)/n for n in ('base.umd','challenge.umd','proof.ump')]
    subprocess.run([str(root/'build-axioms'), '--universes', '1', str(base)], check=True)
    for name in ['grid-k33-family-obstruction', 'k33-vertex-collars', 'k33-trimmed-middles', 'k33-rectilinear-realization',
                 'k33-grid-realization', 'continuous-k33-obstruction']:
        subprocess.run([str(root/'definitions/build-jordan-challenge'), name,
                        str(base), str(challenge)], check=True)
        printed = subprocess.run([str(root/'print-dump'), '--math', str(challenge)],
                                 capture_output=True, text=True, check=True)
        assert not printed.stderr, printed.stderr
        text = printed.stdout
        assert 'def (k33VerticesC X)' in text
        assert '(isList X0)' in text and '(isList X1)' in text
        assert '(domain X0)' in text and '(domain X1)' in text
        if name == 'grid-k33-family-obstruction':
            assert 'def (gridK33C X Y)' in text
            assert 'vertexSimpleWalkC' in text and 'walkEdges' in text
            assert 'finite' in text and 'Y00' in text and 'Y01' in text
        elif name == 'k33-vertex-collars':
            assert 'def (k33VertexObstaclesC X Y)' in text
            assert 'def (k33VertexCollarsC X Y)' in text
            assert 'closedSquareC' in text and 'disjoint' in text
        elif name == 'k33-trimmed-middles':
            assert 'def (k33TrimmedFamilyC X Y)' in text
            assert 'def (k33TrimmedMiddlesC X Y)' in text
            assert 'arcTrimmedPropertiesC' in text and 'openSquareC' in text
            assert 'firstContactParameter' in text and 'functionGraph' in text
        else:
            assert 'def (k33EmbeddingC X Y)' in text and '(arcC ' in text
            if name == 'k33-rectilinear-realization':
                assert 'def (rectilinearK33C X Y)' in text
                continue
            if name == 'k33-grid-realization':
                assert 'def (gridK33C X Y)' in text
                assert 'vertexSimpleWalkC' in text and 'walkEdges' in text
                continue
            assert name == 'continuous-k33-obstruction'
            assert 'def (challenge X Y) = ((k33EmbeddingC X Y) => 0)' in text
    subprocess.run([str(root/'definitions/build-jordan-challenge'), 'polygon-crossing-obstruction',
                    str(base), str(challenge)], check=True)
    r = subprocess.run([str(root/'prover/prove-topology'), str(challenge), str(proof)],
                       capture_output=True, text=True)
    assert r.returncode != 0 and 'not implemented' in r.stderr, r.stderr
    assert not proof.exists() or proof.stat().st_size == 0
print(f'K3,3 {a.package} package passes fresh/continuation/reuse; deferred crossing route stays unavailable')
