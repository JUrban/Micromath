"""Uniform extension specialization: graph shapes, reuse and admission control."""
from pathlib import Path
import gzip
import json
import itertools
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'build/four-color'
DRIVER = ROOT / 'prover/four-color/experiment/diagram-replay.py'


def replay(output, *args):
    p = subprocess.run([sys.executable, str(DRIVER), '--families', '--output',
                        str(output), *map(str, args)], cwd=ROOT,
                       capture_output=True, timeout=90)
    log=output/'export.log'
    assert p.returncode == 0, (p.stdout.decode(), p.stderr.decode(),
                               log.read_text()[-6000:] if log.exists() else '')
    r = json.loads((output / 'summary.json').read_text())
    assert r['kernel_check']['exit'] == r['independent_check']['exit'] == 0
    inventory = gzip.decompress((output / 'assumptions.txt.gz').read_bytes())
    return r, inventory


with tempfile.TemporaryDirectory(prefix='extension-', dir=BASE) as tmp:
    d = Path(tmp)
    witness = d / 'seeds.witness'
    witness.write_text('UMFLIP1 4 4\n' + ''.join(
        f'{w} 0 1 0 0 0\n' for w in ('0101', '0102', '0121', '0123')))
    unused_lrat=d/'unused.lrat';unused_lrat.write_text('')
    # The descriptor has an implicit cycle, not an arbitrary boundary graph.
    # Reject unsupported shapes before any experimental proof is generated.
    for name, es in [('chord', [(0,1),(1,2),(2,3),(0,3),(0,2)]),
                     ('missing-cycle-edge', [(0,1),(1,2),(2,3)])]:
        bundle=d/(name+'.bundle')
        bundle.write_text(f'UMDIAGRAM1 4 4 {len(es)} 0 0 0\n0 1 2 3\n'+
                          ''.join(f'{a} {b}\n' for a,b in es))
        rejected=subprocess.run([BASE/'flip-certificate',witness,d/name,
            '--edge-traces','--diagram',bundle,'--lrat',unused_lrat],capture_output=True,timeout=10)
        assert rejected.returncode != 0 and b'exactly the boundary cycle' in rejected.stderr, rejected.stderr.decode()
    short=d/'short.witness';short.write_text('UMFLIP1 2 1\n01 0 1 0 0 0\n')
    bundle=d/'short.bundle';bundle.write_text('UMDIAGRAM1 2 2 1 0 0 0\n0 1\n0 1\n')
    rejected=subprocess.run([BASE/'flip-certificate',short,d/'short',
        '--edge-traces','--diagram',bundle,'--lrat',unused_lrat],capture_output=True,timeout=10)
    assert rejected.returncode != 0 and b'at least three vertices' in rejected.stderr, rejected.stderr.decode()
    edges = [[0,1], [1,2], [2,3], [0,3], [4,5], [0,4], [1,4], [2,5], [3,5]]
    cases = [('wheel', ['--wheel'])]
    # The extra isolated interior vertex makes six bits: projections traverse
    # an uneven balanced tuple. Rotated ring labels and an empty neighbor group
    # also exercise the full descriptor, rather than a dense-adjacency shortcut.
    for name, nv, ring, es in (
            ('two-interior', 6, [0,1,2,3], edges),
            ('uneven-empty', 7, [2,3,0,1], edges[:-1])):
        graph = d / (name + '.json')
        graph.write_text(json.dumps({'graph': {'vertices': nv, 'ring': ring,
                         'edges': es, 'contract': [[4,5]]}}))
        cases.append((name, ['--graph', graph, '--witness', witness, '--no-trim']))
    graph=d/'pentagon.json';graph.write_text(json.dumps({'graph':{'vertices':7,'ring':[0,1,2,3,4],
        'edges':[[0,1],[1,2],[2,3],[3,4],[0,4],[5,6],[0,5],[1,5],[2,6],[3,6]],'contract':[[5,6]]}}))
    words=[]
    for w in itertools.product(range(4),repeat=5):
        if any(w[i]==w[(i+1)%5] for i in range(5)):continue
        mapping={};norm=[]
        for c in w:norm.append(mapping.setdefault(c,len(mapping)))
        if tuple(norm)==w:words.append(''.join(map(str,w)))
    five=d/'five.witness';five.write_text(f'UMFLIP1 5 {len(words)}\n'+''.join(f'{w} 0 1 0 0 0\n' for w in words))
    cases.append(('pentagon',['--graph',graph,'--witness',five,'--no-trim']))
    fingerprints=set()
    for name, args in cases:
        reports = []
        for admitted in (False, True):
            r, inventory = replay(d / (name + str(admitted)), *args,
                                  *(['--admitted-extension'] if admitted else []))
            reports.append(r)
            info = r['diagram']
            assert info['compiled_extension'] != admitted
            assert bool(info['extension_calls']) != admitted
            assert info['extension_repeat_calls'] == 0
            assert info['family_proofs'] > 0
            lines = inventory.splitlines()
            if not admitted:
                assert r['assumptions'] == r['global_admission_audit'] == 0
                fingerprints.add(r['global_admission_fingerprint'])
                assert b'AUDIT global-only' not in inventory
                for label in (b'binary mask ', b'list normalization ', b'code head ',
                              b'code tail ', b'code append ', b'mask ports ', b'move predecessors '):
                    assert not any(line.startswith(label) for line in lines), label
                assert r['sufficient']['constructor_preparation'] > 0
                assert b'good boundary annihilates' not in inventory
                assert info['compiled_observations']
                assert info['observation_compile_repeat'] == 0
                soundness = info['witness_compilation']
                assert soundness['semantic_preparation_calls'] > 0
                assert 0 < soundness['semantic_interface_calls'] <= 32
                assert inventory.count(b'observation exclusion for nonempty diagram boundary (global)') == 0
                assert b'observation exclusion for arbitrary diagram seeds and boundary' not in inventory
            assert sum(line.startswith(b'extension ') and b'(global)' in line
                       for line in lines) == 0
            assert (b'fixed-graph extension for arbitrary interior bit tuple'
                    in inventory) == admitted
        a, b = reports
        assert a['assumptions'] - b['assumptions'] == -1
        print(name, 'compiler calls=', a['diagram']['extension_calls'],
              'exported overhead=', a['exported'] - b['exported'],
              'byte overhead=', a['certificate_bytes'] - b['certificate_bytes'])
    assert len(fingerprints)==1, fingerprints
    print("Global admission fingerprint:", next(iter(fingerprints)))
    # Legacy count admission controls still need the definitions for the
    # descriptor, even though their coloring lists use the older experiment.
    r, _ = replay(d / 'legacy-counts', '--wheel', '--admitted-counts')
    assert r['diagram']['extension_calls'] > 0
print('Uniform extension: exact compiled endpoints, graph shapes, zero-call reuse, '
      'fixed schema count, comparison controls and both checkers passed')
