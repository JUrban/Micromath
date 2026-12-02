"""Checked Catalan covers and generated seed interfaces, including rejection cases."""
from pathlib import Path
import gzip
import json
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT/'build/four-color'


def run(*args, cwd=ROOT, data=None, success=True):
    p = subprocess.run(list(map(str,args)),cwd=cwd,input=data,capture_output=True,timeout=60)
    assert (p.returncode == 0) == success, (args,p.stdout.decode(),p.stderr.decode())
    return p.stdout+p.stderr


with tempfile.TemporaryDirectory(prefix='matching-covers-',dir=BASE) as temp:
    d=Path(temp)
    base=d/'base.umd'
    run(ROOT/'build-axioms','--fragment','finitary',base)
    axioms=lambda f: {line for line in run(ROOT/'print-dump','--named',f).splitlines() if line.startswith(b'axiom ')}
    expected=axioms(base)
    for pairs in (1,3,7):
        prefix=d/'challenge'
        output=run(BASE/'check-covers',pairs,base,prefix).decode()
        fields=dict(re.findall(r'(\w+)=([\d.]+)',output))
        assert int(fields['repeated_calls']) == 0
        assert axioms(prefix.with_suffix('.umd')) == expected
        assert b'challenge proven' in run(ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump'))
        assert b'challenge proven' in run(BASE/'independent-check',cwd=d,data=prefix.with_suffix('.ump').read_bytes())
        print(output.strip(), 'bytes=',prefix.with_suffix('.ump').stat().st_size)
    # {0,1} alone misses the matching (0,3),(1,2). This bypasses the old
    # host validate_cover: the new proof provider must reject the obligation.
    bad=d/'bad'
    output=run(BASE/'check-covers','bad',base,bad,success=False)
    assert b'incomplete matching cover' in output
    assert b'challenge proven' not in run(ROOT/'check-solution',bad.with_suffix('.umd'),bad.with_suffix('.ump'),success=False)
    (d/'challenge.umd').write_bytes(bad.with_suffix('.umd').read_bytes())
    assert b'challenge proven' not in run(BASE/'independent-check',cwd=d,data=bad.with_suffix('.ump').read_bytes(),success=False)
    for mode in ('compiled','admitted-rules','admitted-covers'):
        admitted=mode=='admitted-covers'
        output=d/mode
        run(sys.executable,ROOT/'prover/four-color/experiment/diagram-replay.py','--wheel','--output',output,*(['--'+mode] if mode!='compiled' else []))
        r=json.loads((output/'summary.json').read_text())
        assert r['kernel_check']['exit'] == r['independent_check']['exit'] == 0
        assert r['proved_covers'] != admitted
        assert bool(r['cover_steps']) != admitted
        assert r['cover_repeat_steps'] == 0
        assert r['cover_steps'] == sum(r[k] for k in ('cover_library_steps','cover_normalize_steps','cover_closure_steps','cover_discharge_steps','cover_repeat_steps'))
        parts=('count_library_steps','count_schema_steps','flip_library_steps','flip_table_steps','flip_schema_steps','flip_repeat_steps','compatibility_steps','native_steps','cover_steps','seed_steps','count_steps','flip_steps','transport_steps','join_steps','close_steps','final_steps')
        assert sum(r[k] for k in parts) == r['generated']
        inventory=gzip.decompress((output/'assumptions.txt.gz').read_bytes())
        assert r['compiled_rules'] == (mode=='compiled')
        assert r['sufficient_repeat_steps']==0
        assert (b'sufficient-flips conditional on checked Catalan cover' in inventory) == (mode=='admitted-rules')
        if mode=='compiled':
            assert b'sufficient flips (global direction schema)' not in inventory
            assert b'flip program empty mask (global)' not in inventory
            assert b'flip program mask bit (global)' not in inventory
            assert b'move predecessors ' not in inventory
            assert b'move coverage ' not in inventory
            assert b'pointwise matching coverage interpretation' not in inventory
            assert b'matching partners exhausted' not in inventory
            assert b'matching factor empty' not in inventory
            assert b'matching last partner' not in inventory
            assert b'matching next odd partner' not in inventory
            assert not any(b'(global' in line and not line.startswith((b'extension ',b'observation '))
                           for line in inventory.splitlines())
            assert r['sufficient']['instances']==r['cover_schemas']
            assert r['sufficient_steps']>0
        for line in inventory.splitlines():
            if line.startswith(b'sufficient-flips conditional'):
                # Q = good && Q, Q = coverage && premises. Coverage is a
                # hypothesis, never a conclusion asserted from the premises.
                fields=line.split()[-5:]
                assert fields[0] == fields[3]
    # Remove one necessary move from the wheel. Range/parity and predecessor
    # checks still pass, so this reaches the new uniform rule's cover compiler.
    missing=d/'missing-move.witness'
    missing.write_text('UMFLIP1 4 3\n0102 0 0 0 0 0\n0121 0 0 0 0 0\n'
                       '0123 1 1 2 2 1\n3 108 0121\n')
    prefix=d/'missing-move'
    output=run(BASE/'flip-certificate',missing,prefix,'--edge-traces',
               '--tail-sharing',success=False)
    assert b'incomplete matching cover' in output
    inventory=prefix.with_suffix('.assumptions').read_text()
    assert inventory.count('sufficient flips (global direction schema)')==3
    assert 'sufficient-flips conditional' not in inventory
    # Reordering/complementing move descriptions is only an untrusted witness
    # normalization. Both encodings must yield the same checked certificate.
    certificates=[]
    moves=[(3,108,'0121'),(6,180,'0102')]
    for variant in range(2):
        rows=[]
        for mask,palette,target in (moves if not variant else reversed(moves)):
            if variant:
                palette=sum(((palette>>(2*(c^2 if c and c!=2 else c)))&3)<<(2*c) for c in range(4))
                mask^=15
            rows.append(f'{mask} {palette} {target}\n')
        witness=d/f'ordered-{variant}.witness';prefix=d/f'ordered-{variant}'
        witness.write_text('UMFLIP1 4 3\n0102 0 0 0 0 0\n0121 0 0 0 0 0\n0123 1 1 2 2 2\n'+''.join(rows))
        run(BASE/'flip-certificate',witness,prefix,'--edge-traces','--tail-sharing')
        assert b'challenge proven' in run(ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump'))
        (d/'challenge.umd').write_bytes(prefix.with_suffix('.umd').read_bytes())
        assert b'challenge proven' in run(BASE/'independent-check',cwd=d,data=prefix.with_suffix('.ump').read_bytes())
        certificates.append(prefix.with_suffix('.ump').read_bytes())
    assert certificates[0]==certificates[1]
    # A two-interior graph needs more than one seed family: exercise the
    # shared disjunction tree, not only the wheel's single seed leaf.
    graph={'vertices':6,'ring':[0,1,2,3],
           'edges':[[0,1],[1,2],[2,3],[0,3],[4,5],[0,4],[1,4],[2,5],[3,5]],
           'contract':[[4,5]]}
    (d/'graph.json').write_text(json.dumps({'graph':graph}))
    (d/'seeds.witness').write_text('UMFLIP1 4 4\n'+''.join(
        f'{w} 0 1 0 0 0\n' for w in ('0101','0102','0121','0123')))
    controls=[]
    for admitted in (False,True):
        output=d/('seed-control' if admitted else 'seed-derived')
        run(sys.executable,ROOT/'prover/four-color/experiment/diagram-replay.py',
            '--graph',d/'graph.json','--witness',d/'seeds.witness','--no-trim','--admitted-observations',
            '--output',output,*(['--admitted-seeds'] if admitted else []))
        r=json.loads((output/'summary.json').read_text());controls.append(r)
        info=r['diagram'];assert info['used_seed_families']>1
        assert info['seed_interface_repeat_calls']==0
        assert bool(info['seed_interface_calls']) != admitted
        assert r['kernel_check']['exit']==r['independent_check']['exit']==0
        inventory=gzip.decompress((output/'assumptions.txt.gz').read_bytes())
        count=inventory.count(b'fixed-graph extension interface:')
        assert count==(info['used_seed_families'] if admitted else 0)
    assert controls[1]['assumptions']-controls[0]['assumptions']==controls[0]['diagram']['used_seed_families']
    # Good is now defined, so the legacy clause-input template must keep it
    # folded and consume the supplied goodness fact rather than unfold it.
    alternate=d/'seed-alternate'
    run('env','MICROMATH_DIAGRAM_SEEDS=0',sys.executable,
        ROOT/'prover/four-color/experiment/diagram-replay.py','--wheel',
        '--raw','--clause-inputs','--no-trim','--output',alternate)
    r=json.loads((alternate/'summary.json').read_text())
    assert r['kernel_check']['exit']==r['independent_check']['exit']==0
    # Corrupt the interior witness in the bundle itself, bypassing the Python
    # witness audit. Its boundary masks still accept 0101, but the edge 4--5
    # is monochromatic. Kernel evaluation of the retained check rejects it.
    bundle=d/'bad-seed.bundle'
    bundle.write_text('UMDIAGRAM1 6 4 9 1 1 1\n0 1 2 3\n'+
        ''.join(f'{a} {b}\n' for a,b in graph['edges'])+'4 5\n2 2\n0101\n')
    (d/'bad-seed.witness').write_text('UMFLIP1 4 1\n0101 0 1 0 0 0\n')
    (d/'empty.lrat').write_text('')
    output=run(BASE/'flip-certificate',d/'bad-seed.witness',d/'bad-seed',
               '--edge-traces','--tail-sharing','--diagram',bundle,
               '--lrat',d/'empty.lrat',success=False)
    assert b'kernel-checked seed witness and compatibility' in output
    # Also reject it through the shared semantic witness compiler, including
    # the saturated Boolean-value cache path (the old bundle skips that API).
    native=d/'bad-native.bundle'
    native.write_text(bundle.read_text().replace('UMDIAGRAM1','UMDIAGRAM5')+'0\n0\n')
    for limit in ('32768','1'):
        output=run('env','UM4CT_WITNESS_VALUE_CACHE='+limit,BASE/'flip-certificate',
                   d/'bad-seed.witness',d/('bad-native-'+limit),
                   '--edge-traces','--tail-sharing','--diagram',native,
                   '--lrat',d/'empty.lrat',success=False)
        assert b'kernel-checked seed witness and compatibility' in output
print('Matching covers: ordinary Catalan/restriction/union equations, universal closure, mask/complement/order sharing, zero-call reuse, unchanged axioms, missing-mask rejection and both integrated checkers; shared seed inclusion and corrupted-interior rejection passed')
