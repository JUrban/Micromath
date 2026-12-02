"""Concrete shape proofs under fixed global schemas; never host-check imports."""
import copy
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import sys

ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'build/four-color'
BINARY=Path(os.environ.get('UM4CT_TEST_BINARY', str(BASE/'structure-certificate')))
indexed='--indexed-orbits' in sys.argv
sparse='--sparse' in sys.argv or indexed
options=['--indexed-orbits'] if indexed else ['--sparse'] if sparse else ['--direct'] if '--direct' in sys.argv else []
spec=importlib.util.spec_from_file_location('structure_input',ROOT/'prover/four-color/experiment/structure-input.py')
source=importlib.util.module_from_spec(spec);spec.loader.exec_module(source)

def run(args,**kw):
    p=subprocess.run(list(map(str,args)),capture_output=True,timeout=30,**kw)
    assert p.returncode==0,(args,p.stdout.decode(),p.stderr.decode())
    return p.stdout

with tempfile.TemporaryDirectory(prefix='structure-replay-',dir=BASE) as tmp:
    d=Path(tmp);inventory=None;cases=[]
    for name in ['cf001','cf002','cf004','cf006','cf110','cf328']:
        words=(ROOT/f'prover/four-color/data/{name}.config').read_text().split()
        count=int(words[2]);indices=list(map(int,words[3:3+count]));program=words[3+count:-1]
        g=source.source.maps.configuration(program,indices,with_map=True)
        fields=source.witnesses(g)
        if sparse:fields=source.sparse_witnesses(fields)
        if indexed:fields=source.orbit_witnesses(fields)
        path=d/'input';source.write(path,fields)
        run([BINARY,path,d/'case']+options)
        assert b'challenge proven' in run([ROOT/'check-solution',d/'case.umd',d/'case.ump'])
        shutil.copyfile(d/'case.umd',d/'challenge.umd')
        assert b'challenge proven' in run([BASE/'independent-check'],input=(d/'case.ump').read_bytes(),cwd=d)
        new=(d/'case.assumptions').read_bytes()
        if inventory is None:inventory=new
        assert new==inventory  # Declared before reading input, same fixed schemas, including whole-list count and constructive lookup equations.
        assert len(new.splitlines())==json.loads((d/'case.json').read_text())['admissions']
        r=json.loads((d/'case.json').read_text())
        assert r['schema_count']==((63 if sparse else 60) + (90 if options else 0)),r
        if options:
            recipe=json.loads((d/'case.direct.json').read_text());assert recipe['runtime_unfolds']==0 and recipe['preparation']>0 and recipe['invariant_uses']>0
        cases.append((name,fields))
    if options:
        # Comparison switches change proof execution, not the challenge prefix.
        expected = (d/'case.umd').read_bytes()
        for flag in ('UM4CT_COUNT_MEMBERSHIP', 'UM4CT_SCAN_ORDERED'):
            env = os.environ.copy(); env[flag] = '1'
            run([BINARY, path, d/'count-baseline'] + options, env=env)
            assert (d/'count-baseline.umd').read_bytes() == expected
            assert b'challenge proven' in run([ROOT/'check-solution', d/'count-baseline.umd', d/'count-baseline.ump'])
            shutil.copyfile(d/'count-baseline.umd', d/'challenge.umd')
            assert b'challenge proven' in run([BASE/'independent-check'], input=(d/'count-baseline.ump').read_bytes(), cwd=d)
    # Bypass the untrusted proposer/audit. Rejection must occur during kernel replay.
    small=cases[0][1];triad=cases[2][1];rejected=[]
    def reject(label,edit,base=small,extra=()):
        fields=copy.deepcopy(base);edit(fields);source.write(d/'bad',fields)
        p=subprocess.run([BINARY,d/'bad',d/'bad-result']+options+list(extra),capture_output=True,timeout=30)
        assert p.returncode!=0,(label,p.stdout.decode())
        assert b'structural certificate rejected' in p.stderr,(label,p.stderr.decode())
        rejected.append(label)
    reject('edge permutation',lambda a:a[0].__setitem__(0,0))
    reject('wrong orbit orientation',lambda a:a[7][0].reverse())
    # Retain a valid local cycle, but disagree about its distinguished head.
    reject('inconsistent orbit head',lambda a:a[6].__setitem__(0,a[6][0][1:]+a[6][0][:1]),
           extra=('--with-encoding',) if indexed else ())
    reject('cyclic connectivity witness',lambda a:a[8].__setitem__(1,1))
    reject('false root rank',lambda a:a[9].__setitem__(0,1))
    reject('repeated ring face',lambda a:a[3].__setitem__(0,a[3][1]))
    reject('repeated complete ring',lambda a:(a.__setitem__(3,a[3]*2),a.__setitem__(16,a[16]*2)))
    reject('repeated complete contract',lambda a:(a.__setitem__(4,a[4]*2),a.__setitem__(5,a[5]*2),a.__setitem__(17,a[17]*2)))
    reject('ring vertex mismatch',lambda a:a[16].__setitem__(0,a[16][1]))
    reject('extra graph vertex',lambda a:a[15][0].append(len(a[14])))
    reject('missing graph edge',lambda a:a[15][0].pop())
    reject('contract graph mismatch',lambda a:a[17].__setitem__(0,(0,0)))
    reject('endpoint multiplicity',lambda a:a[5].__setitem__(0,a[5][1]))
    reject('boundary center',lambda a:a.__setitem__(11,a[3][0]))
    reject('four-edge triad',lambda a:a.__setitem__(12,(a[3][0],a[5][0])),triad)
    reject('missing four-edge triad',lambda a:a.__setitem__(12,(len(a[0]),0)),triad)
    if sparse:
        reject('short forward table',lambda a:a[18].pop())
        reject('short backward table',lambda a:a[19].pop())
        reject('short forward row',lambda a:a[18][0].pop())
        reject('dart out of range',lambda a:a[18][0].__setitem__(0,len(a[0])))
        reject('wrong dart endpoints',lambda a:a[18][0].__setitem__(0,a[0][a[18][0][0]]))
        reject('position out of range',lambda a:a[19].__setitem__(0,len(a[15][a[13][0]])))
        reject('wrong neighbor position',lambda a:a[19].__setitem__(0,(a[19][0]+1)%len(a[15][a[13][0]])))
        # Remove an edge AND its forward witness, repairing the reverse table
        # wherever possible. Only reverse incidence can reject the omission.
        def omit_edge(a):
            a[15][0].pop();a[18][0].pop()
            for d,e in enumerate(a[0]):
                row=a[15][a[13][d]];v=a[13][e]
                a[19][d]=row.index(v) if v in row else 0
        reject('omitted edge with consistent lengths',omit_edge)
        # Bounds must prevent default-zero lookup from faking an edge to zero.
        def fake_zero(a):
            u=next(u for u,row in enumerate(a[15]) if 0 not in row)
            a[15][u].append(0);a[18][u].append(len(a[0]))
        reject('fabricated zero endpoint',fake_zero)
        # Adjacency is set-valued: duplicate entries are harmless, not forbidden.
        duplicate=copy.deepcopy(small)
        duplicate[15][0].append(duplicate[15][0][0]);duplicate[18][0].append(duplicate[18][0][0])
        source.write(d/'duplicates',duplicate)
        run([BINARY,d/'duplicates',d/'dup']+options)
        assert b'challenge proven' in run([ROOT/'check-solution',d/'dup.umd',d/'dup.ump'])
        shutil.copyfile(d/'dup.umd',d/'challenge.umd')
        assert b'challenge proven' in run([BASE/'independent-check'],input=(d/'dup.ump').read_bytes(),cwd=d)
        shutil.copyfile(d/'case.umd',d/'challenge.umd')
    if indexed:
        reject('short node positions',lambda a:a[20].pop())
        reject('short face positions',lambda a:a[21].pop())
        reject('node position bound',lambda a:a[20].__setitem__(0,len(a[6][0])))
        reject('face position bound',lambda a:a[21].__setitem__(0,len(a[7][0])))
        reject('wrong node position',lambda a:a[20].__setitem__(0,(a[20][0]+1)%len(a[6][0])))
        reject('wrong face position',lambda a:a[21].__setitem__(0,(a[21][0]+1)%len(a[7][0])))
        reject('non-injective positions',lambda a:a.__setitem__(20,[0]*len(a[20])))
        # A repeated cycle traverses the same permutation, but cannot have a
        # single inverse position advancing modulo the doubled length.
        def repeated_cycle(a):
            darts=a[6][0][:]
            for d in darts:a[6][d]=a[6][d]*2
        reject('repeated whole orbit',repeated_cycle)
        def repeated_interior_face(a):
            band={a[13][d] for d in a[3]}
            cycle=next(c[:] for d,c in enumerate(a[7]) if a[13][d] not in band)
            for d in cycle:a[7][d]=cycle*2
        reject('interior face wraparound',repeated_interior_face)
        def inconsistent_cycle(a):
            c=next(c[:] for c in a[7] if len(c)>=4);head=c[0]
            c[1],c[2]=c[2],c[1];a[7][head]=c
        # Use general list-equality replay to exhibit falsity, rather than
        # relying on the small structure-only evaluator rejecting an unknown pair.
        reject('inconsistent successor orbit',inconsistent_cycle,extra=('--with-encoding',))
    # A certificate corruption must be rejected by both independent replay paths.
    proof=bytearray((d/'case.ump').read_bytes());proof[len(proof)//2]^=128
    (d/'corrupt.ump').write_bytes(proof)
    p=subprocess.run([ROOT/'check-solution',d/'case.umd',d/'corrupt.ump'],capture_output=True,timeout=30)
    assert b'challenge proven' not in p.stdout
    p=subprocess.run([BASE/'independent-check'],input=proof,cwd=d,capture_output=True,timeout=30)
    assert b'challenge proven' not in p.stdout
if indexed:
    # Bounded model check of the *admitted interface's* local orbit argument.
    # This is a regression, not evidence used by any Micromath certificate.
    from itertools import product
    cycles=[c for n in range(1,4) for c in product(range(3),repeat=n)]
    examined=accepted=0
    for perm in product(range(2),repeat=2):
        for table in product(cycles,repeat=2):
            for positions in product(range(4),repeat=2):
                examined+=1
                good=all(positions[d]<len(table[d]) and
                         table[d][positions[d]]==d and
                         table[perm[d]]==table[d] and
                         positions[perm[d]]==(positions[d]+1)%len(table[d])
                         for d in range(2))
                if not good:continue
                accepted+=1
                for d,c in enumerate(table):
                    assert d in c and len(set(c))==len(c)
                    assert all(v<2 and perm[v]==c[(i+1)%len(c)] for i,v in enumerate(c))
                    assert table[perm[d]][0]==c[0]
    assert accepted>0
    print(f'Orbit interface finite-model regression: {examined} candidates, {accepted} accepted partitions')
print(('Indexed orbits: ' if indexed else 'Sparse recipes: ' if sparse else 'Direct recipes: ' if options else '')+'Structural replay: six shapes, both checkers, fixed admission inventory; '
      f'{len(rejected)} malformed witnesses rejected without host audit; corrupted proof rejected')
