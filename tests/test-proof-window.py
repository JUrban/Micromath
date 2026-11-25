"""Slot-version slicing across window boundaries, checked by both kernels."""
import importlib.util
import os
import random
from pathlib import Path
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parents[1]
# Reuse the encoding fixtures without executing the full-export regression.
source=(ROOT/'tests/test-proof-export.py').read_text().split('with tempfile.TemporaryDirectory')[0]
codec={};exec(compile(source,'test-proof-export-codec','exec'),codec)
op,stream,snapshot,instructions=[codec[n] for n in ('op','stream','snapshot','instructions')]
positive=[op(5,2,2),op(5,1,3),op(3,2,1,4),op(7,1,2,3,4,5)]
finish=[op(3,0,1,7),op(4,0,1,8),op(5,2,9),op(6,5,7,8,9,5)]
cases=[positive,
       positive[:-1]+[op(7,1,2,3,4,1)], # source overwritten by result
       [op(1,5),op(2,6,2,0,1,20),op(5,99,20)]+positive+finish,
       positive+[op(5,99,5)]+positive+finish,
       positive+[op(1,5),op(1,6)], # final window can contain only allocations
       [op(2,5,0,2,1,20),*positive[:-1],op(7,20,2,3,4,21),
        op(7,1,2,3,20,22),op(3,0,1,7),op(4,0,1,8),op(6,22,7,8,21,5)]]
# Aliases must outlive dictionary eviction, source overwrites, and final
# allocation-only windows. Read an untouched source to exercise the zero body.
cases += [positive+positive+[op(1,5),op(1,6)],
          positive+[op(5,i,20) for i in range(30,80)]+finish,
          [op(5,0,40),op(6,9000,40,40,40,20)]+positive]
# Valid randomized derivations, including in-place copies. No host assertion
# is proof evidence: both kernels replay the entire resulting certificate.
rng=random.Random(9841);body={1:(4,0,2,1)};random_steps=[];symbol=4
for i in range(180):
    dest=rng.randrange(20,36);kind=rng.randrange(4)
    if kind==0:
        x=rng.randrange(symbol+1);random_steps.append(op(5,x,dest));body[dest]=(x,x,0,1)
    elif kind==1:
        x,y=rng.randrange(symbol+1),rng.randrange(symbol+1)
        random_steps.append(op(3,x,y,dest));body[dest]=(x,0,x,y)
    elif kind==2:
        f,x,y=[rng.randrange(symbol+1) for _ in range(3)];symbol+=1
        random_steps.append(op(2,symbol,f,x,y,dest));body[dest]=(symbol,f,x,y)
    else:
        src=rng.choice(list(body));h=body[src]
        random_steps += [op(5,h[2],40),op(5,h[3],41),op(5,h[0],42),op(6,src,40,41,42,dest)]
        body[dest]=h
cases.append(random_steps+positive)
checks=0;saved=False;sharing_saved=False
with tempfile.TemporaryDirectory(prefix='proof-window-',dir=ROOT/'build') as tmp:
    d=Path(tmp);dump=d/'challenge.umd';dump.write_bytes(snapshot())
    raw=d/'raw.ump';out=d/'out.ump'
    for case in cases:
        raw.write_bytes(stream(*case))
        baseline={}
        for capacity, facts in ((c,f) for c in (1,2,3,4,7,16,64) for f in (0,1,7,256)):
            env=dict(os.environ,MICROMATH_PROOF_WINDOW_STEPS=str(capacity),MICROMATH_PROOF_WINDOW_FACTS=str(facts))
            r=subprocess.run([ROOT/'build/tests/optimize-proof',dump,raw,out],env=env,capture_output=True,timeout=10)
            assert r.returncode==0,r.stderr
            # Sharing may need four final copy steps after an allocation-only
            # window, and one derivation of an untouched zero-body source.
            emitted=instructions(out.read_bytes());assert len(emitted)<=len(case)+(5 if facts else 0)
            if facts:sharing_saved|=len(emitted)<baseline[capacity]
            else:baseline[capacity]=len(emitted)
            saved|=len(emitted)<len(case)
            for proof in (raw,out):
                r=subprocess.run([ROOT/'check-solution',dump,proof],capture_output=True,timeout=10)
                assert r.returncode==0 and b'challenge proven' in r.stdout,(case,capacity,r.stderr,r.stdout)
                with proof.open('rb') as f:
                    r=subprocess.run([ROOT/'build/four-color/independent-check'],stdin=f,cwd=d,capture_output=True,timeout=10)
                assert r.returncode==0 and b'challenge proven' in r.stdout,(case,capacity,r.stderr)
            checks+=1
    # A cached final fact must not leave the preceding successful challenge
    # as the apparent conclusion, including after allocation-only windows.
    for tail in ([op(5,2,20)],[op(5,2,20),op(1,5),op(1,6)]):
        raw.write_bytes(stream(*(positive+tail)))
        for capacity in (1,2,4,16):
            r=subprocess.run([ROOT/'build/tests/optimize-proof',dump,raw,out],
                             env=dict(os.environ,MICROMATH_PROOF_WINDOW_STEPS=str(capacity),MICROMATH_PROOF_WINDOW_FACTS='256'),capture_output=True,timeout=10)
            assert r.returncode==0,r.stderr
            r=subprocess.run([ROOT/'check-solution',dump,out],capture_output=True,timeout=10)
            assert r.returncode!=0 and b'invalid solution' in r.stdout,(r.stdout,r.stderr)
            with out.open('rb') as f:
                r=subprocess.run([ROOT/'build/four-color/independent-check'],stdin=f,cwd=d,capture_output=True,timeout=10)
            assert r.returncode!=0 and b'solution incomplete' in r.stderr,(r.stdout,r.stderr)
            checks+=1
    for value in ('0','-1','bad','18446744073709551616'):
        r=subprocess.run([ROOT/'build/tests/optimize-proof',dump,raw,out],
                         env=dict(os.environ,MICROMATH_PROOF_WINDOW_STEPS=value),capture_output=True,timeout=10)
        assert r.returncode!=0
    for value in ('-1','bad','18446744073709551616'):
        r=subprocess.run([ROOT/'build/tests/optimize-proof',dump,raw,out],
                         env=dict(os.environ,MICROMATH_PROOF_WINDOW_STEPS='8',MICROMATH_PROOF_WINDOW_FACTS=value),capture_output=True,timeout=10)
        assert r.returncode!=0
assert saved and sharing_saved
print(f'Window export: {checks} boundary/overwrite/definition cases, both checkers; invalid capacities rejected')
