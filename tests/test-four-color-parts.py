"""Degree boxes: symbolic infinity, empty ranges, exact splits and rotations."""
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
ROOT=Path(__file__).resolve().parents[1];BASE=ROOT/'build/four-color'
spec=importlib.util.spec_from_file_location('parts_input',ROOT/'prover/four-color/experiment/parts-input.py')
s=importlib.util.module_from_spec(spec);spec.loader.exec_module(s)
def run(args,**kw):
    p=subprocess.run(list(map(str,args)),capture_output=True,timeout=30,**kw)
    assert p.returncode==0,(p.stdout[-2000:],p.stderr[-2000:])
    return p.stdout
with tempfile.TemporaryDirectory(prefix='parts-test-',dir=BASE) as tmp:
    d=Path(tmp);prefix=d/'certificate';inventory=None
    p=s.sector((6,7),(5,8),[(5,7)])+s.sector((7,8),(6,0),[(5,9),(7,0)])
    cases=s.reference_cases()
    fixture=d/'rules.v';fixture.write_text('Definition drule1 := Part $[6- 5] 6 $[* * 5] 7 $ 9+ $.\n')
    assert s.discharge_parts(fixture)==[('drule1',s.sector((6,7),(5,7),[(5,6)])+s.sector((7,8),(5,0),[(5,0),(5,6)])+s.sector((9,0)))]
    cases+=s.discharge_cases(fixture)
    for batch in [[s.rotate(p,5)],cases,[cases[0],cases[-1],cases[0]]]:
        s.write(d/'input',batch);run([BASE/'parts-certificate',d/'input',prefix])
        r=json.loads(prefix.with_suffix('.json').read_text());assert r['schema_count']==36 and r['cases']==len(batch),r
        inv=prefix.with_suffix('.assumptions').read_bytes()
        if inventory is None:inventory=inv
        assert inv==inventory
        assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')])
        shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
        with prefix.with_suffix('.ump').open('rb') as proof:assert b'challenge proven' in run([BASE/'independent-check'],stdin=proof,cwd=d)
    # Independently evaluate pointwise consumer formulas, instead of applying
    # the admitted universal checker-soundness schema. Includes high degrees
    # beyond every reference finite bound, and empty/short observation lists.
    samples=[]
    for c in cases:
        for degree in (0,5,6,7,8,9,10,20):
            samples.append((c,[degree]))
    # Also exercise full nonuniform vectors: singleton observations would
    # make many multi-sector implications vacuous. Three sectors distinguish
    # the direction of a rotation (two opposite sectors do not).
    p3=p+s.sector((8,9),(7,8),[(6,7),(5,6),(8,0)])
    for cut in (0,5,10,15):
        c=s.rotate(p3,cut)
        for degrees in ([a for a,_ in p3], [a for a,_ in p3[cut:]+p3[:cut]], []):
            samples.append((c,degrees))
    for c in cases:
        fields=[];rest=c
        while isinstance(rest,tuple):fields.append(rest[0]);rest=rest[1]
        for box in fields[1:4]:samples.append((c,[a for a,_ in box]))
    for offset in range(0,len(samples),3000):
        batch=samples[offset:offset+3000];s.write(d/'input',batch)
        run([BASE/'parts-certificate','--sample',d/'input',prefix])
        assert json.loads(prefix.with_suffix('.json').read_text())['schema_count']==35
        assert b'checker-soundness' not in prefix.with_suffix('.assumptions').read_bytes()
        assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')])
        shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
        with prefix.with_suffix('.ump').open('rb') as proof:assert b'challenge proven' in run([BASE/'independent-check'],stdin=proof,cwd=d)
    # False semantic contracts must also fail ground evaluation.
    false_samples=[
      (s.case(0,[(9,0)],[(9,10)]),[20]),
      (s.case(1,[(5,8)],[(7,0)]),[7]),
      (s.case(2,[(5,6)],[(7,0)],[(7,8)]),[7]),
      (s.case(3,[(5,9)],[(5,6)],[(7,9)],0,6),[6]),
      (s.case(4,[(5,6),(7,8),(9,10)],[(5,6),(7,8),(9,10)],cut=1),[5,7,9]),
    ]
    for sample in false_samples:
        s.write(d/'input',[sample]);r=subprocess.run([BASE/'parts-certificate','--sample',d/'input',prefix],capture_output=True,timeout=30)
        assert r.returncode and b'parts certificate rejected' in r.stderr,r.stderr[-2000:]
    bad=[
      ('infinity is not 9',s.case(0,[(9,0)],[(9,10)])),
      ('overlap at 7',s.case(1,[(5,8)],[(7,0)])),
      ('missing intersection tail',s.case(2,p,[],p[:-1])),
      ('unbounded meet lost',s.case(2,[(5,0)],[(7,0)],[(7,10)])),
      ('empty range treated as nonempty',s.case(2,[(5,6)],[(7,0)],[(7,8)])),
      ('unconstrained tail is not zero',s.case(2,[],[(7,0)],[(0,1)])),
      ('bad containment direction',s.case(0,[],[(7,0)])),
      ('index outside',s.case(1,[(5,6)],[(7,0)],index=1)),
      ('rotation cut outside',s.case(4,p,p,cut=len(p)+1)),
      ('rotation changed range',s.case(4,p,[s.ANY]+p[1:],cut=0)),
      ('unknown kind',s.case(5,p,p)),
    ]
    # Mutate the actual children: a gap, overlap, and changing an untouched cell.
    q=list(p);r=list(p);q[1]=s.meet(p[1],(0,6));r[1]=s.meet(p[1],(7,0))
    bad.append(('split gap',s.case(3,p,q,r,1,6)))
    q[1]=s.meet(p[1],(0,8));bad.append(('split overlap',s.case(3,p,q,r,1,6)))
    q[1]=s.meet(p[1],(0,7));q[0]=s.ANY
    bad.append(('split changed other cell',s.case(3,p,q,r,1,6)))
    for label,c in bad:
        s.write(d/'input',[c]);r=subprocess.run([BASE/'parts-certificate',d/'input',prefix],capture_output=True,timeout=30)
        assert r.returncode and b'parts certificate rejected' in r.stderr,(label,r.stderr[-2000:])
    # Reference sector fan count must agree with the exact spoke arity.
    try:s.sector((7,8),(5,0),[(5,0)])
    except ValueError:pass
    else:raise AssertionError('fan count mismatch accepted by extractor')
print(f'Parts: {len(cases)} algebra cases and duplicate reuse checked by both kernels; 36 fixed schemas; {len(samples)} pointwise samples; {len(bad)} mutations rejected')
