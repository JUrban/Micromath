"""Terminal charge bounds: exact coverage, negative bounds and integer rounding."""
import copy
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
ROOT=Path(__file__).resolve().parents[1];BASE=ROOT/'build/four-color'
spec=importlib.util.spec_from_file_location('hubcap_input',ROOT/'prover/four-color/experiment/hubcap-input.py')
source=importlib.util.module_from_spec(spec);spec.loader.exec_module(source)
def row(sites,w,b):return (sites,(w,(max(0,b),max(0,-b))))
def run(args,**kw):
    p=subprocess.run(list(map(str,args)),capture_output=True,timeout=30,**kw)
    assert p.returncode==0,(p.stdout[-2000:],p.stderr[-2000:])
    return p.stdout
with tempfile.TemporaryDirectory(prefix='hubcap-test-',dir=BASE) as tmp:
    d=Path(tmp);prefix=d/'certificate';inventory=None
    single={'hub':7,'rows':[row([i],2,10 if i==6 else 0) for i in range(7)]}
    odd={'hub':7,'rows':[row([i,(i+1)%7],1,3) for i in range(7)]}
    negative={'hub':5,'rows':[row([i],2,-2) for i in range(5)]}
    repeated={'hub':7,'rows':[row([i,i],1,3 if i<6 else 2) for i in range(7)]}
    noncanonical=copy.deepcopy(single);noncanonical['rows'][0]=([0],(2,(5,5)))
    mixed={'hub':7,'rows':source.weighted_rows([([4],-2),([5],-2),([0,2],7),([1,3],6),([1,6],6),([3,6],3)])}
    assert [w for _,(w,_) in mixed['rows']]==[2,2,2,1,1,1]
    for cases in [[single],[odd],[negative],[repeated],[noncanonical],[mixed],[single,odd,single,negative]]:
        source.write(d/'input',cases);run([BASE/'hubcap-certificate',d/'input',prefix])
        r=json.loads(prefix.with_suffix('.json').read_text());assert r['schema_count']==34 and r['cases']==len(cases)
        inv=prefix.with_suffix('.assumptions').read_bytes()
        assert b'checker-soundness' not in inv
        if inventory is None:inventory=inv
        assert inv==inventory
        assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')])
        shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
        with prefix.with_suffix('.ump').open('rb') as proof:assert b'challenge proven' in run([BASE/'independent-check'],stdin=proof,cwd=d)
    def reject(label,case):
        source.write(d/'input',[case]);p=subprocess.run([BASE/'hubcap-certificate',d/'input',prefix],capture_output=True,timeout=30)
        assert p.returncode and b'hubcap certificate rejected' in p.stderr,(label,p.stderr[-2000:])
    bad=copy.deepcopy(single);bad['rows'].pop();reject('uncovered position',bad)
    bad=copy.deepcopy(single);bad['rows'][0]=row([0],0,0);reject('zero weight',bad)
    bad=copy.deepcopy(single);bad['rows'][0]=row([0],3,0);reject('extra weight',bad)
    bad=copy.deepcopy(single);bad['rows'][0]=row([7],2,0);reject('out of range',bad)
    bad=copy.deepcopy(single);bad['rows'][0]=row([0,1,2],2,0);reject('three positions',bad)
    bad=copy.deepcopy(single);bad['rows'][0]=row([],2,0);reject('empty positions',bad)
    bad=copy.deepcopy(odd);bad['rows'][0]=row([0,1],1,4);reject('doubled budget 22',bad)
    bad=copy.deepcopy(single);bad['rows'][0]=row([1],2,0);reject('duplicate and missing position',bad)
    bad=copy.deepcopy(single);bad['rows'][0]=row([0],2,1);reject('strictly positive charge allowed',bad)
    # This proves an implication for arbitrary integer scores, not that such
    # strongly negative local bounds are realized by any particular graph.
    strong_negative={'hub':7,'rows':[row([i],2,-100) for i in range(7)]}
    source.write(d/'input',[strong_negative]);run([BASE/'hubcap-certificate',d/'input',prefix])
    # Tiny presentation exercises extraction, negative literals and one-based
    # reference indices. Malformed source must not be silently skipped.
    f=d/'example.v';f.write_text('Lemma test : excluded_arity 7.\nHubcap $[1]<=(-2) $[2,3]<=3 $.\n')
    parsed=source.extract(f);assert parsed[0]['rows']==[row([0],2,-2),row([1,2],2,3)]
    f.write_text('Lemma test : excluded_arity 7.\nHubcap $[1]<=oops $.\n')
    try:source.extract(f)
    except ValueError:pass
    else:raise AssertionError('accepted unrecognized source syntax')
print('Hubcaps: both checkers, fixed 34 schemas; odd doubled bound, negative bounds, repeated positions, duplicate cases; nine bad witnesses rejected')
