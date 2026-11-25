"""Checked initial-part recognition and rejection of unproved root claims."""
import copy
import importlib.util
import json
from pathlib import Path
import resource
import shutil
import subprocess
import tempfile
ROOT=Path(__file__).resolve().parents[1];BASE=ROOT/'build/four-color'
spec=importlib.util.spec_from_file_location('scope',ROOT/'prover/four-color/experiment/presentation-scope-input.py')
p=importlib.util.module_from_spec(spec);spec.loader.exec_module(p)
tup=p.tup;fields=p.f

def limits():
    resource.setrlimit(resource.RLIMIT_AS,(1536*1024**2,)*2)
    resource.setrlimit(resource.RLIMIT_FSIZE,(256*1024**2,)*2)
def run(argv,**kwargs):
    return subprocess.run(list(map(str,argv)),capture_output=True,timeout=30,preexec_fn=limits,**kwargs)
def initial(n):
    part=[p.p.g.lb.d.sector() for _ in range(n)]
    return tup(n,part,[],[],[],p.p.g.lb.box(part))

with tempfile.TemporaryDirectory(prefix='root-check-',dir=BASE) as tmp:
    d=Path(tmp);prefix=d/'certificate'
    p.write(d/'input',[initial(n) for n in range(5,12)])
    r=run([BASE/'presentation-certificate','--root-test','--raw',d/'input',prefix])
    assert r.returncode==0,r.stderr[-2000:]
    report=json.loads(prefix.with_suffix('.json').read_text())
    assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')]).stdout
    shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
    with prefix.with_suffix('.ump').open('rb') as f:
        r=run([BASE/'independent-check'],cwd=d,stdin=f)
        assert r.returncode==0 and b'challenge proven' in r.stdout,r.stderr[-1000:]
    # Matching shape is not evidence for a completed presentation.
    p.write(d/'input',[initial(5)])
    r=run([BASE/'presentation-certificate','--closed-root','--raw',d/'input',prefix])
    assert r.returncode and b'rejected' in r.stderr,r.stderr[-1000:]
    bad=[]
    def corrupt(label,fn):
        c=fields(copy.deepcopy(initial(5)));fn(c);bad.append((label,tup(*c)))
    corrupt('short hub',lambda c:c.__setitem__(0,4))
    corrupt('wrong part length',lambda c:c[1].pop())
    corrupt('stronger root base',lambda c:c[5].__setitem__(0,(5,6)))
    corrupt('unconstrained root base',lambda c:c[5].__setitem__(0,(0,0)))
    corrupt('restricted spoke',lambda c:c[1][0][1].__setitem__(0,(5,6)))
    corrupt('restricted hat',lambda c:c[1][0][1].__setitem__(1,(6,0)))
    corrupt('malformed sector fields',lambda c:c[1][0][1].append((5,0)))
    corrupt('malformed tag',lambda c:c[1].__setitem__(0,(4,c[1][0][1])))
    for label,c in bad:
        p.write(d/'input',[initial(5),c])
        r=run([BASE/'presentation-certificate','--root-test','--raw',d/'input',prefix])
        assert r.returncode and b'rejected' in r.stderr,(label,r.stderr[-1000:])
    print(f'Initial roots 5..11: {report["generated"]} calls, {report["exported"]} raw steps; both checkers. {len(bad)} malformed/restricted roots and an unproved full root rejected.')
