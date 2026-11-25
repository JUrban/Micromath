"""Quiz coverage must be checked against the graph, not a catalog label."""
import copy
import importlib.util
import json
from pathlib import Path
import resource
import shutil
import subprocess
import tempfile
import sys

ROOT=Path(__file__).resolve().parents[1];BASE=ROOT/'build/four-color'
direct='--legacy' not in sys.argv
options=['--direct'] if direct else ['--legacy']
tool=[BASE/'quiz-certificate']+options
spec=importlib.util.spec_from_file_location('q',ROOT/'prover/four-color/experiment/quiz-input.py');q=importlib.util.module_from_spec(spec);spec.loader.exec_module(q)
def fields(x):
    out=[]
    while isinstance(x,tuple):out.append(x[0]);x=x[1]
    assert x==0
    return out
def limit():
    resource.setrlimit(resource.RLIMIT_AS,(1536*1024**2,)*2)
    resource.setrlimit(resource.RLIMIT_FSIZE,(1024**3,)*2)
def run(args,**kw):
    r=subprocess.run(list(map(str,args)),capture_output=True,timeout=30,preexec_fn=limit,**kw)
    assert r.returncode==0,(r.stdout[-1500:],r.stderr[-1500:]);return r.stdout
cases=[]
for name in ('cf001','cf003','cf004','cf006'):
    words=(ROOT/f'prover/four-color/data/{name}.config').read_text().split();n=int(words[2])
    c,info=q.prepare(words[3+n:-1],list(map(int,words[3:3+n])));cases.append(c)
assert set.union(*(set(fields(r)[0] for r in fields(c)[1]) for c in cases))==set(range(7))
# Independently replay rotated triangles, including both skew constructors.
for c in cases[:]:cases.extend(q.rotated_quizzes(c))
with tempfile.TemporaryDirectory(prefix='quiz-test-',dir=BASE) as tmp:
    d=Path(tmp);prefix=d/'case';inventory=None
    for c in cases:
        q.write(d/'input',[c]);run(tool+[d/'input',prefix])
        r=json.loads(prefix.with_suffix('.json').read_text());assert r['schema_count']==(77 if direct else 63)
        inv=prefix.with_suffix('.assumptions').read_bytes();assert b'checker-soundness' not in inv
        if inventory is None:inventory=inv
        assert inventory==inv
        assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')])
        shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
        with prefix.with_suffix('.ump').open('rb') as f:assert b'challenge proven' in run([BASE/'independent-check'],stdin=f,cwd=d)
    if direct:
        # Different postorder schedules describe the same quiz on the same map.
        # Only the structural proof is shared; each local traversal is checked.
        original=cases[0];c=fields(original);rows=[fields(r) for r in c[1]]
        def children(r):return ([r[2]] if r[0] in (2,4,5) else [])+([r[3]] if r[0] in (3,4,6) else [])
        done=set();order=[]
        while len(order)<len(rows):
            j=max(j for j,r in enumerate(rows) if j not in done and all(x in done for x in children(r)))
            order.append(j);done.add(j)
        renumber={old:new for new,old in enumerate(order)};changed=[]
        for j in order:
            r=rows[j][:]
            if r[0] in (2,4,5):r[2]=renumber[r[2]]
            if r[0] in (3,4,6):r[3]=renumber[r[3]]
            changed.append(q.tup(*r))
        variant=q.tup(c[0],changed,renumber[c[2]],renumber[c[3]])
        assert variant!=original
        q.write(d/'input',[original,variant,original]);run(tool+[d/'input',prefix])
        counts=json.loads(prefix.with_suffix('.sources.json').read_text())
        assert counts['source_checks']==1 and counts['source_reuses']==1,counts
        assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')])
        shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
        with prefix.with_suffix('.ump').open('rb') as proof:assert b'challenge proven' in run([BASE/'independent-check'],stdin=proof,cwd=d)
        bad_data=fields(copy.deepcopy(c[0]));bad_data[0][0]=0
        wrong=fields(variant);wrong[0]=q.tup(*bad_data)
        q.write(d/'input',[original,q.tup(*wrong)])
        failed=subprocess.run(tool+[d/'input',prefix],capture_output=True,timeout=30,preexec_fn=limit)
        assert failed.returncode and b'quiz certificate rejected' in failed.stderr
    bad=[]
    def corrupt(label,edit,base=0):
        c=fields(copy.deepcopy(cases[base]));rows=[fields(r) for r in c[1]]
        edit(c,rows);c[1]=[q.tup(*r) for r in rows];bad.append((label,q.tup(*c)))
    corrupt('rotated root detached from source',lambda c,r:r[c[2]].__setitem__(4,(r[c[2]][4]+1)%len(fields(c[0])[0])),4)
    corrupt('wrong arity',lambda c,r:r[c[2]].__setitem__(1,6))
    corrupt('wrong move',lambda c,r:r[c[2]].__setitem__(5,1))
    corrupt('cycle',lambda c,r:r[c[2]].__setitem__(3,c[2]))
    corrupt('future child',lambda c,r:r[c[2]].__setitem__(3,len(r)))
    corrupt('root used twice',lambda c,r:c.__setitem__(3,c[2]))
    corrupt('out of bounds root',lambda c,r:c.__setitem__(3,len(r)))
    corrupt('roots must be R',lambda c,r:r[c[2]].__setitem__(0,2))
    corrupt('unknown constructor',lambda c,r:r[0].__setitem__(0,7))
    corrupt('out of map',lambda c,r:r[0].__setitem__(4,1000))
    corrupt('unreachable question',lambda c,r:r.append([1,5,0,0,0,0]))
    corrupt('unreachable empty leaf',lambda c,r:r.append([0,0,0,0,0,0]))
    corrupt('missing face',lambda c,r:next(x for x in r if x[0]==1).__setitem__(0,0))
    corrupt('shared LR child',lambda c,r:next(x for x in r if x[0]==4).__setitem__(2,next(x for x in r if x[0]==4)[3]),1)
    corrupt('wrong LL direction',lambda c,r:next(x for x in r if x[0]==5).__setitem__(0,6),3)
    corrupt('wrong RR direction',lambda c,r:next(x for x in r if x[0]==6).__setitem__(0,5),1)
    def bad_structure(c,rows):
        fs=fields(c[0]);fs[0][0]=0;c[0]=q.tup(*fs)
    corrupt('corrupt structural map',bad_structure)
    for label,c in bad:
        q.write(d/'input',[c]);p=subprocess.run(tool+[d/'input',prefix],capture_output=True,timeout=30,preexec_fn=limit)
        assert p.returncode and b'quiz certificate rejected' in p.stderr,(label,p.stderr[-1500:])
print(('Direct: ' if direct else '')+f'Quiz replay: {len(cases)} quizzes, all seven constructors, both checkers; {len(bad)} mutations rejected; fixed input-independent schemas (direct mode includes source soundness)')
