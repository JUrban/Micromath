"""Exact complementary coverage, postorder edges and checked terminals."""
import sys
LEGACY="--legacy" in sys.argv
BACKEND=["--legacy"] if LEGACY else ["--direct"]
import copy
import importlib.util
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import tempfile
ROOT=Path(__file__).resolve().parents[1];BASE=ROOT/'build/four-color'
spec=importlib.util.spec_from_file_location('presentation',ROOT/'prover/four-color/experiment/presentation-input.py');p=importlib.util.module_from_spec(spec);spec.loader.exec_module(p)
f=p.f;tup=p.tup

def limits():
    resource.setrlimit(resource.RLIMIT_AS,(1536*1024**2,)*2)
    resource.setrlimit(resource.RLIMIT_FSIZE,(1024**3,)*2)
def run(args,**kw):
    r=subprocess.run(list(map(str,args)),capture_output=True,timeout=30,preexec_fn=limits,**kw)
    assert r.returncode==0,(r.stdout[-1000:],r.stderr[-1500:]);return r.stdout
sample=p.sample_case();matched=p.match_case();bad=[]
reused=f(copy.deepcopy(sample));reused[3].append(reused[3][0]);row=f(reused[2][1]);row[2]=1;reused[2][1]=tup(*row);reused=tup(*reused)
def corrupt(label,fn,base=sample):
    c=f(copy.deepcopy(base));nodes=[f(n) for n in c[2]];fn(c,nodes);c[2]=[tup(*n) for n in nodes];bad.append((label,tup(*c)))
corrupt('gap',lambda c,ns:ns[-1].__setitem__(2,(1,7)))
corrupt('outside cell',lambda c,ns:ns[-1].__setitem__(2,(35,6)))
corrupt('low child twice',lambda c,ns:ns[-1].__setitem__(4,0))
corrupt('swapped children',lambda c,ns:ns[-1].__setitem__(3,1))
corrupt('self cycle',lambda c,ns:ns[-1].__setitem__(3,2))
corrupt('future child',lambda c,ns:ns[-1].__setitem__(4,3))
corrupt('missing high child',lambda c,ns:ns.pop(1))
corrupt('wrong root',lambda c,ns:ns[-1][0].__setitem__(1,(5,0)))
corrupt('wrong root part',lambda c,ns:c.__setitem__(1,p.g.lb.first_part()))
corrupt('wrong hub',lambda c,ns:c.__setitem__(0,6))
corrupt('short box',lambda c,ns:ns[0][0].pop())
corrupt('unrecognized leaf',lambda c,ns:ns[0].__setitem__(1,3))
corrupt('unknown terminal',lambda c,ns:ns[0].__setitem__(2,1))
corrupt('missing terminal',lambda c,ns:c[3].clear())
corrupt('terminal box too restrictive',lambda c,ns:ns[1][0].__setitem__(1,(5,0)))
# The finite tree is fine here, but its alleged hubcap has no local proofs.
corrupt('terminal missing components',lambda c,ns:c[3][0][1][1].clear())
corrupt('unproved terminal budget',lambda c,ns:c[3][0][0][1].__setitem__(0,([0,1],(1,(0,0)))))
corrupt('missing direct match',lambda c,ns:c[4].clear(),matched)
corrupt('wrong direct match',lambda c,ns:ns[1].__setitem__(2,0),matched)
corrupt('wrong direct match hub',lambda c,ns:c[4].__setitem__(0,tup(f(c[4][0])[0],6,*f(c[4][0])[2:])),matched)

with tempfile.TemporaryDirectory(prefix='presentation-test-',dir=BASE) as tmp:
    d=Path(tmp);prefix=d/'certificate';inventory=None
    for c,raw in [(sample,False),(sample,True),(matched,False),(reused,True)]:
        p.write(d/'input',[c,c]);run([BASE/'presentation-certificate']+BACKEND+(['--raw'] if raw else [])+[d/'input',prefix])
        r=json.loads(prefix.with_suffix('.json').read_text());assert r['schema_count']==(181 if LEGACY else 227)
        inv=prefix.with_suffix('.assumptions').read_bytes()
        if inventory is None:inventory=inv
        assert inv==inventory
        assert b'hubcap-count-to-score' not in inv and b'hubcap-score-composition' not in inv
        assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')])
        shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
        with prefix.with_suffix('.ump').open('rb') as proof:assert b'challenge proven' in run([BASE/'independent-check'],stdin=proof,cwd=d)
        if c==sample and raw:
            certificate=prefix.with_suffix('.ump').read_bytes()
            command=[BASE/'presentation-certificate']+BACKEND+['--raw',d/'input',prefix]
            if not LEGACY:
                base_stats=json.loads(prefix.with_suffix('.direct.json').read_text())
                for option in ('MM4CT_VERIFY_CACHE_TRIM','MM4CT_FULL_CACHE_TRIM'):
                    run(command,env=dict(os.environ,**{option:'1'}))
                    measured=json.loads(prefix.with_suffix('.json').read_text())
                    stats=json.loads(prefix.with_suffix('.direct.json').read_text())
                    assert measured['generated']==r['generated']
                    assert measured['cache_released']==r['cache_released']
                    assert stats['cache']==base_stats['cache']
                    header,values=prefix.with_suffix('.cache-trim.tsv').read_text().splitlines()
                    scans=dict(zip(header.split('\t'),map(int,values.split('\t'))))
                    assert scans['full_scans']>0
                    assert (scans['incremental_scans']==0)==(option=='MM4CT_FULL_CACHE_TRIM')
                    assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')])
                    shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
                    with prefix.with_suffix('.ump').open('rb') as proof:
                        assert b'challenge proven' in run([BASE/'independent-check'],stdin=proof,cwd=d)
            env=dict(os.environ,MM4CT_KERNEL_CALL_BUDGET='100000000')
            run(command,env=env)
            assert prefix.with_suffix('.ump').read_bytes()==certificate
            env['MM4CT_KERNEL_CALL_BUDGET']='1'
            stopped=subprocess.run(list(map(str,command)),capture_output=True,
                timeout=30,preexec_fn=limits,env=env)
            assert stopped.returncode and b'Proof budget exhausted' in stopped.stderr
            rejected=subprocess.run([str(ROOT/'check-solution'),str(prefix.with_suffix('.umd')),
                str(prefix.with_suffix('.ump'))],capture_output=True,timeout=30,preexec_fn=limits)
            assert b'challenge proven' not in rejected.stdout and rejected.returncode
            for invalid in ('0','-1','1oops','18446744073709551616'):
                env['MM4CT_KERNEL_CALL_BUDGET']=invalid
                stopped=subprocess.run([str(BASE/'presentation-certificate')],capture_output=True,
                    timeout=30,preexec_fn=limits,env=env)
                assert stopped.returncode and b'must be a positive integer' in stopped.stderr
        if c in (sample,reused):
            costs={n:int(count) for n,count,_ in (row.split('\t') for row in prefix.with_suffix('.components.tsv').read_text().splitlines())}
            assert costs['hubcap-score-composition']==1 and costs['local-bound-induction']==4
            # At least one boundary per distinct component; incremental folds
            # also trim internally. Their scheduling is not a proof contract.
            assert r['cache_trims']>=(2 if c==reused else 1) and r['cache_released']>0
    for label,c in bad:
        p.write(d/'input',[c]);r=subprocess.run([BASE/'presentation-certificate']+BACKEND+['--raw',d/'input',prefix],capture_output=True,timeout=30,preexec_fn=limits)
        assert r.returncode and b'rejected' in r.stderr,(label,r.stderr[-1500:])
print(f'Presentation: hubcap and direct-match leaves, both checkers, component reuse; {len(bad)} malformed or unproved subtrees rejected; {181 if LEGACY else 227} schema templates')
