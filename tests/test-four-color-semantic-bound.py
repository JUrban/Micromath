"""Bounded, same-endpoint comparison of semantic bounds and DAG validation."""
import argparse
import copy
import importlib.util
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import tempfile
import time

ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'build/four-color'
spec=importlib.util.spec_from_file_location('lb',ROOT/'prover/four-color/experiment/local-bound-input.py')
lb=importlib.util.module_from_spec(spec);spec.loader.exec_module(lb)

def fields(x):
    out=[]
    while isinstance(x,tuple):out.append(x[0]);x=x[1]
    assert x==0
    return out

def limits():
    resource.setrlimit(resource.RLIMIT_AS,(1024**3,)*2)
    resource.setrlimit(resource.RLIMIT_FSIZE,(128*1024**2,)*2)

def run(args,**kw):
    r=subprocess.run(list(map(str,args)),capture_output=True,timeout=25,preexec_fn=limits,**kw)
    assert r.returncode==0,(r.returncode,r.stdout[-1000:],r.stderr[-3000:])
    return r

parser=argparse.ArgumentParser()
parser.add_argument('--case',type=int,default=0,choices=range(4))
parser.add_argument('--compare',action='store_true')
parser.add_argument('--guarded',choices=('match','range','last'))
parser.add_argument('--presentation',action='store_true')
parser.add_argument('--batch',action='store_true',help='four small real hubcap premises, shared preparation')
parser.add_argument('--empty-branch',action='store_true',help='an impossible positive child of a target split')
parser.add_argument('--shared-state',choices=('range','exclusions'),help='merged DAG under distinct proof states')
parser.add_argument('--reuse-sources',action='store_true',help='reuse facts after destroying their first compiler')
parser.add_argument('--reuse-plain-source',action='store_true',help='reuse the SC_CHECK fact produced by the coloring path')
parser.add_argument('--reuse-distinct',action='store_true',help='different sites/bound after destroying the first evaluator')
parser.add_argument('--input-only',type=Path,help='write the selected witness for bounded debugger runs')
args=parser.parse_args()
if args.batch:args.guarded='match'
rules,names=lb.d.load_catalog(ROOT/'definitions/four-color/discharge-catalog.c')
full=lb.d.symmetrize([rules[n] for n in names])
sites,bound=[([3],-2),([4],0),([6],21),([3,4],-2)][args.case]
case,stats=lb.search(lb.first_part(),sites,bound,full)
if args.empty_branch:
    assert args.case==0 and not (args.guarded or args.batch or args.presentation)
    data=fields(case);box=lb.box(data[1])
    targets=lb.aligned(lb.d.target(full,data[0]),data[0],data[2])
    pivot=next(i for i,t in enumerate(targets) if lb.disjoint(box,t))
    data[5]=[lb.p.tup(lb.p.intersection(box,targets[pivot]),[],1,0,0,0),
             lb.p.tup(box,[pivot],0,0,0,0),lb.p.tup(box,[],2,pivot,0,1)]
    case=lb.p.tup(*data);stats=dict(stats,nodes=3,fixture='empty intersection child')
if args.shared_state:
    assert args.case==0 and not (args.guarded or args.batch or args.presentation or args.empty_branch)
    data=fields(case);box=lb.box(data[1]);leaf=data[5][-1]
    assert fields(leaf)[2]==0
    if args.shared_state=='range':
        index=next(i for i,r in enumerate(box) if r[1] and r[1]>r[0])
        data[5]=[leaf,lb.p.tup(box,[],4,(index,box[index][1]-1),0,0)]
    else:
        targets=lb.aligned(lb.d.target(full,data[0]),data[0],data[2])
        pivot=next(i for i,t in enumerate(targets) if lb.disjoint(box,t))
        empty=lb.p.tup(lb.p.intersection(box,targets[pivot]),[],1,0,0,0)
        data[5]=[leaf,empty,empty,
                 lb.p.tup(box,[],2,pivot,1,0),
                 lb.p.tup(box,[],2,pivot,1,3),
                 lb.p.tup(box,[],2,pivot,2,4)]
    case=lb.p.tup(*data);stats=dict(stats,nodes=len(data[5]),fixture='shared '+args.shared_state)
binary=BASE/'local-bound-certificate';write=lb.write
if args.guarded:
    gs=importlib.util.spec_from_file_location('gb',ROOT/'prover/four-color/experiment/guarded-bound-input.py')
    gb=importlib.util.module_from_spec(gs);gs.loader.exec_module(gb)
    if args.guarded=='last':
        case,stats=gb.last_case(BASE/'reference/configurations.v')
    else:
        case,stats=(gb.first_case if args.guarded=='match' else gb.range_case)()
    binary=BASE/'guarded-bound-certificate';write=gb.write
cases=[case]
if args.batch:
    cases,stats=gb.first_four_cases();case=cases[0]
if args.reuse_distinct:
    assert args.guarded=='match' and not args.compare and not args.batch
    distinct,details=gb.first_four_cases()
    prime_case=distinct[0];case=distinct[3];cases=[case]
    assert case!=prime_case
    stats={'prime':details[0],'consumer':details[3]}
if args.presentation:
    ps=importlib.util.spec_from_file_location('presentation',ROOT/'prover/four-color/experiment/presentation-input.py')
    pp=importlib.util.module_from_spec(ps);ps.loader.exec_module(pp)
    case=pp.sample_case();stats={'fixture':'presentation sample with four component bounds'}
    binary=BASE/'presentation-certificate';write=pp.write
    cases=[case]
reports={}
if args.input_only:
    write(args.input_only,cases)
    raise SystemExit(0)
with tempfile.TemporaryDirectory(prefix='semantic-bound-',dir=BASE) as tmp:
    d=Path(tmp);input=d/'input';write(input,cases)
    if args.reuse_distinct:
        prime_input=d/'prime-input';write(prime_input,[prime_case])
    if args.reuse_plain_source:
        assert args.guarded=='match' and not args.compare
        source=fields(fields(case[1][0])[0])[0]
        source_input=d/'source';gb.qm.q.s.write(source_input,fields(source))
    modes=['--direct','--semantic'] if args.compare else ['--semantic']
    for mode in modes:
        prefix=d/mode[2:];start=time.monotonic()
        env=dict(os.environ)
        if args.presentation and mode=='--semantic':env['UM4CT_SEMANTIC_BOUNDS']='1'
        command=[binary,'--direct' if args.presentation else mode]
        if args.guarded:command.append('--indexed-sources')
        if args.reuse_sources:
            assert args.guarded and not args.compare
            command.append('--reuse-sources')
        if args.reuse_plain_source:command.extend(['--reuse-source',source_input])
        if args.reuse_distinct:command.extend(['--reuse-bound',prime_input])
        run(command+[input,prefix],env=env)
        elapsed=time.monotonic()-start
        assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')]).stdout
        shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
        with prefix.with_suffix('.ump').open('rb') as f:
            assert b'challenge proven' in run([BASE/'independent-check'],stdin=f,cwd=d).stdout
        report=json.loads(prefix.with_suffix('.json').read_text())
        report['measured_generation_seconds']=elapsed
        report['options']={k:env.get(k) for k in ('UM4CT_LAZY_BOXES','UM4CT_RESIDUAL_COUNTS','UM4CT_SYMBOLIC_STATES','UM4CT_SPARSE_MATCHES','UM4CT_SHARED_EMPTY_CONSTRAINTS','UM4CT_SKIP_CONSTRAINT_RUNS','UM4CT_EXCLUDED_TARGETS','UM4CT_REPROVE_SHARED_STATES','UM4CT_VERIFY_ALIGNMENT','UM4CT_INDEXED_ALIGNMENT','UM4CT_NO_SHARED_READBACKS')}
        report['certificate_bytes']=prefix.with_suffix('.ump').stat().st_size
        sources=prefix.with_suffix('.sources.json')
        if sources.exists():report['source_costs']=json.loads(sources.read_text())
        if args.reuse_sources or args.reuse_plain_source or args.reuse_distinct:
            report['recording_costs']=json.loads(prefix.with_suffix('.reuse.json').read_text())
            if not args.reuse_plain_source:report['prime_source_costs']=json.loads(Path(str(prefix)+'.prime.sources.json').read_text())
            report['prime_report']=json.loads(Path(str(prefix)+'.prime.json').read_text())
            assert report['source_costs']['source_checks']==0
            assert report['source_costs']['source_reuses']+report['source_costs']['shared_readback_hits']>0
            assert report['source_costs']['structural_calls']==0
        costs=prefix.with_suffix('.native-costs.tsv')
        if costs.exists():report['native_costs']=[line.split('\t') for line in costs.read_text().splitlines()]
        components=prefix.with_suffix('.components.tsv')
        if components.exists():report['components']=[line.split('\t') for line in components.read_text().splitlines()]
        if args.shared_state and not env.get('UM4CT_REPROVE_SHARED_STATES'):
            assert any(row[0]=='semantic-charge-refine' and int(row[1]) for row in report['components']), 'shared-state transport was not exercised'
            if args.shared_state=='exclusions':
                assert any(row[0]=='semantic-exclusions-cons' and int(row[1]) for row in report['components'])
        if args.guarded=='last' and env.get('UM4CT_EXCLUDED_TARGETS'):
            assert any(row[0]=='semantic-charge-skip-excluded' and int(row[1]) for row in report['components']), 'excluded-target pruning was not exercised'
        reports[mode[2:]]=report
    # Changing only the allowance cannot be discharged by host classifications.
    if args.presentation:
        bad=fields(copy.deepcopy(case));bad[3][0][1][1].clear()
        write(input,[lb.p.tup(*bad)])
        r=subprocess.run([binary,'--direct',input,d/'bad'],capture_output=True,timeout=25,preexec_fn=limits,env=dict(os.environ,UM4CT_SEMANTIC_BOUNDS='1'))
        assert r.returncode, 'missing bound accepted'
    elif not args.guarded:
        bad=fields(copy.deepcopy(case));bad[4]=100
        write(input,[lb.p.tup(*bad)])
        r=subprocess.run([binary,'--semantic',input,d/'bad'],capture_output=True,timeout=25,preexec_fn=limits)
        assert r.returncode>0 and b'semantic-' in r.stderr, ('false semantic bound not explicitly rejected',r.returncode,r.stderr[-1000:])
    else:
        bad=copy.deepcopy(case);bad=(bad[0],[])
        write(input,[bad])
        r=subprocess.run([binary,'--semantic',input,d/'bad'],capture_output=True,timeout=25,preexec_fn=limits)
        assert r.returncode, 'missing match assumption accepted'
        if args.guarded=='range':
            local,matches=copy.deepcopy(case);data=fields(local);rows=[fields(n) for n in data[5]]
            index,cut=rows[-1][3];rows[-1][3]=(index,cut+1)
            data[5]=[lb.p.tup(*r) for r in rows];write(input,[(lb.p.tup(*data),matches)])
            r=subprocess.run([binary,'--semantic',input,d/'bad'],capture_output=True,timeout=25,preexec_fn=limits)
            assert r.returncode>0 and b'semantic-' in r.stderr, 'wrong coordinate cover accepted'
    if args.case==2 and not args.guarded and not args.presentation:
        bad=fields(copy.deepcopy(case));rows=[fields(x) for x in bad[5]]
        rows[-1][5]=rows[-1][4];bad[5]=[lb.p.tup(*r) for r in rows]
        lb.write(input,[lb.p.tup(*bad)])
        r=subprocess.run([BASE/'local-bound-certificate','--semantic',input,d/'bad'],capture_output=True,timeout=25,preexec_fn=limits)
        # A repeated child can now suffice: excluded-target pruning may skip
        # the other branch, or the same derivation may prove both actual states.
        # If construction succeeds, require a real certificate for that input.
        if not r.returncode:
            prefix=d/'bad'
            assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')]).stdout
            shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
            with prefix.with_suffix('.ump').open('rb') as f:
                assert b'challenge proven' in run([BASE/'independent-check'],stdin=f,cwd=d).stdout
        # Neither outcome has a derivation: at least one live child is missing.
        rows[-1][4]=rows[-1][5]=len(rows)
        bad[5]=[lb.p.tup(*r) for r in rows]
        lb.write(input,[lb.p.tup(*bad)])
        r=subprocess.run([BASE/'local-bound-certificate','--semantic',input,d/'missing'],capture_output=True,timeout=25,preexec_fn=limits)
        assert r.returncode, 'missing live branch accepted'
out=BASE/f'semantic-bound-{"shared-"+args.shared_state if args.shared_state else "reuse-distinct" if args.reuse_distinct else "reuse-plain" if args.reuse_plain_source else "reuse-"+args.guarded if args.reuse_sources else "empty" if args.empty_branch else "batch" if args.batch else "presentation" if args.presentation else args.guarded or ("case"+str(args.case))}.json'
out.write_text(json.dumps(dict(input=stats,reports=reports),indent=2)+'\n')
print(json.dumps(dict(input=stats,reports=reports),indent=2))
print('Both checkers accepted; false bounds rejected. Artifacts removed.')
