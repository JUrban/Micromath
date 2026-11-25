#!/usr/bin/env python3
"""Check one archived semantic bound with bounded resources and no retained proof.

Use the unchanged archived endpoint and witnesses, with the existing semantic
backend. This is a sample, not a full degree certificate. In particular it
keeps target-table construction separate from the subsequent bound proof.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import tempfile
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('probe',HERE/'bound-sat-probe.py')
sat=importlib.util.module_from_spec(spec);spec.loader.exec_module(sat)
FLAGS=('LAZY_BOXES','RESIDUAL_COUNTS','SYMBOLIC_STATES','SPARSE_MATCHES',
       'SHARED_EMPTY_CONSTRAINTS','SKIP_CONSTRAINT_RUNS','EXCLUDED_TARGETS')
def compact(case):
    data,matches=case
    result=[]
    for m in matches:
        source,n,box,locations=sat.gb.qm.fields(m)
        result.append(sat.gb.qm.compact_match(source,box,n,locations,sat.gb.qm.prepare_match(source)))
    return data,result
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('archive',type=Path)
    p.add_argument('--cap',type=int,default=0);p.add_argument('--bound',type=int,default=5)
    p.add_argument('--scalar',action='store_true',help='require the new scalar root proof; no fallback')
    p.add_argument('--guarded-scalar',action='store_true',help='use one fixed scalar sum across guarded branches')
    p.add_argument('--compact-matches',action='store_true',help='regenerate sparse quiz witnesses; preserve the charge problem and source configurations')
    p.add_argument('--routing',action='store_true',help='retain named native consumer costs and their largest routed operations')
    p.add_argument('--also-bound',type=int,action='append',default=[],help='also require this bound in the same checked challenge')
    p.add_argument('--also-case',action='append',default=[],metavar='CAP:BOUND',help='also require a bound from another hubcap in the same checked challenge')
    p.add_argument('--prime-bound',type=int,help='prove this bound first, then reuse its catalog facts')
    p.add_argument('--prime-cap',type=int,help='hubcap containing --prime-bound (default: same cap)')
    p.add_argument('--write-input',type=Path,help='extract just this unchanged bounded fixture, without proving')
    a=p.parse_args()
    if a.prime_cap is not None and a.prime_bound is None:p.error('--prime-cap requires --prime-bound')
    cases=sat.analysis.archive_bounds(a.archive,a.cap);case=cases[a.bound]
    if a.compact_matches:case=compact(case)
    batch=[case]+[compact(cases[i]) if a.compact_matches else cases[i] for i in a.also_bound]
    requested=[(a.cap,a.bound)]+[(a.cap,i) for i in a.also_bound]
    for item in a.also_case:
        try:
            cap,bound=map(int,item.split(':'))
            if min(cap,bound)<0:raise ValueError()
        except ValueError:p.error('--also-case expects nonnegative CAP:BOUND')
        other=cases if cap==a.cap else sat.analysis.archive_bounds(a.archive,cap)
        batch.append(compact(other[bound]) if a.compact_matches else other[bound])
        requested.append((cap,bound))
    if a.write_input:
        sat.gb.write(a.write_input,batch);return
    env=dict(os.environ,**{'MM4CT_'+name:'1' for name in FLAGS})
    env['MM4CT_KERNEL_CALL_BUDGET']='6000000'
    env['MM4CT_PROFILE_DIRECT']='1'
    if a.routing:env['MM4CT_PROFILE_ROUTING']='1'
    if a.scalar:env['MM4CT_SCALAR_BOUNDS']='1'
    if a.guarded_scalar:env['MM4CT_GUARDED_SCALAR']='1'
    reports={}
    with tempfile.TemporaryDirectory(prefix='semantic-archive-',dir=sat.ROOT/'build/four-color') as tmp:
        d=Path(tmp);source=d/'input'
        sat.gb.write(source,batch)
        extra=[]
        if a.prime_bound is not None:
            prime_cases=cases if a.prime_cap is None or a.prime_cap==a.cap else sat.analysis.archive_bounds(a.archive,a.prime_cap)
            prime_case=prime_cases[a.prime_bound]
            prime=d/'prime-input';sat.gb.write(prime,[compact(prime_case) if a.compact_matches else prime_case])
            extra=['--reuse-bound',prime]
        for mode in ['guarded-scalar' if a.guarded_scalar else 'scalar' if a.scalar else 'semantic']:
            opts=dict(env)
            prefix=d/mode
            sat.run([sat.ROOT/'build/four-color/guarded-bound-certificate','--semantic','--indexed-sources',*extra,source,prefix],env=opts)
            proof=prefix.with_suffix('.ump');dump=prefix.with_suffix('.umd')
            if b'challenge proven' not in sat.run([sat.ROOT/'check-solution',dump,proof]).stdout:raise ValueError('kernel check')
            shutil.copyfile(dump,d/'challenge.umd')
            with proof.open('rb') as stream:
                if b'challenge proven' not in sat.run([sat.ROOT/'build/four-color/independent-check'],stdin=stream,cwd=d).stdout:raise ValueError('independent check')
            reports[mode]=json.loads(prefix.with_suffix('.json').read_text())
            reports[mode]['bytes']=proof.stat().st_size
            resources=prefix.with_suffix('.resources.json')
            if resources.exists():reports[mode].update(json.loads(resources.read_text()))
            # Source graphs/quizzes are reusable preparation, not per-placement
            # count reasoning. Preserve that distinction in bounded probes.
            sources=prefix.with_suffix('.sources.json')
            if sources.exists():reports[mode]['sources']=json.loads(sources.read_text())
            orbit_counts=prefix.with_suffix('.orbit-counts.json')
            if orbit_counts.exists():reports[mode]['orbit_counts']=json.loads(orbit_counts.read_text())
            digest=hashlib.sha256()
            with proof.open('rb') as stream:
                for block in iter(lambda:stream.read(1024*1024),b''):digest.update(block)
            reports[mode]['proof_sha256']=digest.hexdigest()
            if extra:
                reports[mode]['recording']=json.loads(prefix.with_suffix('.reuse.json').read_text())
                reports[mode]['prime']=json.loads(Path(str(prefix)+'.prime.json').read_text())
            rows=[line.split('\t') for line in prefix.with_suffix('.components.tsv').read_text().splitlines()]
            reports[mode]['components']={name:[int(events),int(calls)] for name,events,calls in rows}
            rows=[line.split('\t') for line in prefix.with_suffix('.native-costs.tsv').read_text().splitlines()[1:]]
            reports[mode]['native_top']=sorted(rows,key=lambda row:int(row[2]),reverse=True)[:20]
            if a.routing:
                rows=[line.split('\t') for line in prefix.with_suffix('.consumers.tsv').read_text().splitlines()[1:]]
                reports[mode]['native_consumers']={name:[int(events),int(calls)] for name,events,calls in rows}
                rows=[line.split('\t') for line in prefix.with_suffix('.routing.tsv').read_text().splitlines()[1:]]
                reports[mode]['native_routes']=sorted(rows,key=lambda r:int(r[6]),reverse=True)[:60]
                selected=[r for r in rows if r[2] in ('localPatternExcluded','localSubsetOffset','localSubset','localPatternApart','localPatternListed')]
                reports[mode]['witness_routes']=sorted(selected,key=lambda r:int(r[6]),reverse=True)[:50]
                phases=prefix.with_suffix('.lookup-phases.tsv')
                if phases.exists():
                    summary={}
                    for line in phases.read_text().splitlines()[1:]:
                        phase, size, calls, events=line.split('\t')
                        row=summary.setdefault(phase,[0,0,0])
                        row[0]+=int(events);row[1]+=int(calls)*int(events);row[2]=max(row[2],int(calls))
                    reports[mode]['table_phases']=summary
    scope='archived charge problems, '+('regenerated sparse quiz witnesses' if a.compact_matches else 'unchanged witnesses')+'; all requested conclusions passed both checkers'
    print(json.dumps(dict(cap=a.cap,bounds=[a.bound]+a.also_bound,cases=requested,bound=a.bound,prime_cap=a.prime_cap,prime_bound=a.prime_bound,scope=scope,reports=reports),indent=2))
if __name__=='__main__':main()
