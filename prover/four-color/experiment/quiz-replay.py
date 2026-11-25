#!/usr/bin/env python3
"""Bounded, doubly checked quiz certificates; remove large files."""
import argparse
import gzip
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2];BASE=ROOT/'build/four-color'
def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
source=module('quiz-input');runner=module('flip-survey')

def check_batch(entries,names,catalog,out,match=False,direct=False):
    matcher=module('quiz-match-input') if match else None
    family='quiz-match' if match else 'quiz'
    cases=[];search=[]
    for name in names:
        if match and name=='first-leaf':value=matcher.first_case();info={'scope':'cf001 match in the open site-2 <=5 leaf'}
        else:
            value,info=source.prepare(*entries[name])
            if match:value=matcher.self_case(value)
        cases.append(value);search.append(dict(name=name,**info))
    selected=cases
    with tempfile.TemporaryDirectory(prefix='quiz-replay-',dir=BASE) as tmp:
        d=Path(tmp);(matcher or source).write(d/'input',selected);prefix=d/'certificate'
        usage=runner.timed([BASE/(family+'-certificate')]+(['--direct'] if direct else ['--legacy'])+[d/'input',prefix],out/'export',1536,30)
        r=json.loads(prefix.with_suffix('.json').read_text());r['direct']=direct
        if direct:
            r['sources']=json.loads(prefix.with_suffix('.sources.json').read_text())
            r['recipes']=json.loads(prefix.with_suffix('.direct.json').read_text())
        r.update(source_sha256=runner.digest(catalog),total_cases=len(cases),search=search,all_cases=len(selected)==len(cases),resources=usage,certificate_bytes=prefix.with_suffix('.ump').stat().st_size,snapshot_bytes=prefix.with_suffix('.umd').stat().st_size,certificate_sha256=runner.digest(prefix.with_suffix('.ump')),snapshot_sha256=runner.digest(prefix.with_suffix('.umd')),input_sha256=runner.digest(d/'input'),binary_sha256=runner.digest(BASE/(family+'-certificate')))
        r['kernel_check']=runner.timed([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')],out/'kernel-check',1536,30)
        shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
        with prefix.with_suffix('.ump').open('rb') as proof:r['independent_check']=runner.timed([BASE/'independent-check'],out/'independent-check',1536,30,cwd=d,stdin=proof)
        for label in ['kernel-check','independent-check']:assert 'challenge proven' in (out/(label+'.log')).read_text()
        with gzip.open(out/'assumptions.txt.gz','wb') as f:f.write(prefix.with_suffix('.assumptions').read_bytes())
        shutil.copyfile(prefix.with_suffix('.costs.tsv'),out/'costs.tsv')
        r['scope']='Concrete quiz validity and structural data checked using fixed evaluation schemas only. No occurrence, reducibility, presentation coverage claimed. Exact partial-neighborhood navigation is also checked in match mode; geometric transport remains unproved.'
        return r

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source',type=Path,default=BASE/'reference/configurations.v')
    p.add_argument('--names',default='cf001,cf003,cf006,cf219')
    p.add_argument('--match',action='store_true',help='Also check an exact-arity neighborhood match; --names first-leaf selects the open hubcap branch')
    p.add_argument('--all',action='store_true',help='Check the catalog one graph at a time, discarding artifacts immediately')
    p.add_argument('--direct',action='store_true',default=True,help='Native recipes with shared indexed source certificates (default)')
    p.add_argument('--legacy',action='store_false',dest='direct',help='Use the old evaluator for comparison')
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--limit',type=int,default=4096)
    a=p.parse_args()
    if not 1<=a.limit<=4096:p.error("--limit must be 1..4096")
    out=a.output.resolve();out.mkdir(parents=True,exist_ok=False)
    if int(subprocess.check_output(['du','-s',ROOT],text=True).split()[0])*1024>4*1024**3:raise RuntimeError('prune workspace before replay')
    entries={n:(p,i) for n,p,i in source.s.source.inputs.read_catalog(a.source)}
    names=list(entries) if a.all else a.names.split(',')
    chosen=names[:a.limit]
    if a.all:
        reports=[];inventory=None
        for name in chosen:
            r=check_batch(entries,[name],a.source,out,a.match,a.direct)
            with gzip.open(out/'assumptions.txt.gz','rb') as f:inv=f.read()
            if inventory is None:inventory=inv
            assert inv==inventory
            reports.append(r)
            summary={'scope':'Separate fresh recordings; sums include repeated structural and library preparation. All large artifacts removed after each case.',
                     'catalog_cases':len(entries),'completed':len(reports),'complete':len(reports)==len(entries),
                     'generated':sum(x['generated'] for x in reports),'exported':sum(x['exported'] for x in reports),
                     'certificate_bytes':sum(x['certificate_bytes'] for x in reports),'reports':reports}
            (out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
            if len(reports)%25==0:print(f'{len(reports)}/{len(chosen)} quizzes checked',flush=True)
        print(f"{len(reports)} quizzes: {summary['exported']:,} exported steps; both checkers; artifacts removed")
        return
    r=check_batch(entries,chosen,a.source,out,a.match,a.direct)
    (out/'summary.json').write_text(json.dumps(r,indent=2)+'\n')
    print(f'{len(chosen)} quiz cases: {r["generated"]:,} generated, {r["exported"]:,} exported, {r["certificate_bytes"]:,} bytes; both checkers passed; {r["admissions"]} fixed schemas')

if __name__=='__main__':main()
