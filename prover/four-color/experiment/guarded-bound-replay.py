#!/usr/bin/env python3
"""Bounded, doubly checked guarded-bound certificates; remove large files."""
import argparse
import gzip
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2];BASE=ROOT/'build/four-color'
def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
source=module('guarded-bound-input');runner=module('flip-survey')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--vector',action='store_true',help='Export the conditional degree-vector theorem without map transport')
    p.add_argument('--raw',action='store_true',help='Stream all kernel calls without retaining the optimizing export graph')
    selection=p.add_mutually_exclusive_group()
    selection.add_argument('--first-four',action='store_true',help='Check the four small first-hubcap premises')
    selection.add_argument('--last-bound',action='store_true',help='Check the complete fifth first-hubcap premise, sites 6+7 <=0')
    selection.add_argument('--range-case',action='store_true',help='Check the two-alternative reducibility subpart of the fifth bound')
    p.add_argument('--catalog',type=Path,default=ROOT/'build/four-color/reference/configurations.v')
    p.add_argument('--direct',action='store_true',default=True,help='Native recipes with shared indexed source certificates (default)')
    p.add_argument('--legacy',action='store_false',dest='direct',help='Use the old evaluator for comparison')
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--limit',type=int,default=4096)
    a=p.parse_args()
    if not 1<=a.limit<=4096:p.error("--limit must be 1..4096")
    out=a.output.resolve();out.mkdir(parents=True,exist_ok=False)
    if int(subprocess.check_output(['du','-s',ROOT],text=True).split()[0])*1024>4*1024**3:raise RuntimeError('prune workspace before replay')
    if a.last_bound:case,stats=source.last_case(a.catalog);cases=[case];search=[stats]
    elif a.range_case:case,stats=source.range_case();cases=[case];search=[stats]
    elif a.first_four:cases,search=source.first_four_cases()
    else:case,stats=source.first_case();cases=[case];search=[stats]
    selected=cases[:a.limit]
    with tempfile.TemporaryDirectory(prefix='guarded-bound-replay-',dir=BASE) as tmp:
        d=Path(tmp);source.write(d/'input',selected);prefix=d/'certificate'
        usage=runner.timed([BASE/'guarded-bound-certificate']+(['--direct'] if a.direct else ['--legacy'])+(['--raw'] if a.raw else [])+(['--vector'] if a.vector else [])+[d/'input',prefix],out/'export',1536,30)
        r=json.loads(prefix.with_suffix('.json').read_text())
        r['raw_export']=a.raw;r['direct']=a.direct
        r['native_options']={k:v for k,v in sorted(os.environ.items()) if k.startswith('MM4CT_')}
        if a.direct:
            r['sources']=json.loads(prefix.with_suffix('.sources.json').read_text())
            r['recipes']=json.loads(prefix.with_suffix('.direct.json').read_text())
        r.update(source_sha256=runner.digest(ROOT/'definitions/four-color/discharge-catalog.c'),mode='vector' if a.vector else 'map',total_cases=len(cases),search=search,all_cases=len(selected)==len(cases),resources=usage,certificate_bytes=prefix.with_suffix('.ump').stat().st_size,snapshot_bytes=prefix.with_suffix('.umd').stat().st_size,certificate_sha256=runner.digest(prefix.with_suffix('.ump')),snapshot_sha256=runner.digest(prefix.with_suffix('.umd')),input_sha256=runner.digest(d/'input'),binary_sha256=runner.digest(BASE/'guarded-bound-certificate'))
        r['kernel_check']=runner.timed([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')],out/'kernel-check',1536,30)
        shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
        with prefix.with_suffix('.ump').open('rb') as proof:r['independent_check']=runner.timed([BASE/'independent-check'],out/'independent-check',1536,30,cwd=d,stdin=proof)
        for label in ['kernel-check','independent-check']:assert 'challenge proven' in (out/(label+'.log')).read_text()
        with gzip.open(out/'assumptions.txt.gz','wb') as f:f.write(prefix.with_suffix('.assumptions').read_bytes())
        # Keep the small operation/consumer profiles before removing the large
        # snapshot and certificate. They distinguish recipe preparation from
        # repeated finite checks; inclusive totals must not be summed.
        for report in prefix.parent.glob(prefix.name+'.*.tsv'):
            shutil.copyfile(report,out/report.name[len(prefix.name)+1:])
        r['scope']='Complete local-bound DAG with checked matches. Vector mode retains forbidden-box premises; map mode retains actual configuration exclusions. Generic induction and map transport remain admitted; exclusions are not discharged.'
        (out/'summary.json').write_text(json.dumps(r,indent=2)+'\n')
    print(f'{len(selected)} guarded-bound cases: {r["generated"]:,} generated, {r["exported"]:,} exported, {r["certificate_bytes"]:,} bytes; both checkers passed; {r["admissions"]} fixed schemas')

if __name__=='__main__':main()
