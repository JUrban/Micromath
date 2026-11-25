#!/usr/bin/env python3
"""Replay one assembled hubcap; bound resources and remove large artifacts."""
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
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'));m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
source=module('hubcap-assembly-input');runner=module('flip-survey')
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output',type=Path,required=True)
    p.add_argument('--sample',action='store_true',help='Small offline integration fixture, not the first reference hubcap')
    p.add_argument('--optimized',action='store_true',help='Retain the optimizing export graph instead of streaming raw calls')
    backend=p.add_mutually_exclusive_group();backend.add_argument('--legacy',action='store_true');backend.add_argument('--direct',action='store_true',help='Default native component proofs')
    p.add_argument('--catalog',type=Path,default=BASE/'reference/configurations.v');a=p.parse_args()
    out=a.output.resolve();out.mkdir(parents=True,exist_ok=False)
    if int(subprocess.check_output(['du','-s',ROOT],text=True).split()[0])*1024>4*1024**3:raise RuntimeError('prune workspace before replay')
    if a.sample:case=source.sample_case();search=[]
    else:case,search=source.first_case(a.catalog)
    with tempfile.TemporaryDirectory(prefix='hubcap-assembly-',dir=BASE) as tmp:
        d=Path(tmp);source.write(d/'input',[case]);prefix=d/'certificate'
        usage=runner.timed([BASE/'hubcap-assembly-certificate']+(['--legacy'] if a.legacy else ['--direct'])+([] if a.optimized else ['--raw'])+[d/'input',prefix],out/'export',1536,30)
        r=json.loads(prefix.with_suffix('.json').read_text())
        r.update(direct=not a.legacy,raw_export=not a.optimized,first_reference_hubcap=not a.sample,search=search,resources=usage,certificate_bytes=prefix.with_suffix('.ump').stat().st_size,snapshot_bytes=prefix.with_suffix('.umd').stat().st_size,certificate_sha256=runner.digest(prefix.with_suffix('.ump')),snapshot_sha256=runner.digest(prefix.with_suffix('.umd')),input_sha256=runner.digest(d/'input'),binary_sha256=runner.digest(BASE/'hubcap-assembly-certificate'))
        for suffix,key in [('.sources.json','sources'),('.direct.json','recipes')]:
            if prefix.with_suffix(suffix).exists():r[key]=json.loads(prefix.with_suffix(suffix).read_text())
        r['kernel_check']=runner.timed([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')],out/'kernel-check',1536,30)
        shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
        with prefix.with_suffix('.ump').open('rb') as proof:r['independent_check']=runner.timed([BASE/'independent-check'],out/'independent-check',1536,30,cwd=d,stdin=proof)
        for label in ['kernel-check','independent-check']:assert 'challenge proven' in (out/(label+'.log')).read_text()
        with gzip.open(out/'assumptions.txt.gz','wb') as f:f.write(prefix.with_suffix('.assumptions').read_bytes())
        shutil.copyfile(prefix.with_suffix('.costs.tsv'),out/'costs.tsv')
        if prefix.with_suffix('.components.tsv').exists():shutil.copyfile(prefix.with_suffix('.components.tsv'),out/'components.tsv')
        r['scope']='Nonpositive actual map charge under the part and configuration exclusions. Fixed generic mathematics remains admitted; no presentation coverage or configuration exclusion proved.'
        (out/'summary.json').write_text(json.dumps(r,indent=2)+'\n')
    print(f'Assembled hubcap: {r["generated"]:,} generated / {r["exported"]:,} exported / {r["certificate_bytes"]:,} bytes; both checkers passed; {r["admissions"]} fixed schemas')
if __name__=='__main__':main()
