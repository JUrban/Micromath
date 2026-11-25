#!/usr/bin/env python3
"""Bounded, doubly checked terminal charge-bound certificates; remove large files."""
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
source=module('hubcap-input');runner=module('flip-survey')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source',type=Path,default=BASE/'reference/present7.v')
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--limit',type=int,default=128);p.add_argument('--all',action='store_true')
    a=p.parse_args()
    if not 1<=a.limit<=4096:p.error("--limit must be 1..4096")
    out=a.output.resolve();out.mkdir(parents=True,exist_ok=False)
    if int(subprocess.check_output(['du','-s',ROOT],text=True).split()[0])*1024>4*1024**3:raise RuntimeError('prune workspace before replay')
    cases=source.extract(a.source);unique={}
    for c in cases:unique.setdefault(source.canonical(c),c)
    selected=cases if a.all else list(unique.values())[:a.limit]
    with tempfile.TemporaryDirectory(prefix='hubcap-replay-',dir=BASE) as tmp:
        d=Path(tmp);source.write(d/'input',selected);prefix=d/'certificate'
        usage=runner.timed([BASE/'hubcap-certificate',d/'input',prefix],out/'export',1536,30)
        r=json.loads(prefix.with_suffix('.json').read_text())
        r.update(source_sha256=runner.digest(a.source),source_hubcaps=len(cases),distinct_bounds=len(unique),all_source_hubcaps=a.all,resources=usage,certificate_bytes=prefix.with_suffix('.ump').stat().st_size,snapshot_bytes=prefix.with_suffix('.umd').stat().st_size,certificate_sha256=runner.digest(prefix.with_suffix('.ump')),snapshot_sha256=runner.digest(prefix.with_suffix('.umd')),input_sha256=runner.digest(d/'input'),binary_sha256=runner.digest(BASE/'hubcap-certificate'))
        r['kernel_check']=runner.timed([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')],out/'kernel-check',1536,30)
        shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
        with prefix.with_suffix('.ump').open('rb') as proof:r['independent_check']=runner.timed([BASE/'independent-check'],out/'independent-check',1536,30,cwd=d,stdin=proof)
        for label in ['kernel-check','independent-check']:assert 'challenge proven' in (out/(label+'.log')).read_text()
        with gzip.open(out/'assumptions.txt.gz','wb') as f:f.write(prefix.with_suffix('.assumptions').read_bytes())
        shutil.copyfile(prefix.with_suffix('.costs.tsv'),out/'costs.tsv')
        r['scope']='Conditional terminal hubcap inequalities only. No local fit, presentation branch coverage or unavoidability claimed.'
        (out/'summary.json').write_text(json.dumps(r,indent=2)+'\n')
    print(f'{len(selected)} hubcaps: {r["generated"]:,} generated, {r["exported"]:,} exported, {r["certificate_bytes"]:,} bytes; both checkers passed; {r["admissions"]} fixed schemas')

if __name__=='__main__':main()
