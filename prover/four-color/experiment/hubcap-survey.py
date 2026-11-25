#!/usr/bin/env python3
"""Bounded replay of actual Hubcap terminals and all their local premises.

Each recording proves scoped terminals under their source exclusions. It does
not prove the enclosing presentation or the admitted global mathematics.
"""
import argparse
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import time
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('replay',HERE/'presentation-replay.py');replay=importlib.util.module_from_spec(spec);spec.loader.exec_module(replay)
t=replay.module('typed-presentation-input')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--reference',type=Path,default=replay.BASE/'reference/present7.v')
    p.add_argument('--catalog',type=Path,default=replay.BASE/'reference/configurations.v')
    p.add_argument('--start',type=int,default=0,help='Zero-based terminal offset')
    p.add_argument('--limit',type=int,default=20)
    p.add_argument('--batch',type=int,default=8,help='Terminals sharing one recording (1..8; default 8)')
    p.add_argument('--pivot',choices=['terminal','first'],default='terminal')
    p.add_argument('--legacy',action='store_true')
    p.add_argument('--optimized',action='store_true')
    p.add_argument('--reference-base',action='store_true')
    p.add_argument('--resume',action='store_true',help='Resume checked batches with the same inputs and binary')
    a=p.parse_args()
    if a.start<0 or not 1<=a.limit<=1989:p.error('start must be nonnegative; limit 1..1989')
    if not 1<=a.batch<=8:p.error('batch must be 1..8')
    a.scoped=True;a.keep_cache=False;a.typed_ranges=False
    out=a.output.resolve();out.mkdir(parents=True,exist_ok=a.resume)
    start=time.monotonic();qs=t.g.catalog_quizzes(a.catalog)
    nodes=[n for n in t.walk(t.read_reference(a.reference)) if n['kind']=='hubcap']
    if a.start>=len(nodes):p.error('start is outside the reference terminals')
    chosen=nodes[a.start:a.start+a.limit]
    report=dict(scope=__doc__,reference_sha256=replay.runner.digest(a.reference),catalog_sha256=replay.runner.digest(a.catalog),
                pivot=a.pivot,raw_export=not a.optimized,direct=not a.legacy,reference_base=a.reference_base,
                binary_sha256=replay.runner.digest(replay.BASE/'presentation-certificate'),batch_size=a.batch,terminals=len(nodes),selected=len(chosen),start=a.start,completed=0,generated=0,exported=0,certificate_bytes=0,reports=[])
    path=out/'summary.json';inventory=None
    elapsed=0
    if a.resume and path.exists():
        previous=json.loads(path.read_text())
        for key in ('reference_sha256','catalog_sha256','pivot','raw_export','direct','reference_base','batch_size','start'):
            if previous[key]!=report[key]:raise ValueError('resume mismatch: '+key)
        for row in previous['reports']:
            r=json.loads((out/row['directory']/'summary.json').read_text())
            if r['binary_sha256']!=report['binary_sha256']:raise ValueError('resume requires same prover binary')
            with gzip.open(out/row['directory']/'assumptions.txt.gz','rb') as stream:inv=stream.read()
            if inventory is None:inventory=inv
            if inventory!=inv:raise RuntimeError('input-dependent schema inventory')
        selected_lines={n['line'] for n in chosen}
        if any(line not in selected_lines for row in previous['reports'] for line in row['lines']):
            raise ValueError('resized selection omits checked terminals')
        report.update(previous)
        report['selected']=len(chosen)
        report.pop('failed',None);report.pop('open',None)
        elapsed=previous.get('wall_seconds',0)
    done={line for row in report['reports'] for line in row['lines']}
    chosen=[n for n in chosen if n['line'] not in done]
    report.setdefault('retry_attempts',[])
    report.setdefault('failures',[])
    # Retrying a previously failed singleton requires --resume explicitly.
    report['failures']=[]
    def save():
        report['match_cache']=dict(probes=qs.probes,hits=qs.hits,entries=len(qs.cache),capacity=qs.cache_size)
        report['complete_selection']=report['completed']==report['selected']
        report['full_terminal_coverage']=report['completed']==len(nodes)
        report['wall_seconds']=elapsed+time.monotonic()-start
        path.write_text(json.dumps(report,indent=2)+'\n')
    save()
    def check_batch(batch):
        nonlocal inventory
        if int(subprocess.check_output(['du','-s',replay.ROOT],text=True).split()[0])*1024>4*1024**3:
            raise RuntimeError('prune workspace before next bounded recording')
        begin=time.monotonic();cases=[];search=[];inputs=[]
        for n in batch:
            print(f'Proposing line {n["line"]}',flush=True)
            try:c,ss=t.build_case(n,qs,reference_base=a.reference_base,pivot_strategy=a.pivot)
            except ValueError as e:
                if len(batch)>1:
                    middle=len(batch)//2
                    check_batch(batch[:middle]);check_batch(batch[middle:])
                else:report['failures'].append(dict(line=n['line'],reason=str(e)));save()
                return
            cases.append(c);search.extend(ss)
            inputs.append(dict(line=n['line'],sha256=hashlib.sha256(t.g.p.encode(c).encode()).hexdigest()))
        proposal=time.monotonic()-begin
        name=f'line-{batch[0]["line"]}' if len(batch)==1 else f'lines-{batch[0]["line"]}-{batch[-1]["line"]}'
        d=out/name
        if d.exists():
            attempt=1
            while (out/f'{name}-retry-{attempt}').exists():attempt+=1
            d=out/f'{name}-retry-{attempt}'
        d.mkdir()
        try:r=replay.check_cases(cases,search,d,a,reference_subtree=[n['line'] for n in batch],proposal_seconds=proposal)
        except RuntimeError as e:
            attempt=dict(lines=[n['line'] for n in batch],directory=d.name,reason=str(e))
            report['retry_attempts'].append(attempt);save()
            if len(batch)>1:
                middle=len(batch)//2
                check_batch(batch[:middle]);check_batch(batch[middle:])
            else:
                report['failures'].append(attempt);save()
            return
        with gzip.open(d/'assumptions.txt.gz','rb') as f:inv=f.read()
        if inventory is None:inventory=inv
        if inv!=inventory:raise RuntimeError('input-dependent schema inventory')
        report['completed']+=len(batch)
        for key in ['generated','exported','certificate_bytes']:report[key]+=r[key]
        bounds=[b for row in search for b in row['bounds']]
        report['reports'].append(dict(lines=[n['line'] for n in batch],directory=d.name,proof_nodes=sum(b['nodes'] for b in bounds),
              cases=inputs,sources=r.get('sources'),
              **{key:r[key] for key in ['generated','exported','certificate_bytes','proposal_seconds','resources','slots','input_sha256']}))
        save();print(f'{report["completed"]}/{report["selected"]} terminals checked; lines {[n["line"] for n in batch]}: {r["exported"]:,} steps / {r["certificate_bytes"]:,} bytes',flush=True)
    for i in range(0,len(chosen),a.batch):check_batch(chosen[i:i+a.batch])
    if not report['complete_selection']:raise SystemExit('Some terminals failed; see summary.json. No full cost claimed.')
    print('Both checkers passed every selected hubcap and its local premises. Large artifacts removed; global schemas remain admitted.')
if __name__=='__main__':main()
