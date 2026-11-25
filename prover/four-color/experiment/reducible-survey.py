#!/usr/bin/env python3
"""Check every explicit Reducible leaf in bounded, independently replayed batches.

This is leaf coverage, not a proof of intervening Hubcap/Similar branches or
full unavoidability. Fixed mathematical schemas remain admitted.
"""
import argparse
import json
import gzip
import hashlib
from collections import Counter
from pathlib import Path
import subprocess
import time
import importlib.util
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('replay',HERE/'presentation-replay.py');replay=importlib.util.module_from_spec(spec);spec.loader.exec_module(replay)
t=replay.module('typed-presentation-input')

def source_groups(nodes,ranges,batch_size):
    """Group independent leaf consumers; names never establish source identity.

    A source key hashes its serialized map data, including reflection/contract.
    This only chooses input order; the prover shares actual kernel nodes/facts.
    Greedily minimize added sources, then prefer overlap and frequent sources.
    """
    keys={}
    def sources(plan):
        if plan[0]=='match':
            data=t.f(t.f(plan[2])[0])[0]
            # Keep the object alive through plans, so identity is a safe memo
            # key for hashing, not a criterion for mathematical identification.
            k=id(data)
            if k not in keys:keys[k]=hashlib.sha256(t.g.p.encode(data).encode()).hexdigest()
            return frozenset([keys[k]])
        return sources(plan[5])|sources(plan[6])
    pending=[(n,sources(ranges.plan(n['part']))) for n in nodes]
    freq=Counter(s for _,ss in pending for s in ss);batches=[]
    while pending:
        batch=[];used=set()
        while pending and len(batch)<batch_size:
            i=min(range(len(pending)),key=lambda i:(len(pending[i][1]-used),-len(pending[i][1]&used),
                  -sum(freq[s] for s in pending[i][1]),pending[i][0]['line']))
            n,ss=pending.pop(i);batch.append(n);used.update(ss)
            freq.subtract(ss)
        batches.append(batch)
    return batches

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--reference',type=Path,default=replay.BASE/'reference/present7.v')
    p.add_argument('--catalog',type=Path,default=replay.BASE/'reference/configurations.v')
    p.add_argument('--reference-order',action='store_true',help='Comparison: batch in reference order instead of sharing source maps')
    p.add_argument('--only-ranges',action='store_true',help='Only leaves needing complementary degree cases')
    p.add_argument('--batch-size',type=int,default=8)
    p.add_argument('--limit',type=int,default=4096)
    p.add_argument('--legacy',action='store_true')
    p.add_argument('--optimized',action='store_true')
    p.add_argument('--typed-ranges',action='store_true',help='Comparison: retain typed interval refinements')
    p.add_argument('--reference-base',action='store_true',help='Retain each leaf\'s broader reference forcing premise')
    a=p.parse_args()
    if not 1<=a.batch_size<=16 or not 1<=a.limit<=4096:p.error('batch size must be 1..16; limit 1..4096')
    a.scoped=True;a.keep_cache=False
    out=a.output.resolve();out.mkdir(parents=True,exist_ok=False)
    survey_start=time.monotonic();start=survey_start;qs=t.g.catalog_quizzes(a.catalog);ranges=t.RangeMatchSearch(qs,node_limit=16384)
    nodes=[n for n in t.walk(t.read_reference(a.reference)) if n['kind']=='match']
    proposals=[];selected=[]
    for n in nodes:
        plan=ranges.plan(n['part']);size=t.range_plan_size(plan)
        proposals.append(dict(line=n['line'],proof_nodes=size))
        if not a.only_ranges or size>1:selected.append(n)
    preparation=time.monotonic()-start
    report=dict(scope=__doc__,batch_size=a.batch_size,reference_base=a.reference_base,typed_ranges=a.typed_ranges,raw_export=not a.optimized,direct=not a.legacy,reference_sha256=replay.runner.digest(a.reference),catalog_sha256=replay.runner.digest(a.catalog),
                leaf_count=len(nodes),selected=len(selected),limit=a.limit,proposal_seconds=preparation,
                proposals=proposals,completed=0,generated=0,exported=0,certificate_bytes=0,batches=[])
    path=out/'summary.json';path.write_text(json.dumps(report,indent=2)+'\n')
    chosen=selected[:a.limit];inventory=None
    batches=([chosen[i:i+a.batch_size] for i in range(0,len(chosen),a.batch_size)] if a.reference_order
             else source_groups(chosen,ranges,a.batch_size))
    assert sorted(n['line'] for b in batches for n in b)==sorted(n['line'] for n in chosen)
    report['batch_order']='reference' if a.reference_order else 'shared-sources'
    for number,batch in enumerate(batches):
        if int(subprocess.check_output(['du','-s',replay.ROOT],text=True).split()[0])*1024>4*1024**3:
            raise RuntimeError('prune workspace before next bounded batch')
        cases=[];search=[];start=time.monotonic()
        for n in batch:
            case,info=t.build_case(n,qs,ranges=ranges,reference_base=a.reference_base,flat_ranges=not a.typed_ranges)
            cases.append(case);search.extend(info)
        d=out/f'batch-{number:03d}';d.mkdir()
        r=replay.check_cases(cases,search,d,a,reference_subtree=[n['line'] for n in batch],proposal_seconds=time.monotonic()-start)
        # gzip headers have timestamps; compare the actual fixed schema inventory.
        with gzip.open(d/'assumptions.txt.gz','rb') as stream:inv=stream.read()
        if inventory is None:inventory=inv
        if inv!=inventory:raise RuntimeError('input-dependent schema inventory')
        report['completed']+=len(batch)
        for key in ['generated','exported','certificate_bytes']:report[key]+=r[key]
        report['batches'].append(dict(directory=d.name,lines=[n['line'] for n in batch],
                                      **{key:r[key] for key in ['generated','exported','certificate_bytes','resources','slots','input_sha256']}))
        report['complete']=report['completed']==report['selected']
        path.write_text(json.dumps(report,indent=2)+'\n')
        print(f'{report["completed"]}/{len(selected)} leaves checked: {report["exported"]:,} steps / {report["certificate_bytes"]:,} bytes',flush=True)
    report['wall_seconds']=time.monotonic()-survey_start
    path.write_text(json.dumps(report,indent=2)+'\n')
    print('Both checkers passed every completed leaf. Large artifacts removed; global schemas remain admitted.')
if __name__=='__main__':main()
