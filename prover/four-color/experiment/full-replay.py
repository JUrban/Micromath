#!/usr/bin/env python3
"""Replay the selected four-color challenge with the seven presentation archives.

Requires saved complete presentation proposals for degrees 5..11. It never
imports a previously checked component as an axiom: coloring, reflection,
uniform bounds and all seven presentations share one recording. This is the
large-run entry point; the full catalog run has not yet been validated locally.
"""
import argparse
import importlib.util
import json
from pathlib import Path
import re
import sys
import tempfile

HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2];BASE=ROOT/'build/four-color'
def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value)
    return value

cli=module('cli-errors')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--plans',type=Path,nargs=7,required=True,metavar='ARCHIVE',help='archives for degrees 5..11, in order')
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--target',choices=('combinatorial','geometric'))
    p.add_argument('--challenge',type=Path)
    p.add_argument('--memory-mib',type=int,default=1536)
    p.add_argument('--seconds',type=int,default=3600)
    p.add_argument('--input-budget-mib',type=int,default=2048,help='maximum total expanded presentation bytes (actual saved set needs about 1112 MiB)')
    p.add_argument('--plan-only',action='store_true',help='validate archives and report required sources; do not export proofs')
    p.add_argument('--prefix-only',action='store_true',help='build challenge.umd for later review/replay; no computational proof')
    p.add_argument('--load-prefix',type=Path,help='load the exact challenge.umd prepared by --prefix-only')
    p.add_argument('--signed-bounds',action='store_true',help='use the optimized signed-count profile (including at prefix preparation)')
    p.add_argument('--proof-window-steps',type=int,help='bounded dependency pruning while streaming; preserves symbol and slot IDs')
    p.add_argument('--input-cache',type=Path,help='retain untrusted coloring inputs for separate prefix/replay and retries')
    p.add_argument('--reuse-inputs',type=Path,help='require prepared untrusted inputs from an earlier run; allows changed producer code')
    p.add_argument('--checkpoint-dir',type=Path)
    p.add_argument('--resume',action='store_true')
    a=p.parse_args()
    if not a.plan_only and not a.target:p.error('select --target combinatorial or --target geometric')
    if (a.target=='combinatorial')!=bool(a.challenge):p.error('--target combinatorial requires --challenge FILE')
    if a.target=='combinatorial':
        if a.load_prefix:p.error('combinatorial replay uses --challenge')
        if not a.plan_only and not a.reuse_inputs:p.error('combinatorial replay requires cached inputs')
        if not (a.plan_only or a.prefix_only or a.proof_window_steps):p.error('combinatorial replay requires a positive proof window')
        cli.run([ROOT/'definitions/build-four-color-finitary-challenge','--audit-combinatorial',a.challenge])
    if min(a.memory_mib,a.seconds,a.input_budget_mib)<=0:p.error('limits must be positive')
    if a.reuse_inputs and (not a.input_cache or a.plan_only):p.error('--reuse-inputs needs --input-cache and a replay/prefix run')
    if sum((a.plan_only,a.prefix_only,bool(a.load_prefix)))>1:p.error('choose only one of --plan-only, --prefix-only, --load-prefix')
    inventory=module('run-inventory');reference=inventory.verify_reference()
    used=inventory.workspace_usage(ROOT)
    budget=a.input_budget_mib*1024**2
    if a.proof_window_steps is not None and a.proof_window_steps<=0:p.error('positive proof window required')
    if not a.plan_only and used+budget>inventory.workspace_limit():raise RuntimeError('prune artifacts or reduce the expanded input budget before replay')
    archive=module('proposal-archive');selected=set();plans=[]
    with tempfile.TemporaryDirectory(prefix='full-replay-',dir=BASE) as temporary:
        tmp=Path(temporary);inputs=[];remaining=budget
        for degree,directory in enumerate(a.plans,5):
            path=tmp/f'degree{degree}'
            plan=archive.load(directory,degree,None if a.plan_only else path,max_bytes=remaining)
            remaining-=plan['input_bytes'];inputs.append(path)
            names=plan['configuration_sources']
            if not names or any(not isinstance(v,str) or re.fullmatch(r'cf\d{3}(?:/mirror)?(?:/rotation-\d+)?',v) is None for v in names):
                raise ValueError(f'invalid source manifest for degree {degree}')
            selected.update(names)
            plans.append({key:plan[key] for key in ('degree','input_sha256','input_bytes','compressed_bytes','configuration_sources')})
        source=module('source-bound-input');cases,search=source.cases(BASE/'reference/configurations.v')
        selected.update(name for row in search for name in row['source_configs'])
        originals=sorted({name.split('/')[0] for name in selected})
        mirrors=sorted({name.split('/')[0] for name in selected if '/mirror' in name})
        if a.target=='combinatorial':
            catalog=[f'cf{i:03}' for i in range(1,634)]
            if not set(originals)<=set(catalog):raise ValueError('presentation source outside the configuration catalog')
            originals=catalog
        manifest=dict(presentations=plans,configuration_sources=sorted(selected),originals=originals,
                      mirrors=mirrors,expanded_bytes=budget-remaining,uniform_search=search,
                      reference_sha256=reference,command=[sys.executable,*sys.argv],
                      signed_bounds=a.signed_bounds,
                      proof_window_steps=a.proof_window_steps,
                      scope='Untrusted input inventory; not a checked four-color theorem')
        if a.plan_only:
            a.output.mkdir(parents=True,exist_ok=False)
            (a.output/'inputs.json').write_text(json.dumps(manifest,indent=2)+'\n')
            print(json.dumps({key:manifest[key] for key in ('originals','mirrors','expanded_bytes')},indent=2))
            return
        uniform=tmp/'uniform';source.write_uniform(uniform,source.g.p.tup(5,9,5,cases))
        command=[sys.executable,HERE/'diagram-batch.py','--four-color',*inputs,
                 '--uniform-bound',uniform,'--configurations',*originals,
                 '--seconds',str(a.seconds),'--memory-mib',str(a.memory_mib),'--output',a.output]
        command+=['--prefix-only'] if a.prefix_only else ['--pipe']
        if a.signed_bounds:command+=['--signed-bounds']
        if a.proof_window_steps:command+=['--proof-window-steps',str(a.proof_window_steps)]
        if a.input_cache:command+=['--input-cache',a.input_cache]
        if a.reuse_inputs:command+=['--reuse-inputs',a.reuse_inputs.resolve()]
        if a.checkpoint_dir:command+=['--checkpoint-dir',a.checkpoint_dir.resolve()]
        if a.resume:command+=['--resume']
        if a.load_prefix:command+=['--load-prefix',a.load_prefix]
        if a.target:command+=['--target',a.target]
        if a.challenge:command+=['--challenge',a.challenge.resolve()]
        if mirrors:command+=['--reflect-configurations',*mirrors]
        try:cli.run(command)
        finally:
            if a.output.is_dir():(a.output/'inputs.json').write_text(json.dumps(manifest,indent=2)+'\n')

if __name__=='__main__':cli.main(main)
