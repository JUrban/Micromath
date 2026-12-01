#!/usr/bin/env python3
"""Server entry point: inventory, conditional bounds, prefix, or full replay.

The selected challenge is replayed through both C checkers.
"""
import argparse
import os
from pathlib import Path
import sys
import importlib.util

HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2];BASE=ROOT/'build/four-color'

def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value)
    return value

cli=module('cli-errors')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=('inventory','bounds','prefix','prove'))
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--target',choices=('combinatorial','geometric'))
    p.add_argument('--challenge',type=Path,help='supplied definitions-only finitary combinatorial challenge')
    p.add_argument('--load-prefix',type=Path)
    p.add_argument('--memory-mib',type=int,default=16384,help='per child, not total machine memory')
    p.add_argument('--seconds',type=int,default=86400,help='per preparation/replay subprocess')
    p.add_argument('--workspace-mib',type=int,default=32768,help='watchdog for sources, cached inputs and temporary files')
    p.add_argument('--proof-window-steps',type=int,default=262144,help='0 for unpruned streaming')
    p.add_argument('--proof-window-facts',type=int,default=262144,help='bounded cross-window fact sharing')
    p.add_argument('--checkpoints',action='store_true',help='retain compressed proof bytes and stage state for resuming generation')
    p.add_argument('--resume-run',type=Path,help='resume a checkpointed run; reuse its inputs and replay its saved proof prefix')
    p.add_argument('--resume-stage2-provider-fix',action='store_true',help='resume stage 2 across the audited M8 provider fix')
    p.add_argument('--checkpoint-dir',type=Path,help='checkpoint location override, e.g. after moving a run to another checkout')
    p.add_argument('--check-inputs',action='store_true',help='check required files and cached sizes, then exit without generation or creating output')
    p.add_argument('--input-cache',type=Path,default=BASE/'server-input-cache')
    p.add_argument('--reuse-inputs',type=Path,help='reuse all hash-checked untrusted inputs from this run, even after code fixes; never regenerate missing inputs')
    a=p.parse_args()
    if a.mode in ('prefix','prove') and not a.target:p.error('select --target combinatorial or --target geometric')
    if (a.target=='combinatorial')!=bool(a.challenge):p.error('--target combinatorial requires --challenge FILE')
    if a.target=='combinatorial' and (a.load_prefix or a.mode=='bounds'):p.error('combinatorial replay takes a clean challenge, with no experimental prefix')
    if min(a.memory_mib,a.seconds,a.workspace_mib)<=0 or a.proof_window_steps<0:p.error('invalid resource limit')
    if a.load_prefix and a.mode!='prove':p.error('--load-prefix requires prove')
    if a.reuse_inputs and a.mode not in ('prefix','prove'):p.error('--reuse-inputs requires prefix or prove')
    if a.proof_window_facts<0:p.error('invalid fact cache limit')
    if (a.checkpoints or a.resume_run) and (a.mode!='prove' or not a.proof_window_steps):p.error('checkpoints require prove with proof windows')
    if a.checkpoint_dir and not (a.checkpoints or a.resume_run):p.error('--checkpoint-dir requires --checkpoints or --resume-run')
    if a.resume_stage2_provider_fix and not (a.resume_run and a.target=='combinatorial'):
        p.error('--resume-stage2-provider-fix requires a combinatorial --resume-run')
    if a.resume_run:
        if a.reuse_inputs:p.error('--resume-run already selects the input run')
        a.reuse_inputs=a.resume_run
        if a.checkpoint_dir:checkpoint_dir=a.checkpoint_dir.resolve()
        elif (a.resume_run/'checkpoints/latest.json').is_file():
            checkpoint_dir=(a.resume_run/'checkpoints').resolve()
        else:
            pointer=a.resume_run/'checkpoint-location.json'
            if not pointer.is_file():p.error(f'no checkpoint pointer at {pointer}; use --checkpoint-dir or --reuse-inputs')
            checkpoint_dir=Path(module('server-preflight').read_json(pointer)['directory'])
    else:checkpoint_dir=a.output.resolve()/'checkpoints'
    if a.checkpoint_dir:checkpoint_dir=a.checkpoint_dir.resolve()
    if a.target=='combinatorial' and a.mode in ('prefix','prove') and not a.reuse_inputs:
        p.error('combinatorial replay requires --reuse-inputs or --resume-run')
    if a.target=='combinatorial' and a.mode=='prove' and not a.proof_window_steps:
        p.error('combinatorial replay requires a positive proof window')
    if a.output.exists():p.error(f'output directory already exists: {a.output}; choose a new output directory')
    count=module('server-preflight').check(ROOT,a.mode,reuse=a.reuse_inputs,cache=a.input_cache,
        checkpoint=checkpoint_dir if a.checkpoints or a.resume_run else None,
        resume=bool(a.resume_run),load_prefix=a.load_prefix,target=a.target,challenge=a.challenge,
        stage2_provider_fix=a.resume_stage2_provider_fix)
    if a.check_inputs:
        if a.target=='combinatorial':
            print(f'Finitary challenge and seven archives audited; {count} prepared native configurations validated. No output created.')
        else:
            print(f'Server inputs present; {count} prepared configurations checked. Content hashes are verified during replay. No output created.')
        return
    env=dict(os.environ,MM4CT_WORKSPACE_MIB=str(a.workspace_mib),MM4CT_COLLECT_TEMPORARIES='1')
    env.pop('MICROMATH_PROOF_WINDOW_STEPS',None)
    env['MICROMATH_PROOF_WINDOW_FACTS']=str(a.proof_window_facts)
    common=['--signed-bounds','--memory-mib',str(a.memory_mib),'--seconds',str(a.seconds)]
    if a.proof_window_steps:common+=['--proof-window-steps',str(a.proof_window_steps)]
    plans=[BASE/f'degree{n}-archive' for n in range(5,12)]
    if a.mode=='bounds':
        a.output.mkdir(parents=True,exist_ok=False)
        for n,plan in enumerate(plans,5):
            cmd=[sys.executable,HERE/'presentation-replay.py','--degree',str(n),'--from-plan',plan,
                 '--pipe','--output',a.output/f'degree{n}',*common]
            cli.run(cmd,env=env,cwd=ROOT)
        return
    cmd=[sys.executable,HERE/'full-replay.py','--plans',*plans,'--output',a.output,
         '--input-cache',a.input_cache,*common]
    if a.mode=='inventory':cmd+=['--plan-only']
    if a.mode=='prefix':cmd+=['--prefix-only']
    if a.target:cmd+=['--target',a.target]
    if a.challenge:cmd+=['--challenge',a.challenge.resolve()]
    if a.load_prefix:cmd+=['--load-prefix',a.load_prefix.resolve()]
    if a.reuse_inputs:cmd+=['--reuse-inputs',a.reuse_inputs.resolve()]
    if a.checkpoints or a.resume_run:cmd+=['--checkpoint-dir',checkpoint_dir]
    if a.resume_run:cmd+=['--resume']
    if a.resume_stage2_provider_fix:cmd+=['--resume-stage2-provider-fix']
    cli.run(cmd,env=env,cwd=ROOT)

if __name__=='__main__':cli.main(main)
