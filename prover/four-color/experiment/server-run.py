#!/usr/bin/env python3
"""Server entry point: inventory, conditional bounds, prefix, or full replay.

No proof is trusted from an earlier run. The final proof is regenerated under
the fixed mathematical prefix and streamed to both independent checkers.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2];BASE=ROOT/'build/four-color'

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=('inventory','bounds','prefix','prove'))
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--load-prefix',type=Path)
    p.add_argument('--memory-mib',type=int,default=16384,help='per child, not total machine memory')
    p.add_argument('--seconds',type=int,default=86400,help='per preparation/replay subprocess')
    p.add_argument('--workspace-mib',type=int,default=32768,help='watchdog for sources, cached inputs and temporary files')
    p.add_argument('--proof-window-steps',type=int,default=262144,help='0 for unpruned streaming')
    p.add_argument('--proof-window-facts',type=int,default=262144,help='bounded cross-window fact sharing')
    p.add_argument('--checkpoints',action='store_true',help='retain compressed proof bytes and stage state for resuming generation')
    p.add_argument('--resume-run',type=Path,help='resume a checkpointed run; reuse its inputs and replay its saved proof prefix')
    p.add_argument('--input-cache',type=Path,default=BASE/'server-input-cache')
    p.add_argument('--reuse-inputs',type=Path,help='reuse all hash-checked untrusted inputs from this run, even after code fixes; never regenerate missing inputs')
    a=p.parse_args()
    if min(a.memory_mib,a.seconds,a.workspace_mib)<=0 or a.proof_window_steps<0:p.error('invalid resource limit')
    if a.load_prefix and a.mode!='prove':p.error('--load-prefix requires prove')
    if a.reuse_inputs and a.mode not in ('prefix','prove'):p.error('--reuse-inputs requires prefix or prove')
    if a.proof_window_facts<0:p.error('invalid fact cache limit')
    if (a.checkpoints or a.resume_run) and (a.mode!='prove' or not a.proof_window_steps):p.error('checkpoints require prove with proof windows')
    if a.resume_run:
        if a.reuse_inputs:p.error('--resume-run already selects the input run')
        a.reuse_inputs=a.resume_run
        pointer=a.resume_run/'checkpoint-location.json'
        if not pointer.is_file():p.error('this run has no proof checkpoint; use --reuse-inputs')
        import json
        checkpoint_dir=Path(json.loads(pointer.read_text())['directory'])
    else:checkpoint_dir=a.output.resolve()/'checkpoints'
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
            subprocess.run(list(map(str,cmd)),env=env,cwd=ROOT,check=True)
        return
    cmd=[sys.executable,HERE/'full-replay.py','--plans',*plans,'--output',a.output,
         '--input-cache',a.input_cache,*common]
    if a.mode=='inventory':cmd+=['--plan-only']
    if a.mode=='prefix':cmd+=['--prefix-only']
    if a.load_prefix:cmd+=['--load-prefix',a.load_prefix.resolve()]
    if a.reuse_inputs:cmd+=['--reuse-inputs',a.reuse_inputs.resolve()]
    if a.checkpoints or a.resume_run:cmd+=['--checkpoint-dir',checkpoint_dir]
    if a.resume_run:cmd+=['--resume']
    subprocess.run(list(map(str,cmd)),env=env,cwd=ROOT,check=True)

if __name__=='__main__':main()
