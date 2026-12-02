#!/usr/bin/env python3
"""Prepare untrusted server inputs or run the selected proof replay.

The selected challenge is replayed through both C checkers.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
import multiprocessing
from pathlib import Path
import signal
import sys
import importlib.util
import tempfile

HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2];BASE=ROOT/'build/four-color'

def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value)
    return value

cli=module('cli-errors')


def prepare_archive(task):
    degree, args, env = task
    archive = module('proposal-archive')
    runner = module('flip-survey')
    destination = BASE / f'degree{degree}-archive'
    if destination.exists():
        plan = archive.load(destination, degree, None, max_bytes=2048 * 1024**2)
    else:
        print(f'Preparing the degree {degree} input archive', flush=True)
        with tempfile.TemporaryDirectory(prefix=f'prepare-degree{degree}-', dir=BASE) as temp:
            candidate = Path(temp) / 'archive'
            command = [sys.executable, HERE / 'degree-replay.py', '--plan-only',
                       '--degree', degree, '--search-seconds', args.seconds, '--output', candidate]
            runner.timed(command, BASE / f'prepare-degree{degree}', args.memory_mib, args.seconds, env=env)
            plan = archive.load(candidate, degree, None, max_bytes=2048 * 1024**2)
            candidate.rename(destination)
    print(f'Degree {degree} input archive verified', flush=True)
    return plan['input_bytes']


def archive_worker_signals():
    # Unwind timed() on cancellation so it reaps the proposal process group.
    def terminate(signum, _frame):
        raise SystemExit(128 + signum)
    signal.signal(signal.SIGINT, signal.SIG_IGN)
    signal.signal(signal.SIGTERM, terminate)


def prepare(args, env):
    inventory = module('run-inventory')
    with inventory.workspace_guard(limit_bytes=args.workspace_mib * 1024**2):
        tasks = [(degree, args, env) for degree in range(5, 12)]
        if args.jobs == 1:
            sizes = list(map(prepare_archive, tasks))
        else:
            pool = multiprocessing.get_context('spawn').Pool(
                min(args.jobs, len(tasks)), initializer=archive_worker_signals)
            try:
                sizes = list(pool.imap_unordered(prepare_archive, tasks))
            except BaseException:
                pool.terminate()
                raise
            else:
                pool.close()
            finally:
                pool.join()
        if sum(sizes) > 2048 * 1024**2:
            raise ValueError('degree archives exceed the 2048 MiB total expanded input budget')
    configurations = [f'cf{i:03}' for i in range(1, 634)]
    cli.run([sys.executable, HERE / 'diagram-batch.py', '--prepare-inputs-only',
             '--configurations', *configurations, '--input-cache', args.input_cache,
             '--output', args.output, '--jobs', args.jobs, '--seconds', args.seconds,
             '--memory-mib', args.memory_mib], env=env, cwd=ROOT)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=('prepare','inventory','bounds','prefix','prove'))
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--target',choices=('combinatorial','topological','geometric'))
    p.add_argument('--challenge',type=Path,help='supplied definitions-only ordinary challenge')
    p.add_argument('--load-prefix',type=Path)
    p.add_argument('--memory-mib',type=int,default=16384,help='per child, not total machine memory')
    p.add_argument('--seconds',type=int,default=86400,help='per preparation/replay subprocess')
    p.add_argument('--jobs',type=int,default=1,help='parallel input preparation or independent bounds proofs')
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
    if a.mode=='prepare' and (a.target or a.challenge or a.check_inputs):
        p.error('prepare takes an output directory, cache path and resource options')
    ordinary=a.target in ('combinatorial','topological')
    if a.mode in ('prefix','prove') and not a.target:p.error('select a four-color target')
    if ordinary!=bool(a.challenge):p.error('ordinary replay requires --challenge FILE')
    if ordinary and (a.load_prefix or a.mode=='bounds'):p.error('ordinary replay takes a clean challenge')
    if min(a.memory_mib,a.seconds,a.workspace_mib,a.jobs)<=0 or a.proof_window_steps<0:p.error('invalid resource limit')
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
    if ordinary and a.mode in ('prefix','prove') and not a.reuse_inputs:
        p.error('ordinary replay requires --reuse-inputs or --resume-run')
    if ordinary and a.mode=='prove' and not a.proof_window_steps:
        p.error('ordinary replay requires a positive proof window')
    if a.output.exists():p.error(f'output directory already exists: {a.output}; choose a new output directory')
    count=module('server-preflight').check(ROOT,a.mode,reuse=a.reuse_inputs,cache=a.input_cache,
        checkpoint=checkpoint_dir if a.checkpoints or a.resume_run else None,
        resume=bool(a.resume_run),load_prefix=a.load_prefix,target=a.target,challenge=a.challenge,
        stage2_provider_fix=a.resume_stage2_provider_fix,
        window_steps=a.proof_window_steps,window_facts=a.proof_window_facts)
    if a.check_inputs:
        if ordinary:
            print(f'{a.target.capitalize()} challenge and seven archives audited; {count} prepared native configurations validated. No output created.')
        else:
            print(f'Server inputs present; {count} prepared configurations checked. Content hashes are verified during replay. No output created.')
        return
    env=dict(os.environ,MM4CT_WORKSPACE_MIB=str(a.workspace_mib),MM4CT_COLLECT_TEMPORARIES='1')
    env.pop('MICROMATH_PROOF_WINDOW_STEPS',None)
    env['MICROMATH_PROOF_WINDOW_FACTS']=str(a.proof_window_facts)
    if a.mode=='prepare':
        prepare(a,env)
        return
    common=['--signed-bounds','--memory-mib',str(a.memory_mib),'--seconds',str(a.seconds)]
    if a.proof_window_steps:common+=['--proof-window-steps',str(a.proof_window_steps)]
    plans=[BASE/f'degree{n}-archive' for n in range(5,12)]
    if a.mode=='bounds':
        a.output.mkdir(parents=True,exist_ok=False)
        def prove_bound(task):
            n,plan=task
            cmd=[sys.executable,HERE/'presentation-replay.py','--degree',str(n),'--from-plan',plan,
                 '--pipe','--output',a.output/f'degree{n}',*common]
            cli.run(cmd,env=env,cwd=ROOT)
        if a.jobs==1:
            for task in enumerate(plans,5):prove_bound(task)
        else:
            pool=ThreadPoolExecutor(max_workers=min(a.jobs,len(plans)))
            try:
                for _ in pool.map(prove_bound,enumerate(plans,5)):pass
            finally:
                pool.shutdown(cancel_futures=True)
        return
    cmd=[sys.executable,HERE/'full-replay.py','--plans',*plans,'--output',a.output,
         '--input-cache',a.input_cache,'--jobs',str(a.jobs),*common]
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
