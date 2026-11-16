#!/usr/bin/env python3
"""Recheck saved translations without rerunning Vampire or Isinglass.

Freeze executables per run; preserve the original campaign and independently
check each successful raw certificate. Resource caps apply per single-core job.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import signal
import threading
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location('campaign', ROOT/'tptp/full-campaign.py')
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source', type=Path, default=ROOT/'build/tptp/full-casc-2026-11-09')
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--jobs', type=int, default=16)
    p.add_argument('--memory-mib', type=int, default=6144)
    p.add_argument('--timeout', type=int, default=120)
    p.add_argument('--proof-depth', type=int, default=4096)
    p.add_argument('--stack-mib', type=int, default=64)
    p.add_argument('--output-mib', type=int, default=2048)
    p.add_argument('--cpu-start', type=int, default=0)
    p.add_argument('--names', type=Path)
    p.add_argument('--all-translated', action='store_true')
    a = p.parse_args()
    signal.signal(signal.SIGINT, lambda *_: c.STOP.set())
    signal.signal(signal.SIGTERM, lambda *_: c.STOP.set())
    assert 0 < a.jobs <= 56 and a.jobs*a.memory_mib <= 114688
    a.output = a.output.resolve()
    a.output.mkdir(parents=True, exist_ok=False)
    c.atomic(a.output/'configuration.json', {k:str(v) if isinstance(v,Path) else v for k,v in vars(a).items()})
    tool = a.output/'tools'
    tool.mkdir()
    for name, src in [('prove-ir', ROOT/'tptp/prove-ir'),
                      ('build-challenge', ROOT/'tptp/build-challenge'),
                      ('check-solution', ROOT/'check-solution')]:
        shutil.copy2(src, tool/name)
    c.atomic(a.output/'binaries.json', {x.name:c.digest(x) for x in tool.iterdir()})
    wanted = set(a.names.read_text().splitlines()) if a.names else None
    rows = []
    for f in sorted((a.source/'cases').glob('*/result.json')):
        row = json.loads(f.read_text())
        if wanted is not None:
            selected = row['name'] in wanted
        else:
            selected = row['outcome'].startswith('micromath-') or (a.all_translated and row['outcome']=='checked')
        if selected:
            rows.append(row)
    args = SimpleNamespace(output=a.output, output_mib=a.output_mib, vampire=Path.home()/'vampire/build/vampire')
    runner = c.Campaign(args, tool)
    available=sorted(os.sched_getaffinity(0))[a.cpu_start:a.cpu_start+a.jobs]
    assert len(available)==a.jobs
    cpus = iter(available)
    lock = threading.Lock()
    def init():
        with lock:
            c.LOCAL.cpu = next(cpus)
    def case(row):
        d = a.output/row['name']
        d.mkdir()
        result = dict(name=row['name'], previous=row['outcome'])
        commands = [('import', [tool/'build-challenge', '--include', Path.home()/'TPTP',
                                a.source/'axioms.umd', row['path'], d/'challenge.umd']),
                    ('replay', ['prlimit', f'--stack={a.stack_mib*1024**2}', '--', tool/'prove-ir', d/'challenge.umd',
                                a.source/'cases'/row['name']/row['selected_mode']/'isinglass.out',
                                d/'solution.ump', '--raw', '--costs', f'--proof-depth={a.proof_depth}']),
                    ('check', [tool/'check-solution', d/'challenge.umd', d/'solution.ump'])]
        result['outcome'] = 'checked'
        for stage, command in commands:
            result[stage] = data = runner.stage(d, stage, command, a.timeout, a.memory_mib)
            if data['exit']:
                result['outcome'] = c.failure_stage(stage, data)
                break
        if result['outcome']=='checked':
            result['steps'] = {k:int(v) for k,v in re.findall(r'(Preparation|Replay|Certificate): (\d+)', (d/'replay.err').read_text())}
            result['certificate_sha256'] = c.digest(d/'solution.ump')
            (d/'solution.ump').unlink()
            (d/'challenge.umd').unlink()
        c.atomic(d/'result.json', result)
        return result
    results = []
    with ThreadPoolExecutor(a.jobs, initializer=init) as pool:
        futures = [pool.submit(case, row) for row in rows]
        for future in as_completed(futures):
            results.append(future.result())
            if len(results)%25==0 or len(results)==len(rows):
                counts = dict(c.Counter(r['outcome'] for r in results))
                print(len(results), '/', len(rows), counts, flush=True)
                c.atomic(a.output/'summary.json', dict(completed=len(results), total=len(rows), outcomes=counts))
    c.atomic(a.output/'report.json', results)


if __name__=='__main__':
    main()
