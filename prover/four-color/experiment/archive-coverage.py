#!/usr/bin/env python3
"""Audit every saved presentation without generating or storing a proof.

The native audit checks hint arithmetic, indices, child boxes and compiler
preconditions. It does NOT certify quizzes, graph facts, or the final theorem.
"""
import argparse
import importlib.util
import json
from pathlib import Path
import resource
import subprocess
import tempfile
import time

HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2];BASE=ROOT/'build/four-color'
def module(name):
    s=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m

def table_data(lb):
    rules,names=lb.d.load_catalog(ROOT/'definitions/four-color/discharge-catalog.c')
    rules=lb.d.symmetrize([rules[n] for n in names])
    return [lb.p.tup(n,[lb.aligned(lb.d.source(rules,n),n,[i]) for i in range(n)],
                     [lb.aligned(lb.d.target(rules,n),n,[i]) for i in range(n)]) for n in range(5,12)]

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--plans',type=Path,nargs=7,default=[BASE/f'degree{n}-archive' for n in range(5,12)])
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--seconds',type=int,default=20,help='per degree')
    p.add_argument('--degrees',type=int,nargs='+',choices=range(5,12),default=list(range(5,12)))
    a=p.parse_args();a.output.mkdir(parents=True,exist_ok=False)
    lb=module('local-bound-input');inventory=module('run-inventory')
    tables=table_data(lb)
    report=dict(scope=__doc__,reference=inventory.verify_reference(),degrees=[],complete=False)
    def save():(a.output/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
    def limits():resource.setrlimit(resource.RLIMIT_AS,(1024**3,)*2)
    with tempfile.TemporaryDirectory(prefix='archive-audit-',dir=BASE) as tmp:
        path=Path(tmp)/'tables';path.write_text(lb.p.encode(tables))
        report['tables_sha256']=inventory.digest(path)
        for degree in a.degrees:
            plan=a.plans[degree-5];packed=plan/'presentation.gz'
            row=dict(degree=degree,archive_sha256=inventory.digest(packed),passed=False)
            report['degrees'].append(row);start=time.monotonic()
            with (a.output/f'degree{degree}.gzip.log').open('wb') as log:
                source=subprocess.Popen(['gzip','-dc',packed],stdout=subprocess.PIPE,stderr=log,preexec_fn=limits)
                try:
                    result=subprocess.run([BASE/'archive-audit',path],stdin=source.stdout,capture_output=True,
                                          timeout=a.seconds,preexec_fn=limits)
                    source.stdout.close()
                    if result.returncode:raise RuntimeError(result.stderr.decode()[-3000:])
                    if source.wait(timeout=1):raise RuntimeError('gzip failed')
                    row.update(json.loads(result.stdout));row['passed']=True
                except (RuntimeError,subprocess.TimeoutExpired) as e:row['error']=str(e)
                finally:
                    source.stdout.close()
                    if source.poll() is None:source.kill()
                    source.wait()
            row['wall_seconds']=time.monotonic()-start;save();print(json.dumps(row),flush=True)
    report['complete']=all(r['passed'] for r in report['degrees'])
    report['totals']={k:sum(r.get(k,0) for r in report['degrees']) for k in ('hubcaps','bounds','local_nodes')}
    save()
    if not report['complete']:raise SystemExit(1)

if __name__=='__main__':main()
