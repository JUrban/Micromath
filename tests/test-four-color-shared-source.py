"""Bounded real coloring -> guarded-bound integration, with both checkers.

No source fact is imported as an assumption. The coloring prover establishes
SC_CHECK; the bound compiler must reuse it after coloring. Artifacts are removed.
"""
import importlib.util
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'build/four-color'
HERE=ROOT/'prover/four-color/experiment'
spec=importlib.util.spec_from_file_location('guarded',HERE/'guarded-bound-input.py')
guarded=importlib.util.module_from_spec(spec);spec.loader.exec_module(guarded)
parser=argparse.ArgumentParser()
parser.add_argument('--compare',action='store_true',help='also check identical inputs without shared source facts')
parser.add_argument('--signed-bounds',action='store_true',help='exercise the explicit optimized profile through the live coloring consumer')
args=parser.parse_args()
if args.compare and args.signed_bounds:parser.error('the signed profile clears comparison overrides; choose one test')
with tempfile.TemporaryDirectory(prefix='shared-source-',dir=BASE) as temporary:
    d=Path(temporary);bound=d/'bound';case,_=guarded.first_case()
    guarded.write(bound,[case])
    command=[sys.executable,HERE/'diagram-batch.py','--configurations','cf001',
             '--bound',bound,'--output',d/'checked','--seconds','20' if args.signed_bounds else '25','--memory-mib','1024']
    if args.signed_bounds:command+=['--signed-bounds']
    result=subprocess.run(list(map(str,command)),capture_output=True,timeout=60,
                          env=dict(os.environ,UM4CT_SEMANTIC_BOUNDS='1'))
    assert result.returncode==0,(result.returncode,result.stdout[-1500:],result.stderr[-2000:])
    report=json.loads((d/'checked/summary.json').read_text())
    costs=report['cases'][0]['bound_sources']
    assert costs['source_checks']==0 and costs['structural_calls']==0,costs
    assert costs['source_reuses']+costs['shared_readback_hits']>0,costs
    if args.compare:
        baseline_command=list(command)
        baseline_command[baseline_command.index('--output')+1]=d/'baseline'
        baseline=subprocess.run(list(map(str,baseline_command)),capture_output=True,timeout=60,
            env=dict(os.environ,UM4CT_SEMANTIC_BOUNDS='1',UM4CT_NO_SHARED_READBACKS='1'))
        assert baseline.returncode==0,(baseline.returncode,baseline.stdout[-1500:],baseline.stderr[-2000:])
        before=json.loads((d/'baseline/summary.json').read_text())
        assert before['cases'][0]['inputs']==report['cases'][0]['inputs']
        assert before['cases'][0]['bound_sources']['structural_calls']>0
        report['without_sharing']=before
    if args.signed_bounds:assert report['signed_bounds']
    (BASE/('signed-source-integration.json' if args.signed_bounds else 'shared-source-integration.json')).write_text(json.dumps(report,indent=2)+'\n')
print('Actual cf001 coloring and guarded bound checked; temporary artifacts removed.')
