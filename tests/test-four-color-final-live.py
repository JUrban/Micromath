"""Use the real final producer with a degree prefix and actual uniform bound.

Unprocessed degrees remain explicit challenge premises, never admitted facts.
This exercises the same final path without a full large catalog replay.
"""
import argparse
import contextlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
ROOT=Path(__file__).resolve().parents[1];HERE=ROOT/'prover/four-color/experiment';BASE=ROOT/'build/four-color'
def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--degree-count',type=int,choices=(1,2),default=1,
                    help='2 also tests collection and theorem reuse between complete degree roots')
parser.add_argument('--seconds',type=int)
parser.add_argument('--memory-mib',type=int)
parser.add_argument('--signed-bounds',action='store_true')
parser.add_argument('--checkpoints',action='store_true',help='interrupt at the cap and degree boundaries, then resume with both checkers')
args=parser.parse_args()
seconds=args.seconds or (300 if args.degree_count==1 else 900)
memory=args.memory_mib or (1536 if args.degree_count==1 else 2048)
debug_dir=os.environ.get('UM4CT_CHECKPOINT_TEST_DIR')
if debug_dir:Path(debug_dir).mkdir(parents=True,exist_ok=False)
with (contextlib.nullcontext(debug_dir) if debug_dir else tempfile.TemporaryDirectory(prefix='final-live-test-',dir=BASE)) as temporary:
    tmp=Path(temporary);typed=module('typed-presentation-input');scope=module('presentation-scope-input')
    selected=set();presentations=[];degree_module=module('degree-replay')
    quizzes=typed.g.catalog_quizzes(BASE/'reference/configurations.v')
    for degree in range(5,5+args.degree_count):
        case,search=typed.build_case(typed.read_reference(BASE/f'reference/present{degree}.v'),quizzes,
                                    reference_base=True,flat_ranges=True,pivot_strategy='terminal')
        selected.update(degree_module.sources(search))
        presentation=tmp/f'degree{degree}';scope.write(presentation,[case]);presentations.append(presentation)
    source=module('source-bound-input');cases,search=source.cases(BASE/'reference/configurations.v')
    selected.update(name for row in search for name in row['source_configs'])
    originals=sorted({name.split('/')[0] for name in selected})
    mirrors=sorted({name.split('/')[0] for name in selected if '/mirror' in name})
    uniform=tmp/'uniform';source.write_uniform(uniform,source.g.p.tup(5,9,5,cases))
    output=tmp/'checked'
    command=[sys.executable,HERE/'diagram-batch.py','--four-color-prefix',*presentations,
             '--uniform-bound',uniform,'--configurations',*originals,
             '--reflect-configurations',*mirrors,'--pipe','--output',output,'--seconds',str(seconds),'--memory-mib',str(memory),
             '--input-cache',tmp/'input-cache']
    if args.signed_bounds:command+=['--signed-bounds']
    prepared=tmp/'prepared'
    prepare=list(command);prepare[prepare.index('--pipe')]='--prefix-only'
    prepare[prepare.index('--output')+1]=prepared
    result=subprocess.run(list(map(str,prepare)),capture_output=True,timeout=seconds+156)
    assert result.returncode==0,(result.stdout[-1500:],result.stderr[-2000:])
    initial=json.loads((prepared/'summary.json').read_text())
    assert initial['proven'] is False and not list(prepared.rglob('*.ump'))
    command+=['--load-prefix',prepared/'challenge.umd']
    if args.checkpoints:
        cp=tmp/'checkpoints';command+=['--checkpoint-dir',cp,'--proof-window-steps','65536']
        for stage in (3,4):
            command[command.index('--output')+1]=tmp/f'interrupted-{stage}'
            stopped=subprocess.run(list(map(str,command)),capture_output=True,timeout=seconds+156,
                env=dict(os.environ,UM4CT_STOP_AFTER_CHECKPOINT=str(stage),MICROMATH_PROOF_WINDOW_FACTS='4096'))
            stopped_out=Path(command[command.index('--output')+1])
            log=(stopped_out/'batch.log').read_text() if (stopped_out/'batch.log').exists() else ''
            assert stopped.returncode and 'Checkpoint committed stage '+str(stage) in log,(stopped.stderr[-2000:],log[-4000:])
            assert json.loads((cp/'latest.json').read_text())['stage']==stage
            if '--resume' not in command:command+=['--resume']
        command[command.index('--output')+1]=output
        os.environ['MICROMATH_PROOF_WINDOW_FACTS']='4096'
    result=subprocess.run(list(map(str,command)),capture_output=True,timeout=seconds+156)
    assert result.returncode==0,(result.stdout[-2000:],result.stderr[-3000:],(output/'batch.log').read_text()[-4000:] if (output/'batch.log').exists() else '')
    report=json.loads((output/'summary.json').read_text());shared=report['shared']
    prefix_assumptions=(prepared/'fixed.assumptions').read_bytes()
    assert (output/'fixed.assumptions').read_bytes()==prefix_assumptions
    assert shared['admissions']==len(prefix_assumptions.splitlines())
    if not args.signed_bounds:assert shared['admissions']==33,shared['admissions']
    assert len(shared['degrees'])==args.degree_count
    assert shared['remaining_degrees']==list(range(5+args.degree_count,12))
    assert 'Conditional' in report['scope'] and shared['streamed']
    replay_limit=25000000 if args.degree_count==1 else 100000000
    if not args.checkpoints:
        library=[row['candidate']['occurrence_library'] for row in shared['per_graph']]
        assert all(row['combined_global_admissions']==0 for row in shared['per_graph'])
        assert 0 < library[0] < 35000000 and not any(library[1:]),library
        assert shared['generated']-library[0]<replay_limit,shared['generated']
    else:
        assert shared['generated']<replay_limit+35000000,shared['generated']
    assert shared['assembly']['final_calls']<5000,shared['assembly']
    assert shared['assembly']['minimality_preparation_calls']>0,shared['assembly']
    for log in ('kernel-check.log','independent-check.log'):
        assert 'challenge proven' in (output/log).read_text()
    assert (output/'challenge.umd').is_file()
    assert shared['challenge_sha256']==initial['challenge_sha256']
    assert shared['loaded_prefix']==str(prepared/'challenge.umd')
    assumptions=(output/'final.assumptions').read_text().splitlines()
    assert len(assumptions)==6 and all(not row.startswith('minimality-reduction ') for row in assumptions)
    assert not list(tmp.rglob('*.ump'))
    report['test_options']={key:os.environ.get(key) for key in
                            ('UM4CT_COLLECT_TEMPORARIES','UM4CT_KEEP_COLOR_STATE')}
    report['test_degree_count']=args.degree_count
    name='final-live-results.json' if args.degree_count==1 else 'final-live-two-degrees-results.json'
    Path(os.environ.get('UM4CT_TEST_REPORT',BASE/name)).write_text(json.dumps(report,indent=2)+'\n')
print(f'Live final assembly: actual coloring/reflection, {args.degree_count} degree roots and uniform cap; both checkers; degrees {5+args.degree_count}..11 retained explicitly')
