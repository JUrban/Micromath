"""All actual degree-5 sources and all presentation commands, in one proof."""
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'build/four-color'
HERE=ROOT/'prover/four-color/experiment'
with tempfile.TemporaryDirectory(prefix='degree-assembly-test-',dir=BASE) as temporary:
    tmp=Path(temporary);output=tmp/'checked'
    p=subprocess.run([sys.executable,HERE/'degree-replay.py','--degree','5','--output',output],
                     capture_output=True,timeout=120)
    assert p.returncode==0,(p.stdout[-3000:],p.stderr[-3000:])
    report=json.loads((output/'summary.json').read_text());proof=report['shared']
    assert report['degree']==5 and report['configuration_sources']==['cf001','cf002','cf005']
    assert proof['graphs']==3 and proof['admissions']==175
    assert proof['assembly']['catalog_sources']==3 and proof['assembly']['fixed_assumptions']==176
    inventory=(output/'presentation.assumptions').read_text()
    assert 'scoped-presentation-induction' not in inventory
    assert 'presentation semantic step' in inventory
    assert proof['exclusion_consumer']['queries']==3
    assert proof['exclusion_consumer']['closure_calls']<1000
    # Includes the now-proved M2 library. Same current definitions with table
    # induction: 4,341,613 generated / 2,587,996 exported; direct: 4,336,377 /
    # 2,578,112. The old pre-M2 bounds excluded that mathematical preparation.
    assert proof['generated']<4500000 and proof['exported']<2700000,proof
    for log in ['kernel-check.log','independent-check.log']:
        assert 'challenge proven' in (output/log).read_text()
    # Omit an actual required exclusion. A fully valid presentation and valid
    # other coloring proofs cannot close this obligation by catalog identity.
    spec=importlib.util.spec_from_file_location('degree',HERE/'degree-replay.py')
    degree=importlib.util.module_from_spec(spec);spec.loader.exec_module(degree)
    typed=degree.module('typed-presentation-input');scope=degree.module('presentation-scope-input')
    # Reducible leaves can themselves split into multiple source matches.
    # Source reporting must recurse into BOTH branches, including mirrors.
    leaf=lambda name:('match',name,None)
    nested=('split',0,0,5,0,leaf('cf006/mirror'),leaf('cf007'))
    plan=('split',0,0,5,0,leaf('cf005'),nested)
    assert typed.range_plan_sources(plan)=={'cf005','cf006/mirror','cf007'}
    assert degree.sources({'source':None,'source_configs':sorted(typed.range_plan_sources(plan))})==typed.range_plan_sources(plan)
    root=typed.read_reference(BASE/'reference/present5.v')
    case,_=typed.build_case(root,typed.g.catalog_quizzes(BASE/'reference/configurations.v'),reference_base=True,flat_ranges=True,pivot_strategy='terminal')
    presentation=tmp/'presentation';scope.write(presentation,[case])
    missing=tmp/'missing'
    p=subprocess.run([sys.executable,HERE/'diagram-batch.py','--presentation',presentation,
                      '--configurations','cf001','cf002','--output',missing],capture_output=True,timeout=120)
    assert p.returncode!=0
    assert 'missing proved configuration exclusion for actual source' in (missing/'batch.log').read_text()
    # Compact reports remain; generated snapshots and certificates do not.
    assert not list(tmp.rglob('*.ump')) and not list(tmp.rglob('*.umd'))
    (BASE/'degree5-assembly-results.json').write_text(json.dumps({
        'generated':proof['generated'],'exported':proof['exported'],'bytes':proof['certificate_bytes'],
        'assembly':proof['assembly'],'consumer':proof['exclusion_consumer'],
        'missing_source_rejected':True},indent=2)+'\n')
print('Complete degree-5 assembly: cf001/cf002/cf005, both checkers, fixed mathematical interfaces, missing source rejected; temporary certificates removed')
