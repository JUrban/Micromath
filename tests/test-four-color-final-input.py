"""The real final entry point rejects a missing/replaced degree before export."""
import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile
ROOT=Path(__file__).resolve().parents[1];HERE=ROOT/'prover/four-color/experiment';BASE=ROOT/'build/four-color'
def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
with tempfile.TemporaryDirectory(prefix='final-input-test-',dir=BASE) as temporary:
    tmp=Path(temporary);typed=module('typed-presentation-input');scope=module('presentation-scope-input')
    case,_=typed.build_case(typed.read_reference(BASE/'reference/present5.v'),typed.g.catalog_quizzes(BASE/'reference/configurations.v'),
                           reference_base=True,flat_ranges=True,pivot_strategy='terminal')
    presentation=tmp/'degree5';scope.write(presentation,[case])
    source=module('source-bound-input');cases,_=source.cases(BASE/'reference/configurations.v')
    uniform=tmp/'uniform';source.write_uniform(uniform,source.g.p.tup(5,9,5,cases))
    output=tmp/'rejected'
    command=[sys.executable,HERE/'diagram-batch.py','--four-color',*([presentation]*7),
             '--uniform-bound',uniform,'--configurations','cf001','cf002','cf005',
             '--output',output,'--seconds','120','--memory-mib','1536']
    result=subprocess.run(list(map(str,command)),capture_output=True,timeout=150)
    assert result.returncode!=0,(result.stdout[-2000:],result.stderr[-2000:])
    log=(output/'batch.log').read_text()
    assert 'final presentation root has wrong degree, multiple roots or retained hypotheses at degree 6' in log,log[-3000:]
    assert not list(tmp.rglob('*.ump')) and not list(tmp.rglob('*.umd'))
print('Full exporter rejects a substituted degree root before snapshot/recording; no component admissions')
