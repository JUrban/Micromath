"""Saved host proposals remain inert, bounded, and independently replayed."""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parents[1]
HERE=ROOT/'prover/four-color/experiment'
BASE=ROOT/'build/four-color'
PROOF_ENV=dict(os.environ)
PROOF_ENV.setdefault('UM4CT_PROOF_SECONDS','90')
def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value)
    return value

archive=module('proposal-archive')
degree=module('degree-replay')
typed=module('typed-presentation-input')
scope=module('presentation-scope-input')

with tempfile.TemporaryDirectory(prefix='archive-test-',dir=BASE) as temporary:
    tmp=Path(temporary)
    root=typed.read_reference(BASE/'reference/present5.v')
    case,search=typed.build_case(root,typed.g.catalog_quizzes(BASE/'reference/configurations.v'),
                                reference_base=True,flat_ranges=True,pivot_strategy='terminal')
    selected=sorted(degree.sources(search))
    plan=tmp/'plan';report=archive.save(plan,5,case,selected,search)
    original=tmp/'original';scope.write(original,[case])
    restored=tmp/'restored';assert archive.load(plan,5,restored)==report
    assert restored.read_bytes().split()==original.read_bytes().split()
    assert b's' in restored.read_bytes().split() # canonical source-table marker
    assert report['compressed_bytes']<report['input_bytes']
    # Whole degree-7/8 roots exceed the former 4096-node fixture cap.
    large=(7,[(i,0) for i in range(5300)])
    large_plan=tmp/'large-plan';archive.save(large_plan,7,large,['cf001'],[])
    large_output=tmp/'large';archive.load(large_plan,7,large_output)
    assert b'n 5299 ' in large_output.read_bytes()
    def rejected(change,*,degree=5,limit=1024**3):
        candidate=dict(report);candidate.update(change)
        (plan/'plan.json').write_text(json.dumps(candidate))
        output=tmp/'bad'
        try:archive.load(plan,degree,output,max_bytes=limit)
        except (ValueError,KeyError):pass
        else:raise AssertionError('invalid archive accepted')
        assert not output.exists()
    rejected({'input_sha256':'0'*64})
    rejected({'input_bytes':report['input_bytes']+1})
    rejected({'version':0})
    rejected({},degree=6)
    rejected({'degree':6},degree=6) # actual root contradicts manifest
    rejected({},limit=32)
    (plan/'plan.json').write_text(json.dumps(report))
    existing=tmp/'existing';existing.write_text('preserve me')
    try:archive.load(plan,5,existing)
    except FileExistsError:pass
    else:raise AssertionError('overwrote existing file')
    assert existing.read_text()=='preserve me'
    packed=(plan/'presentation.gz').read_bytes()
    (plan/'presentation.gz').write_bytes(packed[:len(packed)//2])
    truncated=tmp/'truncated'
    try:archive.load(plan,5,truncated)
    except (EOFError,OSError,ValueError):pass
    else:raise AssertionError('truncated gzip accepted')
    assert not truncated.exists()
    (plan/'presentation.gz').write_bytes(packed)
    wrong=tmp/'wrong-full'
    p=subprocess.run([sys.executable,HERE/'full-replay.py','--plans',*([plan]*7),
                      '--plan-only','--output',wrong],capture_output=True,timeout=30)
    assert p.returncode!=0 and b'version/degree mismatch' in p.stderr
    assert not wrong.exists()
    # Inventory mode deliberately does not claim a theorem: tiny synthetic
    # proposals exercise all seven archive slots without the expensive search.
    plans=[plan]
    for n in range(6,12):
        tiny=tmp/f'inventory-{n}'
        archive.save(tiny,n,(n,[]),['cf001/mirror'],[])
        plans.append(tiny)
    listing=tmp/'full-inventory'
    p=subprocess.run([sys.executable,HERE/'full-replay.py','--plans',*plans,
                      '--plan-only','--output',listing],capture_output=True,timeout=30)
    assert p.returncode==0,(p.stdout[-1000:],p.stderr[-2000:])
    info=json.loads((listing/'inputs.json').read_text())
    assert [row['degree'] for row in info['presentations']]==list(range(5,12))
    assert 'cf001' in info['mirrors']
    assert set(info['mirrors'])<=set(info['originals'])
    assert 'not a checked' in info['scope'] and len(list(listing.iterdir()))==1
    assert info['reference_sha256']['configurations.v']
    presentation_runs=[]
    for mode in ('file','pipe'):
        output=tmp/('presentation-'+mode)
        command=[sys.executable,HERE/'presentation-replay.py','--degree','5',
                 '--from-plan',plan,'--output',output]
        if mode=='pipe':command+=['--pipe']
        p=subprocess.run(command,capture_output=True,timeout=180,env=PROOF_ENV)
        assert p.returncode==0,(p.stdout[-1500:],p.stderr[-2000:])
        checked=json.loads((output/'summary.json').read_text())
        assert checked['streamed']==(mode=='pipe')
        assert checked['scope'].startswith('Configuration exclusions imply no positive-charge hub'), checked['scope']
        presentation_runs.append(checked)
    for key in ('generated','exported','certificate_bytes','certificate_sha256','snapshot_sha256'):
        assert presentation_runs[0][key]==presentation_runs[1][key],key
    output=tmp/'checked'
    p=subprocess.run([sys.executable,HERE/'degree-replay.py','--degree','5',
                      '--from-plan',plan,'--output',output,'--pipe'],
                     capture_output=True,timeout=180,env=PROOF_ENV)
    assert p.returncode==0,(p.stdout[-3000:],p.stderr[-3000:])
    result=json.loads((output/'summary.json').read_text())
    assert result['configuration_sources']==selected, result['configuration_sources']
    # This experimental replay has ten fixed presentation assumptions. The
    # signed production fixture checks the same degree with an empty inventory.
    assert result['shared']['admissions']==10, result['shared']['admissions']
    assert result['shared']['streamed']
    for log in ('kernel-check.log','independent-check.log'):
        assert 'challenge proven' in (output/log).read_text()
    assert not list(tmp.rglob('*.ump')) and not list(tmp.rglob('*.umd'))
    (BASE/'proposal-archive-results.json').write_text(json.dumps({
        'degree':5,'archive':report['compressed_bytes'],'input':report['input_bytes'],
        'generated':result['shared']['generated'],'exported':result['shared']['exported'],
        'certificate_bytes':result['shared']['certificate_bytes'],
        'negative_cases':9,'both_checkers':True,
        'presentation_stream_steps':presentation_runs[1]['exported'],
        'presentation_stream_bytes':presentation_runs[1]['certificate_bytes'],
        'presentation_stream_byte_identical':True},indent=2)+'\n')
print('Presentation archive: exact tokens, bounded corruption checks, degree-5 replay in both kernels')
