"""One checked recording reuses generated interfaces across graph contexts."""
import json
import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'build/four-color'

with tempfile.TemporaryDirectory(prefix='sharing-', dir=BASE) as tmp:
    tmp = Path(tmp)
    output = tmp / 'comparison'
    run = subprocess.run(
        [sys.executable, ROOT / 'prover/four-color/experiment/diagram-batch.py',
         '--wheel', '--output', output], cwd=ROOT, capture_output=True, timeout=90)
    assert run.returncode == 0, (run.stdout[-4000:], run.stderr[-4000:])
    r = json.loads((output / 'summary.json').read_text())
    shared = r['shared']
    assert shared['graphs'] == 2 and shared['admissions'] == 0
    assert shared['rule_hits'] > 0 and shared['count_hits'] > 0
    assert all(r['saved'][k] > 0 for k in ('generated', 'exported', 'certificate_bytes'))
    assert all(g['exported'] is None for g in shared['per_graph'])
    assert shared['per_graph'][1]['count_library_steps'] == 0
    assert shared['per_graph'][1]['flip_library_steps'] == 0
    assert shared['per_graph'][0]['sufficient']['constructor_preparation'] > 0
    assert shared['per_graph'][1]['sufficient']['constructor_preparation'] == 0
    for graph in shared['per_graph']:
        retention=graph['retention']
        assert retention['private_recipe_references']>0
        assert 0<retention['reserved_before']-retention['reserved_after']<=retention['private_recipe_references']
    first, second = (g['diagram'] for g in shared['per_graph'])
    assert first['selected_input'] and second['selected_input']
    # The semantic context law is proved once; later graphs only instantiate
    # it. Predicate evaluation itself remains a per-diagram checked operation.
    assert first['selection_prepare_calls'] > 1000
    assert second['selection_prepare_calls'] < 100
    for log in ('kernel-check.log', 'independent-check.log'):
        assert 'challenge proven' in (output / log).read_text()
    # Reject an incomplete last row instead of silently proving a prefix.
    manifest = tmp / 'incomplete'
    manifest.write_text('witness bundle\n')
    bad = subprocess.run([BASE / 'flip-certificate', '--batch', manifest,
                          tmp / 'bad'], capture_output=True, timeout=10)
    assert bad.returncode != 0 and b'complete batch manifest row' in bad.stderr
    spec=importlib.util.spec_from_file_location('stream_check',ROOT/'prover/four-color/experiment/stream-check.py')
    stream=importlib.util.module_from_spec(spec);spec.loader.exec_module(stream)
    # Failure before the writer opens its FIFO must neither hang nor leave a
    # live process/FIFO. The common deadline also covers the startup handshake.
    for label,command,seconds,expected in (
        ('failed',[BASE/'flip-certificate','--batch',manifest,tmp/'failed'],10,RuntimeError),
        ('timeout',['sleep','10'],.05,TimeoutError)):
        logs=tmp/(label+'-logs');logs.mkdir()
        try:stream.run(command,tmp/label,logs,256,seconds)
        except expected:pass
        else:raise AssertionError('stream startup failure accepted: '+label)
        assert not (tmp/(label+'.ump')).exists()
        assert not (tmp/'challenge.umd').is_symlink()
        usage=json.loads((logs/'stream-resources.json').read_text())
        assert not usage['successful'] and usage['certificate_bytes']==0
        assert usage['processes']['batch']['exit']!=0
        assert usage['processes']['batch']['peak_rss_kib']>0
        progress=json.loads((logs/'stream-progress.json').read_text())
        assert progress['state']=='failed' and not progress['checked']
        assert progress['certificate_bytes_read']==0
        assert progress['processes']['batch']['state']=='exited'
    # A one-leaf batch must publish the exclusion after catalog bookkeeping;
    # returning the cached theorem alone leaves a helper as the last step.
    single_raw=None
    for mode in ('pruned','raw','pipe'):
        output=tmp/('single-'+mode)
        command=[sys.executable,ROOT/'prover/four-color/experiment/diagram-batch.py',
                 '--shared-only','--configurations','cf001','--output',output]
        if mode=='raw':command+=['--raw']
        if mode=='pipe':command+=['--pipe']
        run=subprocess.run(command,cwd=ROOT,capture_output=True,timeout=90)
        assert run.returncode==0,(run.stdout[-2000:],run.stderr[-3000:])
        shared=json.loads((output/'summary.json').read_text())['shared']
        assert shared['graphs']==1 and shared['admissions']==10
        assert shared['assembly']['catalog_sources']==1
        if mode=='raw':single_raw=shared
        if mode=='pipe':
            for key in ('generated','exported','certificate_bytes','certificate_sha256'):
                assert shared[key]==single_raw[key],key
            progress=json.loads((output/'stream-progress.json').read_text())
            assert progress['state']=='succeeded' and progress['checked']
            assert progress['certificate_bytes_read']==shared['certificate_bytes']
            assert set(progress['processes'])=={'batch','kernel-check','independent-check'}
            assert all(row['exit']==0 and row['peak_rss_kib']>0 for row in progress['processes'].values())
        for log in ('kernel-check.log','independent-check.log'):
            assert 'challenge proven' in (output/log).read_text()
    # Distinct semantic sources plus their mirrors use one fixed reflection
    # interface. Both raw and pruned exports must end at the same four facts.
    raw_result=None
    for mode in ('pruned','raw','pipe'):
        output=tmp/('mirrored-'+mode)
        command=[sys.executable,ROOT/'prover/four-color/experiment/diagram-batch.py',
                 '--shared-only','--configurations','cf001','cf004',
                 '--reflect-configurations','cf001','cf004','--output',output]
        if mode=='raw':command+=['--raw']
        if mode=='pipe':command+=['--pipe']
        run=subprocess.run(command,cwd=ROOT,capture_output=True,timeout=90)
        assert run.returncode==0,(run.stdout[-2000:],run.stderr[-3000:])
        result=json.loads((output/'summary.json').read_text());shared=result['shared']
        assert shared['graphs']==2 and shared['admissions']==11
        assert shared['assembly']['catalog_sources']==4
        assert shared['reflections']['cases']==2 and shared['reflections']['admissions']==1
        assert shared['reflection_consumer']['queries']==2
        assert result['separate'] is None
        if mode=='raw':raw_result=shared
        if mode=='pipe':
            assert shared['streamed']
            for key in ('generated','exported','certificate_bytes','certificate_sha256'):
                assert shared[key]==raw_result[key],key
        for log in ('kernel-check.log','independent-check.log'):
            assert 'challenge proven' in (output/log).read_text()
print('Shared diagram interfaces: one conjunction, both checkers, reused rules, '
      'single and mirrored semantic sources, raw/pruned exports, fixed global admissions and incomplete-manifest rejection passed')
