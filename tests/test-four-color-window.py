"""Matched real coloring/reflection replay: raw vs bounded-window slicing."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parents[1];BASE=ROOT/'build/four-color'
DRIVER=ROOT/'prover/four-color/experiment/diagram-batch.py'
rows=[]
with tempfile.TemporaryDirectory(prefix='window-integration-',dir=BASE) as tmp:
    root=Path(tmp);cache=root/'inputs'
    env=dict(os.environ,MM4CT_KERNEL_CALL_BUDGET='6000000',MM4CT_COLLECT_TEMPORARIES='1')
    env.pop('MICROMATH_PROOF_WINDOW_STEPS',None)
    for window,facts in ((None,0),(4096,0),(65536,0),(262144,0),(262144,262144)):
        env['MICROMATH_PROOF_WINDOW_FACTS']=str(facts)
        out=root/(str(window)+('-facts' if facts else ''))
        cmd=[sys.executable,DRIVER,'--configurations','cf001','cf004',
             '--reflect-configurations','cf001','--shared-only','--pipe',
             '--signed-bounds','--input-cache',cache,'--output',out,
             '--seconds','20','--memory-mib','1024']
        if window:cmd+=['--proof-window-steps',str(window)]
        r=subprocess.run(list(map(str,cmd)),capture_output=True,timeout=60,env=env)
        assert r.returncode==0,(r.stdout[-1500:],r.stderr[-2000:],
            (out/'batch.log').read_text()[-3000:] if (out/'batch.log').exists() else '')
        report=json.loads((out/'summary.json').read_text());v=report['shared']
        for key in ('kernel-check','independent-check'):
            assert 'challenge proven' in (out/(key+'.log')).read_text()
        prepared=json.loads((out/'prepared-inputs.json').read_text())
        if window:assert all(p['cache_hit'] for p in prepared)
        rows.append(dict(window_steps=window,window_facts=facts,**{k:v[k] for k in
            ('generated','exported','certificate_bytes','certificate_sha256','challenge_sha256','resources')}))
    assert all(r['generated']==rows[0]['generated'] and r['challenge_sha256']==rows[0]['challenge_sha256'] for r in rows)
    assert all(r['exported']<rows[0]['exported'] and r['certificate_bytes']<rows[0]['certificate_bytes'] for r in rows[1:])
    assert rows[-1]['exported']<rows[-2]['exported']
    assert rows[-1]['certificate_bytes']<rows[-2]['certificate_bytes']
    # Explicit old-run reuse follows the same checked pipeline and copies no
    # theorem state. Missing inputs must fail rather than redo expensive search.
    cmd[cmd.index('--output')+1]=root/'reuse'
    cmd+=['--reuse-inputs',root/'None']
    r=subprocess.run(list(map(str,cmd)),capture_output=True,timeout=60,env=env)
    assert r.returncode==0,(r.stdout[-1500:],r.stderr[-2000:])
    reused=json.loads((root/'reuse'/'summary.json').read_text())['shared']
    assert reused['certificate_sha256']==rows[-1]['certificate_sha256']
    assert all(p['cache_hit'] for p in json.loads((root/'reuse'/'prepared-inputs.json').read_text()))
    entry=next(cache.glob('*/cf004'));hidden=entry.with_name('cf004-hidden');entry.rename(hidden)
    cmd[cmd.index('--output')+1]=root/'missing'
    r=subprocess.run(list(map(str,cmd)),capture_output=True,timeout=60,env=env)
    assert r.returncode and b'refusing to regenerate' in r.stderr,r.stderr
    hidden.rename(entry)
    # Corruption must be caught at cache read, not silently regenerated.
    source=next(cache.glob('*/cf001/lrat'));source.write_bytes(source.read_bytes()+b'corrupt')
    cmd[cmd.index('--output')+1]=root/'corrupt'
    r=subprocess.run(list(map(str,cmd)),capture_output=True,timeout=60,env=env)
    assert r.returncode and b'input cache content mismatch' in r.stderr,r.stderr
(BASE/'window-integration.json').write_text(json.dumps(dict(scope=__doc__,runs=rows,corrupt_cache_rejected=True),indent=2)+'\n')
print(json.dumps(rows,indent=2))
