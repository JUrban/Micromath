"""Optional larger integration: range splits, mirrors and multi-edge sources.

This is deliberately separate from make check: it streams roughly 0.9 GB and
takes a few minutes. It never saves that certificate on disk.
"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'build/four-color'
with tempfile.TemporaryDirectory(prefix='degree6-check-',dir=BASE) as temporary:
    out=Path(temporary)/'checked'
    result=subprocess.run([sys.executable,ROOT/'prover/four-color/experiment/degree-replay.py',
        '--degree','6','--pipe','--memory-mib','1536','--seconds','300','--output',out],
        capture_output=True,timeout=900)
    assert result.returncode==0,(result.stdout[-2000:],result.stderr[-3000:])
    report=json.loads((out/'summary.json').read_text());proof=report['shared']
    assert report['degree']==6 and proof['graphs']==20
    assert 'cf004' in report['configuration_sources'] # selected below a range split
    assert proof['assembly']['catalog_sources']==34 and proof['admissions']==190
    assert proof['reflections']['cases']==14 and proof['exclusion_consumer']['queries']==32
    assert proof['streamed'] and proof['generated']==proof['exported']
    assert proof['exported']<60000000 and proof['certificate_bytes']<1000000000
    for name in ('kernel-check','independent-check'):
        assert proof['checks'][name]['exit']==0
        assert 'challenge proven' in (out/(name+'.log')).read_text()
    assert not list(out.rglob('*.ump')) and not list(out.rglob('*.umd'))
    (BASE/'degree6-assembly-results.json').write_text(json.dumps(report,indent=2)+'\n')
print('Degree 6: complete presentation, 20 live exclusions, 14 reflections, both streamed checks; no stored certificate')
