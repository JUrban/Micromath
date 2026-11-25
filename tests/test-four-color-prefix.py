"""Reload a separate experimental prefix and reject incompatible snapshots."""
import hashlib
import argparse
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'build/four-color'
DRIVER=ROOT/'prover/four-color/experiment/diagram-batch.py'
spec=importlib.util.spec_from_file_location('inventory',DRIVER.with_name('run-inventory.py'))
inventory=importlib.util.module_from_spec(spec);spec.loader.exec_module(inventory)
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--signed-bounds',action='store_true')
args=parser.parse_args()
with tempfile.TemporaryDirectory(prefix='prefix-test-',dir=BASE) as temporary:
    tmp=Path(temporary)
    # Resource cleanup is limited to generated files and preserves the exact
    # inputs needed by the later shared kernel recording.
    case=tmp/'retention';case.mkdir()
    kept=case/'input';kept.write_bytes(b'input')
    discarded=case/'search';discarded.mkdir();(discarded/'large').write_bytes(b'old search')
    stats=inventory.retain(case,(kept,))
    assert kept.read_bytes()==b'input' and stats==dict(retained_bytes=5,discarded_bytes=10)
    try:inventory.retain(case,(tmp/'outside',))
    except ValueError:pass
    else:raise AssertionError('out-of-directory retention accepted')
    pins=tmp/'pins';pins.write_text(hashlib.sha256(b'input').hexdigest()+'  input\n')
    assert inventory.verify_reference(case,pins)['input']==hashlib.sha256(b'input').hexdigest()
    kept.write_bytes(b'changed')
    try:inventory.verify_reference(case,pins)
    except ValueError:pass
    else:raise AssertionError('changed reference accepted')
    def run(output,*options,configs=('cf001','cf004'),success=True):
        command=[sys.executable,DRIVER,'--shared-only','--configurations',*configs,
                 '--output',output,*options]
        if args.signed_bounds:
            command+=['--signed-bounds','--seconds','20','--memory-mib','1024']
        p=subprocess.run(list(map(str,command)),capture_output=True,timeout=120)
        if success:
            assert p.returncode==0,(p.stdout[-1500:],p.stderr[-2500:])
            return json.loads((output/'summary.json').read_text())
        assert p.returncode!=0,p.stdout[-1500:]
        assert not list(output.rglob('*.ump'))
        log=(output/'batch.log').read_text()
        assert 'supplied experimental prefix differs' in log,log[-2000:]
    prepared=tmp/'prepared'
    r=run(prepared,'--prefix-only')
    provenance=json.loads((prepared/'run-inventory.json').read_text())
    assert 'configurations.v' in provenance['reference']
    assert provenance['binaries']['build/four-color/flip-certificate']['sha256']
    assert provenance['binaries']['build/four-color/bulk']['sha256']
    rebuild=(prepared/'rebuild-commands.txt').read_text()
    for tool in ('bulk','swap-cost','family-blocks','flip-certificate','independent-check'):
        assert 'build/four-color/'+tool in rebuild,tool
    assert 'prover/four-color/experiment/run-inventory.py' in provenance['sources']
    inputs=json.loads((prepared/'prepared-inputs.json').read_text())
    assert len(inputs)==2 and all(row['discarded_bytes']>0 for row in inputs)
    prefix=prepared/'challenge.umd';original=prefix.read_bytes()
    result_files=json.loads((prepared/'result-files.json').read_text())
    for name in ('challenge.umd','fixed.assumptions','summary.json'):
        assert result_files[name]['sha256']==inventory.digest(prepared/name)
    assert r['proven'] is False and not list(prepared.rglob('*.ump'))
    assert len((prepared/'fixed.assumptions').read_text().splitlines())==415
    loaded=run(tmp/'loaded','--pipe','--load-prefix',prefix)
    fresh=run(tmp/'fresh','--pipe')
    for output in (tmp/'loaded',tmp/'fresh'):
        repeated=json.loads((output/'prepared-inputs.json').read_text())
        assert len(repeated)==len(inputs)
        for first,second in zip(inputs,repeated):
            for key in ('configuration','inputs','cnf','retained_bytes'):
                assert first[key]==second[key],key
    for key in ('generated','exported','certificate_bytes','certificate_sha256'):
        assert loaded['shared'][key]==fresh['shared'][key],key
    for out in (tmp/'loaded',tmp/'fresh'):
        for label in ('kernel-check','independent-check'):
            assert 'challenge proven' in (out/(label+'.log')).read_text()
    assert prefix.read_bytes()==original
    corrupt=tmp/'corrupt.umd';data=bytearray(original);data[-1]^=1;corrupt.write_bytes(data)
    run(tmp/'corrupt-run','--pipe','--load-prefix',corrupt,success=False)
    run(tmp/'wrong-input','--pipe','--load-prefix',prefix,configs=('cf001',),success=False)
    assert prefix.read_bytes()==original
    (BASE/('signed-prefix-results.json' if args.signed_bounds else 'prefix-results.json')).write_text(json.dumps(dict(
        prefix_bytes=len(original),prefix_sha256=hashlib.sha256(original).hexdigest(),
        generated=loaded['shared']['generated'],exported=loaded['shared']['exported'],
        certificate_bytes=loaded['shared']['certificate_bytes'],
        both_checkers=True,byte_identical_replay=True,negative_cases=2),indent=2)+'\n')
print('Experimental prefix: actual reload, byte-identical fresh proof, both checkers; altered/incompatible snapshots rejected')
