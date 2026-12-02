"""Producer interruption/resume with full replay in both unchanged checkers.

Uses two small catalog inputs; --inputs reuses existing preparation.
"""
import argparse
import importlib.util
import json
import os
import subprocess
import sys
from pathlib import Path
import tempfile

ROOT=Path(__file__).resolve().parents[1]
HERE=ROOT/'prover/four-color/experiment'
def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--inputs',type=Path,help='cache identity directory containing cf001 and cf004')
    p.add_argument('--seconds',type=int,default=60)
    p.add_argument('--recursive-prefix',action='store_true',help='build checkpoint with the old fold schedule, resume with the iterative schedule')
    a=p.parse_args();stream=module('stream-check');journal=module('checkpoint-journal')
    with tempfile.TemporaryDirectory(prefix='checkpoint-test-',dir=ROOT/'build/four-color') as temp:
        root=Path(temp);manifest=root/'manifest'
        if a.inputs:inputs=a.inputs.resolve()
        else:
            cache=root/'inputs';prepared=root/'prepared'
            command=[sys.executable,HERE/'diagram-batch.py','--shared-only','--prefix-only',
                     '--configurations','cf001','cf004','--input-cache',cache,'--output',prepared]
            r=subprocess.run(list(map(str,command)),capture_output=True,timeout=a.seconds)
            assert r.returncode==0,r.stderr[-2000:]
            inputs=next(cache.iterdir())
        manifest.write_text(''.join(' '.join(str(inputs/case/part) for part in ('witness','diagram','lrat','structure'))+'\n' for case in ('cf001','cf004')))
        for facts in (0,4096,262144):
            cp=root/f'checkpoint-{facts}'
            env=dict(os.environ,UM4CT_COLLECT_TEMPORARIES='1',MICROMATH_PROOF_WINDOW_STEPS='8192',
                     MICROMATH_PROOF_WINDOW_FACTS=str(facts),UM4CT_STOP_AFTER_CHECKPOINT='1')
            if a.recursive_prefix:env['UM4CT_RECURSIVE_FOLDS']='1'
            def run(label,resume=False):
                out=root/label;out.mkdir();prefix=out/'batch'
                cmd=[ROOT/'build/four-color/flip-certificate','--batch-exclusions',manifest,prefix,'--raw']
                try:return stream.run(cmd,prefix,out,2048,a.seconds,env=env,checkpoint_dir=cp,resume=resume,identity={'facts':facts})
                except Exception as error:
                    if 'batch failed (75)' not in str(error):print((out/'batch.log').read_text()[-4000:])
                    raise
            try:run(f'interrupted-{facts}')
            except RuntimeError as error:
                assert 'batch failed (75)' in str(error),error
            else:raise AssertionError('producer did not stop at checkpoint')
            latest=json.loads((cp/'latest.json').read_text());assert latest['stage']==1
            env.pop('UM4CT_STOP_AFTER_CHECKPOINT')
            if a.recursive_prefix:env.pop('UM4CT_RECURSIVE_FOLDS')
            result=run(f'resumed-{facts}',True)
            assert result['checks']['kernel-check']['exit']==result['checks']['independent-check']['exit']==0
            log=(root/f'resumed-{facts}'/'batch.log').read_text()
            assert 'Resumed checkpoint stage 1' in log and 'Experimental diagram contradiction proven' not in log
            # Validation rejects incompatible inputs and damaged producer state.
            try:journal.Journal(cp,resume=True,identity={'facts':facts+1})
            except ValueError as error:assert 'settings changed' in str(error)
            else:raise AssertionError('accepted changed inputs')
            state=cp/latest['state_files'][0]['name']
            with state.open('ab') as f:f.write(b'bad')
            try:journal.Journal(cp,resume=True,identity={'facts':facts})
            except ValueError as error:assert 'missing or changed' in str(error)
            else:raise AssertionError('accepted corrupt state')
            print(f'checkpoint facts={facts}: resumed and independently checked {result["certificate_bytes"]:,} bytes',flush=True)
if __name__=='__main__':main()
