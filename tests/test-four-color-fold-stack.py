"""Long prefix folds use bounded stack and the same kernel recurrence proofs."""
import importlib.util
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import tempfile
import time

ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'build/four-color'
spec=importlib.util.spec_from_file_location('source',ROOT/'prover/four-color/experiment/structure-input.py')
source=importlib.util.module_from_spec(spec);spec.loader.exec_module(source)

def limits():
    resource.setrlimit(resource.RLIMIT_STACK,(8*1024**2,)*2)
    resource.setrlimit(resource.RLIMIT_AS,(1536*1024**2,)*2)
    resource.setrlimit(resource.RLIMIT_FSIZE,(128*1024**2,)*2)
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))

def run(args,**kwargs):
    return subprocess.run(list(map(str,args)),capture_output=True,timeout=30,
                          preexec_fn=limits,**kwargs)

results=[]
with tempfile.TemporaryDirectory(prefix='fold-stack-',dir=BASE) as temporary:
    d=Path(temporary)
    words=(ROOT/'prover/four-color/data/cf001.config').read_text().split();n=int(words[2])
    graph=source.source.maps.configuration(words[3+n:-1],list(map(int,words[3:3+n])),with_map=True)
    source.write(d/'input',source.orbit_witnesses(source.sparse_witnesses(source.witnesses(graph))))
    baseline=None
    for length,recursive in ((128,True),(128,False),(4096,True),(4096,False)):
        env={k:v for k,v in os.environ.items() if not k.startswith(('MM4CT_','MICROMATH_PROOF_WINDOW_'))}
        if recursive:env['MM4CT_RECURSIVE_FOLDS']='1'
        if length==4096:env['MM4CT_NATIVE_DEPTH_LIMIT']='512'
        prefix=d/'case'
        started=time.monotonic()
        process=run([BASE/'structure-certificate',d/'input',prefix,'--indexed-orbits',
                     '--fold-benchmark',length],env=env)
        generation_seconds=time.monotonic()-started
        if length==4096 and recursive:
            assert process.returncode==1 and b'native depth budget' in process.stderr,process.stderr[-3000:]
            print('Recursive control: long fold exceeds depth 512 (caught before stack overflow).',flush=True)
            continue
        assert process.returncode==0,process.stderr[-3000:]
        dump=prefix.with_suffix('.umd');proof=prefix.with_suffix('.ump')
        checked=run([ROOT/'check-solution',dump,proof])
        assert checked.returncode==0 and b'challenge proven' in checked.stdout,checked.stderr
        shutil.copyfile(dump,d/'challenge.umd')
        with proof.open('rb') as stream:
            checked=run([BASE/'independent-check'],cwd=d,stdin=stream)
        assert checked.returncode==0 and b'challenge proven' in checked.stdout,checked.stderr
        report=json.loads(prefix.with_suffix('.json').read_text())
        row=dict(length=length,recursive=recursive,
                 generated=report['generated'],exported=report['exported'],
                 benchmark_calls=report['benchmark_calls'],bytes=proof.stat().st_size,
                 generation_seconds=generation_seconds)
        if recursive:baseline=row
        elif length==128:
            assert row['benchmark_calls']==baseline['benchmark_calls'],(baseline,row)
            assert row['generated']==baseline['generated'],(baseline,row)
            assert row['exported']==baseline['exported'],(baseline,row)
        results.append(row);print(json.dumps(row),flush=True)
(BASE/'fold-stack-regression.json').write_text(json.dumps(results,indent=2)+'\n')
print('Boolean true/false and counting folds passed raw replay in both kernels; long fold passed on an 8 MiB stack.')
