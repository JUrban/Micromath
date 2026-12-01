"""Retry a failed proof from its retained input, with current source/binaries.

The input is the dump handed to the failed prover, never its partially written
output. The ordinary proof-dev path builds and checks the new certificate.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]

def main(argv):
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('run',type=Path)
    p.add_argument('--output',type=Path)
    p.add_argument('--no-build',action='store_true')
    p.add_argument('--debug',action='store_true')
    p.add_argument('--profile',action='store_true')
    p.add_argument('--timeout',type=float,default=300)
    p.add_argument('--show',action='store_true',help='print the command without running it')
    a=p.parse_args(argv)
    try:
        report=json.loads((a.run/'report.json').read_text())
        r=report.get('retry')
        if not r:raise ValueError('run has no retained failed-proof input; retry the original command')
        source=Path(r['state'])
        h=hashlib.sha256()
        with source.open('rb') as f:
            for block in iter(lambda:f.read(1024*1024),b''):h.update(block)
        if h.hexdigest()!=r['input_sha256']:raise ValueError('failed-proof input changed since the run')
        command=[sys.executable,str(ROOT/'tools/proof-dev.py'),r['family'],r['challenge'],
                 '--state',str(source),'--base',r['base'],'--timeout',str(a.timeout)]
        flags=r.get('flags',[])
        if any(flag not in ('--no-cache','--no-recipes') for flag in flags):
            raise ValueError('unsupported recorded proof flag')
        command+=flags
        if a.profile or r.get('profile'):command+=['--profile']
        if a.no_build:command+=['--no-build']
        if a.debug:command+=['--debug']
        if a.output:command+=['--output',str(a.output)]
    except (OSError,ValueError,KeyError,TypeError) as e:
        p.error(str(e))
    if a.show:
        import shlex
        print(shlex.join(command));return 0
    return subprocess.run(command,cwd=ROOT).returncode
