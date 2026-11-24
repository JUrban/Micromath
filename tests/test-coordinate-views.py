"""Bounded proof interfaces reject missing conversions; views cache exact facts."""
from pathlib import Path
import subprocess

out=Path('build/coordinate-view-tests')
out.mkdir(parents=True,exist_ok=True)

def run(args, *, error=None):
    p=subprocess.run(list(map(str,args)),capture_output=True,text=True,timeout=60)
    if error is None:
        assert p.returncode==0,(args,p.stdout,p.stderr)
        print(p.stdout,end='')
    else:
        assert p.returncode!=0 and error in p.stderr,(args,p.stdout,p.stderr)
    return p

base=out/'base.umd'
run(['./build-axioms','--universes','1',base])
run(['./build/tests/test-coordinate-view',base])
run(['./build/tests/test-coordinate-view',base,'wrong-operand'],error='bounded alignment needs')
run(['./build/tests/test-fol'])
for case,error in [
    ('bad-bounded-limit','bounded alignment needs'),
    ('bad-bounded-boundary','bounded alignment needs'),
    ('bad-bounded-guard','does not weaken or align guards'),
    ('bad-bounded-eta','bounded alignment needs'),
]:
    run(['./build/tests/test-fol',case],error=error)
print('Bounded alignment: limits, opaque boundaries, guard mismatch and invalid pair eta rejected')
