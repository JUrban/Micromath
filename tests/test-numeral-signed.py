"""Signed numeral calculation still reuses the nonnegative arithmetic engine."""
from pathlib import Path
import random
import subprocess
import tempfile


def run(*args):
    result = subprocess.run(list(map(str,args)), capture_output=True)
    assert result.returncode == 0, (args,result.stdout,result.stderr)
    return result


with tempfile.TemporaryDirectory(prefix='signed-numerals-') as tmp:
    root = Path(tmp)
    base = root/'base.umd'
    run('./build-axioms','--fragment','finitary',base)
    random = random.Random(29)
    pairs = [(a,b) for a in range(-8,9) for b in range(-8,9)]
    pairs += [(random.randrange(-10**30,10**30),random.randrange(-10**30,10**30)) for _ in range(2)]
    for multiply in (False,True):
        cases,challenge,proof = (root/n for n in ('cases.txt','challenge.umd','solution.ump'))
        cases.write_text(''.join(f'{a} {b} {a*b if multiply else a+b}\n' for a,b in pairs))
        options = ['--signed']+(['--mul'] if multiply else [])
        run('./build/tests/test-numeral-add','build',base,cases,challenge,*options)
        result = run('./build/tests/test-numeral-add','prove',challenge,cases,proof,*options)
        assert run('./check-solution',challenge,proof).stdout == b'challenge proven\n'
        print(('multiply' if multiply else 'add'), result.stderr.decode().strip())
