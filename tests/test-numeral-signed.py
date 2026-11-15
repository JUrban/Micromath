"""Signed numeral calculation still reuses the nonnegative arithmetic engine."""
from pathlib import Path
import random
import re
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
    pairs = [(17,-3),(-17,3),(3,-17),(-3,17)] + [(a,b) for a in range(-17,18) for b in range(-17,18)]
    pairs += [(random.randrange(-10**30,10**30),random.randrange(-10**30,10**30)) for _ in range(2)]
    for multiply in (False,True):
        cases,challenge,proof = (root/n for n in ('cases.txt','challenge.umd','solution.ump'))
        cases.write_text(''.join(f'{a} {b} {a*b if multiply else a+b}\n' for a,b in pairs))
        options = ['--signed']+(['--mul'] if multiply else [])
        run('./build/tests/test-numeral-add','build',base,cases,challenge,*options)
        result = run('./build/tests/test-numeral-add','prove',challenge,cases,proof,*options)
        assert run('./check-solution',challenge,proof).stdout == b'challenge proven\n'
        print(('multiply' if multiply else 'add'), result.stderr.decode().strip())
        # Repeated signed operands, including both endpoints; large result
        # magnitudes still belong in the small-operand cache.
        small = [(a,b) for a,b in pairs if abs(a)<=16 and abs(b)<=16]
        cases.write_text(''.join(f'{a} {b} {a*b if multiply else a+b}\n' for a,b in small)*2)
        run('./build/tests/test-numeral-add','build',base,cases,challenge,*options)
        saved=root/'saved.umd'
        fresh=run('./build/tests/test-numeral-add','prove',challenge,cases,proof,*options,'--save',saved)
        assert run('./check-solution',challenge,proof).stdout == b'challenge proven\n'
        replay=run('./build/tests/test-numeral-add','prove',saved,cases,proof,*options)
        assert run('./check-solution',saved,proof).stdout == b'challenge proven\n'
        assert re.search(rb'signed_builds=0\b',replay.stderr),replay.stderr
        assert re.search(rb'signed_hits=[1-9]',replay.stderr),replay.stderr
        uncached=run('./build/tests/test-numeral-add','prove',challenge,cases,proof,*options,'--no-small-cache')
        assert run('./check-solution',challenge,proof).stdout == b'challenge proven\n'
        assert re.search(rb'signed_requests=0\b',uncached.stderr),uncached.stderr
        steps=lambda p:int(re.search(rb'generated=(\d+)',p.stderr)[1])
        assert steps(fresh)<steps(uncached),(fresh.stderr,uncached.stderr)
