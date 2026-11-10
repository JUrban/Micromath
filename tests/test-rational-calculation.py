"""Concrete fractions, bounded sharing, state reload, and kernel replay."""
from fractions import Fraction
from pathlib import Path
import re
import random
import subprocess
import tempfile

TOOL = './build/tests/test-rational-calculation'


def run(*args):
    p = subprocess.run(list(map(str,args)),capture_output=True)
    assert p.returncode == 0, (args,p.stdout,p.stderr)
    return p


def normalized(n,d):
    value=Fraction(n,d)
    return value.numerator,value.denominator


def result(op,a,d,b,e):
    if op=='neg': n,den = -a,d
    elif op=='add': n,den = a*e+b*d,d*e
    elif op=='mul': n,den = a*b,d*e
    elif b==0: n,den = 0,1  # Micromath inverse; SMT input rejects division by zero.
    else:
        ni,di = normalized(e if b>0 else -e,abs(b))
        n,den = a*ni,d*di
    n,den=normalized(n,den)
    expected={'neg':lambda x,y:-x,'add':lambda x,y:x+y,'mul':lambda x,y:x*y,'div':lambda x,y:x/y if y else 0}[op](Fraction(a,d),Fraction(b,e))
    assert Fraction(n,den)==expected
    return n,den


with tempfile.TemporaryDirectory(prefix='rational-calculation-') as tmp:
    root = Path(tmp)
    base=root/'base.umd'
    run('./build-axioms','--fragment','finitary',base)
    inputs=[(0,1,0,1),(1,1,-2,1),(1,2,1,2),(-1,2,1,2),(2,3,3,2),(3,5,-7,2),
            (2,3,-1,5),(0,3,5,2),(1,1,3,5),(3,5,1,1),(-3,4,-5,2),
            (1,2,-3,5),(3,5,0,1),(2,3,2,3),(1,1,1,1),(3,5,2,2),
            (14,15,9,22),(-14,15,9,22),(2,6,5,15),(7,12,11,18),
            (1000000000000000000002,1000000000000000000000,5,6)]
    rng=random.Random(4091)
    inputs += [(rng.randrange(-1000,1001),rng.randrange(1,100),
                rng.randrange(-1000,1001),rng.randrange(1,100)) for _ in range(12)]
    for op in ('add','mul','div','neg'):
        cases=root/'cases.txt';challenge=root/'challenge.umd';proof=root/'solution.ump';state=root/'state.umd'
        selected=inputs+[(-2,2,0,1),(-1,1,0,1)] if op=='neg' else inputs
        cases.write_text(''.join(' '.join(map(str,(*v,*result(op,*v))))+'\n' for v in selected)*4)
        run(TOOL,'build',base,cases,challenge,op)
        plain=run(TOOL,'prove',challenge,cases,proof,op,'--no-cache')
        assert run('./check-solution',challenge,proof).stdout==b'challenge proven\n'
        cached=run(TOOL,'prove',challenge,cases,proof,op,'--save',state)
        assert run('./check-solution',challenge,proof).stdout==b'challenge proven\n'
        for mode,p in (('uncached',plain),('cached',cached)):
            print(op,mode,p.stderr.decode().strip())
        steps=lambda p:int(re.search(rb'/ (\d+) generated',p.stderr)[1])
        assert steps(cached)<steps(plain)
        loaded=run(TOOL,'prove',state,cases,proof,op)
        assert run('./check-solution',state,proof).stdout==b'challenge proven\n'
        assert b'builds=0' in loaded.stderr and re.search(rb'loaded=[1-9]',loaded.stderr)
        print(op,'loaded',loaded.stderr.decode().strip())
