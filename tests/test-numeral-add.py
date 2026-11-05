"""Canonical arithmetic, small proof caches, replay and theory reload.
Run with --mul to exercise multiplication through the same fixture builder.
"""
from pathlib import Path
import random
import re
import struct
import subprocess
import tempfile
import sys

TOOL='./build/tests/test-numeral-add'
MUL=sys.argv[1:]==['--mul']
assert not sys.argv[1:] or MUL
OPTIONS=['--mul'] if MUL else []

def run(*args):
    p=subprocess.run(list(map(str,args)),capture_output=True)
    assert p.returncode==0,(args,p.stdout,p.stderr)
    return p

def kernel(path):
    data=path.read_bytes()
    assert data[:8]==b'MLMETA\0\4'
    last,count=struct.unpack_from('<QQ',data,8)
    return last,[struct.unpack_from('<4Q',data,24+32*i) for i in range(count)]

def stats(p):
    return {k.decode():int(v) for k,v in re.findall(rb'(\w+)=(\d+)',p.stderr)}

with tempfile.TemporaryDirectory(prefix='numeral-add-') as directory:
    root=Path(directory)
    base=root/'base.umd'
    run('./build-axioms','--fragment','finitary',base)
    last,axioms=kernel(base)
    def build(name,pairs,*options):
        cases=root/(name+'.txt');challenge=root/(name+'.umd')
        cases.write_text(''.join(f'{a} {b} {a*b if MUL else a+b}\n' for a,b in pairs))
        run(TOOL,'build',base,cases,challenge,*OPTIONS,*options)
        end,theorems=kernel(challenge)
        assert theorems[:len(axioms)]==axioms
        extra=theorems[len(axioms):]
        assert len(extra)==end-last
        for i,(out,f,x,y) in enumerate(extra,last+1):
            assert out==i and max(f,x,y)<out
        return cases,challenge
    def prove(name,cases,challenge,*options):
        proof=root/(name+'.ump')
        p=run(TOOL,'prove',challenge,cases,proof,*OPTIONS,*options)
        assert run('./check-solution',challenge,proof).stdout==b'challenge proven\n'
        s=stats(p)
        print(f'{name}: {s}; bytes={proof.stat().st_size}')
        return s,proof

    cases,challenge=build('small',[(a,b) for a in range(16) for b in range(16)])
    theory=root/'theory.umd'
    small,_=prove('small',cases,challenge,'--save',theory)
    assert small['cases']==256 and small['product_builds' if MUL else 'small_builds']==256
    # C also asserts each immediate cache hit emits no kernel operations.
    again,_=prove('reloaded',cases,theory)
    assert again['product_builds' if MUL else 'small_builds']==0 and again['product_hits' if MUL else 'small_hits']>=256
    assert again['library']<120 and again['generated']<5000

    if not MUL:
        comparison_pairs=[(a,b) for a,b in ((0,0),(0,1),(1,0),(1,1),(2,3),(3,2),(7,4),(4,7),(15,8),(8,15))]
        comparison_pairs += [(2**k,2**k-1) for k in (4,8,16,32,64,128,256,512,1024,2048)]
        comparison_pairs += [(2**k+2**(k//2)+1,2**k-2**(k//3)) for k in (64,128,256,512)]
        cases,challenge=build('comparison-baseline',comparison_pairs)
        baseline,_=prove('comparison-baseline',cases,challenge)
        cases,challenge=build('comparison',comparison_pairs,'--compare')
        comparison_theory=root/'comparison-state.umd'
        comparison,_=prove('comparison',cases,challenge,'--compare','--save',comparison_theory)
        replayed,_=prove('comparison-reloaded',cases,comparison_theory,'--compare')
        assert comparison['exported']>baseline['exported']
        assert comparison['work']>baseline['work']
        assert replayed['exported']<comparison['exported']
        assert comparison['exported']<450000 and comparison['work']<800000
        assert replayed['exported']<45000 and replayed['work']<550000

    randoms=random.Random(246 if MUL else 142)
    pairs=[]
    sizes=[4,8,16,31,32,63,64,127,128,256,512] if MUL else [4,8,16,31,32,63,64,127,128,255,256,511,512,1024,2048]
    for k in sizes:
        if MUL:
            pairs.extend([(2**k-1,2**k-1),(2**k-1,2**k+1),
                          (2**k,2**(k//2)),(2**k,0),(1,2**k-1),
                          (randoms.getrandbits(k),randoms.getrandbits(k))])
        else:
            pairs.extend([(2**k-1,1),(2**k-1,2**k-1),(2**k,2),
                          (2**k,0),(0,2**k),
                          (randoms.getrandbits(k),randoms.getrandbits(k))])
    cases,challenge=build('large',pairs)
    cached,cached_file=prove('cached',cases,challenge)
    uncached,uncached_file=prove('uncached',cases,challenge,'--no-small-cache')
    assert cached['small_builds']<=256 and cached['small_hits']>1000
    assert uncached['small_builds']==0 and uncached['small_hits']==0
    assert cached['work']*(1 if MUL else 2)<uncached['work']
    # The generator cache eliminates repeated derivations; the exporter already
    # shares identical facts, so it need not reduce the final certificate.
    assert cached['exported']<=uncached['exported']
    assert cached_file.stat().st_size<=uncached_file.stat().st_size
    if MUL:
        assert cached['exported']<2800000 and cached['work']<7500000
        assert 0<cached['work_peak']<=4096 and cached['work_hits']>1000
        assert cached['product_builds']<=256 and cached['product_hits']>1000
        unshared,_=prove('unshared',cases,challenge,'--no-work-cache')
        assert cached['work']*2<unshared['work'] and unshared['work_peak']==0
        assert cached['exported']<=unshared['exported']
        # Very large powers, unbalanced operands, and dense repeated blocks.
        # These test the radix representation without a huge random product.
        stress=[(2**2048,2**2048),(2**2048+1,2**1024-1),
                (2**2048-1,2**2048-1),(3,2**4096+2**2048+1),
                (2**1024+5,2**512+3),(2**1024+5,1),(0,2**2048),
                (9*2**256,7*2**128)]
        for i in range(20):
            stress.append((randoms.getrandbits(1+7*i),randoms.getrandbits(1+3*i)))
        cases,challenge=build('stress',stress)
        prove('stress',cases,challenge)
    else:
        assert cached['exported']<450000 and cached['work']<900000
print('Numeral multiplication passed.' if MUL else 'Numeral addition passed.')
