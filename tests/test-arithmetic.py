"""Total integer definitions, kernel-only construction, replay and saved theories."""
from pathlib import Path
import re
import struct
import subprocess
import tempfile

BUILDER='./definitions/build-arithmetic-challenge'
PROVER='./prover/prove-arithmetic'

def run(*args,data=None,ok=True):
    p=subprocess.run(list(map(str,args)),input=data,capture_output=True)
    assert (p.returncode==0)==ok,(args,p.stdout,p.stderr)
    return p

def kernel(data):
    assert data[:8]==b'MiMATH\0\4'
    last,count=struct.unpack_from('<QQ',data,8)
    return last,[struct.unpack_from('<4Q',data,24+32*i) for i in range(count)]

with tempfile.TemporaryDirectory(prefix='arithmetic-') as directory:
    root=Path(directory)
    base=root/'finitary.umd'
    run('./build-axioms','--fragment','finitary',base)
    original=base.read_bytes()
    last,axioms=kernel(original)
    for program in (BUILDER,PROVER):
        assert b'Usage:' in run(program,'--help').stdout
        assert b'Usage:' in run(program,'-h').stdout
    names=[line.split()[0] for line in run(BUILDER,'--list').stdout.decode().splitlines()]
    statuses=dict(line.split(maxsplit=1) for line in run(PROVER,'--list').stdout.decode().splitlines())
    assert set(names)==set(statuses)
    implemented=[]
    for name in names:
        challenge=root/(name+'.umd')
        run(BUILDER,name,base,challenge)
        data=challenge.read_bytes();newlast,theorems=kernel(data)
        assert theorems[:len(axioms)]==axioms
        extra=theorems[len(axioms):]
        assert len(extra)==newlast-last
        for i,(out,f,x,y) in enumerate(extra,last+1):
            assert out==i and max(f,x,y)<out
        assert b'rawUniv' not in data
        repeated=root/'repeated.umd'
        run(BUILDER,name,challenge,repeated)
        assert repeated.read_bytes()==data
        assert run(BUILDER,name,'-','-',data=original).stdout==data
        shown=run('./print-dump',challenge)
        assert not shown.stderr,(name,shown.stderr)
        parity_statements = {
            'nat-parity-zero': '((natParity 0) = 0)',
            'nat-parity-normalize': '((natParity (toNat X)) = (natParity X))',
            'nat-parity-add': '((natParity (intAdd (toNat X) (toNat Y))) = ((natParity X) ^^ (natParity Y)))',
            'nat-parity-rounded': '((roundBool (natParity X)) = (natParity X))',
            'nat-parity-step': '((natParity (natSucc X)) = (not (natParity X)))',
            'nat-parity-two-steps': '((natParity (natSucc (natSucc X))) = (natParity X))',
        }
        if name in parity_statements:
            assert shown.stdout.decode().splitlines()[-1] == ('def (challenge X Y) = ' if name=='nat-parity-add' else 'def (challenge X) = ') + parity_statements[name]

        proof=root/(name+'.ump')
        if statuses[name]=='implemented':
            result=run(PROVER,challenge,proof,'--profile')
            assert run('./check-solution',challenge,proof).stdout==b'challenge proven\n'
            # Positive-part and lattice algebra must remain independent of
            # comparison proofs. In particular, do not restore the old bridge
            # through order translation/transitivity to prove these lemmas.
            if name.startswith('int-positive-part-') or name in {
                    'int-min-comm','int-min-assoc','int-min-absorption',
                    'int-min-idempotent','int-min-translate','int-min-mul-nonnegative'}:
                assert not re.search(rb'PROFILE int-(?:less|not-less|le)-',result.stderr),name
            if name=='ordered-ring':
                assert b'PROFILE natural lattice order membership' not in result.stderr
                assert b'PROFILE integer order sign cases' not in result.stderr
            steps,executed=map(int,re.search(rb'Exported (\d+) of (\d+)',result.stderr).groups())
            extensive=name in {'int-nat-add-prev-left','int-add-succ-left','int-add-succ-right',
                'int-add-prev-left','int-add-prev-right','int-add-comm','int-add-assoc','int-add-neg','int-add-neg-left',
                'int-neg-add','int-nat-mul-neg-left','int-nat-mul-add-left','int-mul-neg-left',
                'int-mul-add-left','int-mul-one-left','int-nat-mul-one-left'}
            ring=name in {'int-mul-zero-left','int-mul-succ-left','int-mul-succ-right',
                'int-mul-prev-left','int-mul-prev-right','int-mul-comm','int-mul-assoc','int-distributive'}
            limits=(335000,770000,3350000) if ring else (310000,700000,3100000) if extensive else (240000,560000,2400000)
            # The lattice order depends on arithmetic. Standalone order
            # characterizations include group/positive-part preparation too.
            if name.startswith(('int-min-','int-max-','int-positive-part-','int-less-',
                                'int-not-less-','int-le-','int-positive-','int-nonnegative-')) or name in {'int-mul-natural-monotone','int-mul-cancel-positive'}:
                limits=(360000,780000,3600000)
            if name=='int-positive-part-add': limits=(300000,570000,3000000)
            # Preserve shared closure equations and fixed zero-normalization facts.
            if name=='ordered-ring': limits=(265000,515000,2630000)
            assert steps<limits[0] and executed<limits[1] and proof.stat().st_size<limits[2],(name,result.stderr)
            implemented.append(name)
            print(name+': '+result.stderr.decode().splitlines()[0]+f', {proof.stat().st_size} bytes')
        else:
            assert statuses[name]=='statement only'
            assert b'not implemented yet' in run(PROVER,challenge,proof,ok=False).stderr
            assert not proof.exists()
    assert len(implemented)==len(names)==136
    assert b'Unknown arithmetic challenge' in run(BUILDER,'not-a-challenge',base,'-',ok=False).stderr
    # Preparation and recursion lemmas must survive checkpoints and be fetched
    # by stable identifiers rather than regenerated for each arithmetic law.
    state=base
    for name in ('to-int-idempotent','negative-nat-closed','int-nat-add-zero','int-nat-add-step',
                 'int-nat-mul-step','int-pow-step','int-pow-closed',
                 'int-neg-involution','int-succ-prev','int-add-zero-left',
                 'int-add-comm','int-add-assoc','int-add-neg','int-mul-one',
                 'int-neg-add','int-nat-mul-neg-left','int-nat-mul-add-left',
                 'int-mul-add-left','int-mul-neg-left','int-mul-one-left',
                 'nat-recursion-congruence','nat-recursion-constant','nat-recursion-fixed-point','nat-recursion-split','nat-recursion-head','nat-recursion-normalized-step','int-mul-zero-left',
                 'int-mul-succ-left','int-mul-succ-right','int-mul-prev-left','int-mul-prev-right',
                 'int-mul-comm','int-distributive','int-mul-assoc',
                 'int-positive-part-normalize','int-positive-part-decomposition','int-positive-part-add','int-positive-part-mul',
                 'int-min-absorption','int-max-absorption','int-min-comm','int-max-comm',
                 'int-min-assoc','int-max-assoc','int-min-translate','int-max-translate',
                 'int-min-negate','int-max-negate',
                 'int-less-irreflexive','int-less-asymmetric','int-less-comparison',
                 'int-less-transitive','int-not-less-transitive',
                 'int-less-zero-one','int-less-natural','int-less-negative-negative',
                 'int-less-natural-negative','int-less-negative-natural','int-less-successor',
                 'int-less-translate','int-less-negate','int-positive-natural','int-max-zero-natural',
                 'int-mul-natural-monotone','int-min-mul-nonnegative',
                 'int-positive-natural-mul-successor','int-positive-mul',
                 'int-nonnegative-natural','int-not-less-mul-nonnegative',
                 'int-not-less-mul-nonnegative-left','int-less-mul-positive',
                 'int-less-mul-positive-left','int-mul-cancel-positive','int-add-neg-left','int-le-total','int-le-antisymmetric',
                 'int-le-translate','int-le-translate-left','ordered-ring',
                 'int-add-cancel-left','natural-add-interval','natural-add-membership','natural-add-remainder',
                 'nat-parity-normalize','nat-parity-rounded','nat-parity-zero',
                 'nat-parity-step','nat-parity-two-steps','nat-parity-add'):
        challenge=root/('continued-'+name+'.umd')
        run(BUILDER,name,state,challenge)
        state=root/(name+'-state.umd');proof=root/'continued.ump'
        result=run(PROVER,challenge,proof,'--save-state',state)
        assert run('./check-solution',challenge,proof).stdout==b'challenge proven\n'
        if name=='int-positive-part-add':
            # Keep the targeted three-case proof and shared closure helpers.
            steps,executed=map(int,re.search(rb'Exported (\d+) of (\d+)',result.stderr).groups())
            assert steps<12000 and executed<20000,result.stderr
        if name=='int-mul-cancel-positive':
            steps,executed=map(int,re.search(rb'Exported (\d+) of (\d+)',result.stderr).groups())
            assert steps<1600 and executed<2200,result.stderr
        print('continued '+name+': '+result.stderr.decode().splitlines()[0])
    result=run(PROVER,state,proof)
    assert re.search(rb'Exported 4 of \d+ kernel steps',result.stderr)
    assert run('./check-solution',state,proof).stdout==b'challenge proven\n'
    # Alternative equality handling and unshared derivations exercise the same
    # representation lemmas without depending on the default optimizer.
    for flags in (('--eq-rewriting',),('--no-recipes',)):
        challenge=root/'negative-nat-closed.umd'
        run(PROVER,challenge,proof,*flags)
        assert run('./check-solution',challenge,proof).stdout==b'challenge proven\n'
    # The full development also replays with predicate-equality rewriting.
    run(PROVER,root/'ordered-ring.umd',proof,'--eq-rewriting')
    assert run('./check-solution',root/'ordered-ring.umd',proof).stdout==b'challenge proven\n'
print(f'Arithmetic: {len(names)} definitions-only challenges, {len(implemented)} proofs replayed.')
