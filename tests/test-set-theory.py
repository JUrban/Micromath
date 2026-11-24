"""Finitary library definitions, selected challenges, and independently replayed proofs."""
from pathlib import Path
import re
import struct
import subprocess
import tempfile

BUILDER='./definitions/build-set-theory-challenge'
PROVER='./prover/prove-set-theory'

# Include all library preparation. Guard against repeated expansion of the
# large choice witnesses in the recursion proofs, both during generation and
# in the independently replayable certificate.
RECURSION_LIMITS={
    'membership-recursion': (175000,387000,1710000),
    'nat-recursion-zero': (176000,390000,1720000),
    'nat-recursion-successor': (189000,425000,1850000),
}


def run(*args, data=None, ok=True):
    p=subprocess.run(list(map(str,args)),input=data,capture_output=True)
    assert (p.returncode==0)==ok,(args,p.stdout,p.stderr)
    return p


def kernel(data):
    assert data[:8]==b'MiMATH\0\4'
    last,count=struct.unpack_from('<QQ',data,8)
    return last,[struct.unpack_from('<4Q',data,24+32*i) for i in range(count)]


with tempfile.TemporaryDirectory(prefix='set-theory-') as directory:
    root=Path(directory)
    base=root/'finitary.umd'
    run('./build-axioms','--fragment','finitary',base)
    original=base.read_bytes()
    last,axioms=kernel(original)
    assert b'rawUniv' not in original
    for program in (BUILDER,PROVER):
        assert b'Usage:' in run(program,'--help').stdout
        assert b'Usage:' in run(program,'-h').stdout
    choices=[line.split()[0] for line in run(BUILDER,'--list').stdout.decode().splitlines()]
    statuses={line.split()[0]:line.split()[1] for line in run(PROVER,'--list').stdout.decode().splitlines()}
    assert set(choices)==set(statuses)
    assert all(statuses.get(name)=="implemented" for name in ("kuratowski-descendants","tc-members","tc-successor","tc-singleton","tc-induction","tc-recursion-agreement","tc-recursion-union","tc-recursion-extension","tc-recursion-existence","tc-recursion-domain"))
    printed={}
    for name in choices:
        challenge=root/(name+'.umd')
        run(BUILDER,name,base,challenge)
        data=challenge.read_bytes()
        newlast,theorems=kernel(data)
        assert theorems[:len(axioms)]==axioms
        # Every appended fact is exactly one fresh definition, never an
        # opaque symbol, admission, or proof added by the challenge builder.
        extra=theorems[len(axioms):]
        assert len(extra)==newlast-last
        for i,(out,f,x,y) in enumerate(extra,last+1):
            assert out==i and max(f,x,y)<out
        repeated=root/'repeated.umd'
        run(BUILDER,name,challenge,repeated)
        assert repeated.read_bytes()==data
        assert run(BUILDER,name,'-','-',data=original).stdout==data
        shown=run('./print-dump','--math', '--no-numbers', '--no-omit-true',challenge)
        assert not shown.stderr,(name,shown.stderr)
        printed[name]=shown.stdout.decode()
        assert 'rawUniv' not in printed[name]
        proof=root/(name+'.ump')
        if statuses[name]=='implemented':
            result=run(PROVER,challenge,proof)
            assert b'Exported' in result.stderr
            assert run('./check-solution',challenge,proof).stdout==b'challenge proven\n'
            if name in RECURSION_LIMITS:
                counts=re.search(rb'Exported ([0-9]+) of ([0-9]+) kernel steps',result.stderr)
                measured=(*map(int,counts.groups()),proof.stat().st_size)
                assert all(n<=limit for n,limit in zip(measured,RECURSION_LIMITS[name])),(name,measured)
            print(name+': '+result.stderr.decode().splitlines()[0])
        else:
            assert b'not implemented yet' in run(PROVER,challenge,proof,ok=False).stderr
            assert not proof.exists()
    # Applications to the predicate must discard temporary binder contexts.
    assert '(b1. roundBool (X b1))' in printed['membership-induction']
    assert 'membershipMinimum' in printed['membership-minimum']
    assert '(X (succ b0))' in printed['nat-weak-induction']
    assert '(b1. Y b1)' in printed['membership-recursion']
    assert b'Unknown set-theory challenge' in run(BUILDER,'no-such-challenge',base,'-',ok=False).stderr
    # Continue the development from a saved minimum theorem, selecting a new
    # challenge without losing existing definitions or theorem identifiers.
    minimum=root/'membership-minimum.umd'
    state=root/'minimum-state.umd'
    proof=root/'state-proof.ump'
    run(PROVER,minimum,proof,'--save-state',state)
    induction=root/'continued.umd'
    run(BUILDER,'membership-induction',state,induction)
    result=run(PROVER,induction,proof,'--save-state',root/'induction-state.umd')
    assert run('./check-solution',induction,proof).stdout==b'challenge proven\n'
    resumed=root/'induction-state.umd'
    result=run(PROVER,resumed,proof)
    assert re.search(rb'Exported 4 of [0-9]+ kernel steps',result.stderr),result.stderr
    assert run('./check-solution',resumed,proof).stdout==b'challenge proven\n'
    # Rebuild the C-side folded-predicate scope around imported unary laws,
    # rounding/transport recipes and the new general induction theorem.
    state=root/'natural-state.umd'
    run(PROVER,root/'nat-cases.umd',proof,'--save-state',state)
    for name in ('nat-induction','nat-weak-induction'):
        selected=root/('continued-'+name+'.umd')
        run(BUILDER,name,state,selected)
        state=root/(name+'-state.umd')
        run(PROVER,selected,proof,'--save-state',state)
        assert run('./check-solution',selected,proof).stdout==b'challenge proven\n'
    result=run(PROVER,state,proof)
    assert re.search(rb'Exported 4 of [0-9]+ kernel steps',result.stderr),result.stderr
    assert run('./check-solution',state,proof).stdout==b'challenge proven\n'
    # Recursion continues from its checked theorem and saved shared graph
    # recipes. Selecting a new challenge must preserve both lookup layers.
    state=root/'recursion-state.umd'
    result=run(PROVER,root/'membership-recursion.umd',proof,'--save-state',state)
    assert run('./check-solution',root/'membership-recursion.umd',proof).stdout==b'challenge proven\n'
    for name in ('nat-recursion-zero','nat-recursion-successor'):
        selected=root/('continued-'+name+'.umd')
        run(BUILDER,name,state,selected)
        state=root/(name+'-state.umd')
        result=run(PROVER,selected,proof,'--save-state',state)
        assert run('./check-solution',selected,proof).stdout==b'challenge proven\n'
        steps=int(re.search(rb'Exported ([0-9]+)',result.stderr)[1])
        assert steps<100000,(name,result.stderr)
        print('continued '+name+': '+result.stderr.decode().splitlines()[0])
    result=run(PROVER,state,proof)
    assert re.search(rb'Exported 4 of [0-9]+ kernel steps',result.stderr),result.stderr
    assert run('./check-solution',state,proof).stdout==b'challenge proven\n'
    # Alternate both recursion engines in one saved theory. Their templates
    # use the same C callbacks but must have distinct in-memory and dump keys.
    for order in (("membership-recursion","tc-recursion-domain"),
                  ("tc-recursion-domain","membership-recursion")):
        current=base
        for i,name in enumerate(order):
            challenge=root/'mixed-recursion.umd'
            target=root/f'mixed-state-{i}.umd'
            run(BUILDER,name,current,challenge)
            run(PROVER,challenge,proof,'--save-state',target)
            assert run('./check-solution',challenge,proof).stdout==b'challenge proven\n'
            current=target
        result=run(PROVER,current,proof)
        assert re.search(rb'Exported 4 of [0-9]+ kernel steps',result.stderr),result.stderr
        assert run('./check-solution',current,proof).stdout==b'challenge proven\n'
print('Finitary set-theory definitions, printing, proof replay, and continued theory development passed.')
