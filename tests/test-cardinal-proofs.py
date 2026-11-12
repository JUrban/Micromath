"""Independently check cardinality milestones, measuring beyond recursion."""
from pathlib import Path
import json
import re
import subprocess
import tempfile

BUILDER = './definitions/build-cardinal-challenge'
PROVER = './prover/prove-cardinals'

def run(*args):
    p = subprocess.run(list(map(str,args)), capture_output=True)
    assert p.returncode == 0, (args,p.stdout,p.stderr)
    return p

def counts(result, proof):
    m = re.search(rb'Exported (\d+) of (\d+) kernel steps',result.stderr)
    assert m, result.stderr
    return dict(exported=int(m[1]), generated=int(m[2]), bytes=proof.stat().st_size)

with tempfile.TemporaryDirectory(prefix='cardinal-proofs-') as directory:
    d = Path(directory)
    base = d/'finitary.umd'
    run('./build-axioms','--fragment','finitary',base)
    run('./definitions/build-set-theory-challenge','membership-recursion',base,d/'recursion.umd')
    baseline = run('./prover/prove-set-theory',d/'recursion.umd',d/'recursion.ump',
                   '--save-state',d/'recursion-theory.umd')
    assert run('./check-solution',d/'recursion.umd',d/'recursion.ump').stdout == b'challenge proven\n'
    report = {'shared-membership-recursion':counts(baseline,d/'recursion.ump')}
    entries = [line.split() for line in run(PROVER,'--list').stdout.decode().splitlines()]
    implemented = [row[0] for row in entries if row[1]=='implemented']
    assert {'natural-cardinal','natural-cardinality','finite-disjoint-union',
            'finite-image','finite-product','nat-cardinality-product'} <= set(implemented)
    for name in implemented:
        challenge, proof = d/(name+'.umd'), d/(name+'.ump')
        run(BUILDER,name,d/'recursion-theory.umd',challenge)
        result = run(PROVER,challenge,proof,'--save-state',d/'continued.umd')
        assert run('./check-solution',challenge,proof).stdout == b'challenge proven\n'
        report[name] = counts(result,proof)
        # A named theorem imported from a saved theory needs only a final copy.
        resumed = run(PROVER,d/'continued.umd',d/'resumed.ump')
        assert counts(resumed,d/'resumed.ump')['exported'] == 4
        assert run('./check-solution',d/'continued.umd',d/'resumed.ump').stdout == b'challenge proven\n'
    # Continue one library rather than rebuilding every dependency. Check each
    # incremental certificate against precisely the state it extends.
    sequential = {}
    current = d/'recursion-theory.umd'
    for index,name in enumerate(implemented):
        challenge, proof = d/'chain.umd', d/'chain.ump'
        next_state = d/f'chain-{index}.umd'
        run(BUILDER,name,current,challenge)
        result = run(PROVER,challenge,proof,'--save-state',next_state)
        assert run('./check-solution',challenge,proof).stdout == b'challenge proven\n'
        sequential[name] = counts(result,proof)
        current = next_state
    # The total statement also prepares toNat closure.
    assert sequential['natural-cardinal']['exported'] < 58000, sequential['natural-cardinal']
    assert sequential['natural-cardinality']['exported'] < 64, sequential['natural-cardinality']
    assert sequential['cardinality-singleton']['exported'] < 8000
    assert sequential['finite-disjoint-union']['exported'] < 38000
    assert sequential['finite-product']['exported'] < 36000
    assert sequential['nat-cardinality-product']['exported'] < 9000
    assert report['nat-cardinality-product']['exported'] < 325000
    report['sequential'] = sequential
    # natCard closure must specialize the saved arithmetic theorem, not repeat
    # its case split. Measure preparation and application separately.
    run('./definitions/build-arithmetic-challenge','to-nat-closed',
        d/'recursion-theory.umd',d/'to-nat.umd')
    prepared = run('./prover/prove-arithmetic',d/'to-nat.umd',d/'to-nat.ump',
                   '--save-state',d/'to-nat-theory.umd')
    assert run('./check-solution',d/'to-nat.umd',d/'to-nat.ump').stdout == b'challenge proven\n'
    run(BUILDER,'nat-cardinality-natural',d/'to-nat-theory.umd',d/'nat-card.umd')
    specialized = run(PROVER,d/'nat-card.umd',d/'nat-card.ump')
    assert run('./check-solution',d/'nat-card.umd',d/'nat-card.ump').stdout == b'challenge proven\n'
    report['to-nat-preparation'] = counts(prepared,d/'to-nat.ump')
    report['nat-cardinality-from-prepared-to-nat'] = counts(specialized,d/'nat-card.ump')
    assert report['nat-cardinality-from-prepared-to-nat']['exported'] < 64
    assert report['nat-cardinality-from-prepared-to-nat']['generated'] < 150
    # Includes preparation needed by the new module, not a subtraction of
    # independently pruned certificates. Each run starts from the SAME state.
    assert report['choice-enumeration-exhaustion']['exported'] < 40000
    assert report['choice-length-valid']['exported'] < 45000
    assert report['choice-enumeration-injective']['exported'] < 46000
    assert report['choice-enumeration-bijection']['exported'] < 58000
    assert report['cardinality-valid']['exported'] < 99000
    assert report['cardinality-idempotent']['exported'] < 100000
    assert report['cardinality-characterization']['exported'] < 112000
    # Singleton now loads the general natural-cardinal induction.
    assert report['cardinality-singleton']['exported'] < 175000
    assert report['finite-singleton']['exported'] < 180000
    assert report['natural-cardinal']['exported'] < 73500
    assert report['finite-empty']['exported'] < 80000
    assert report['finite-cardinality']['exported'] < 500
    assert report['nat-cardinality-natural']['exported'] < 5000
    output = Path('build/cardinals/proof-costs.json')
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))
    print(f'{len(implemented)} cardinality milestones independently checked and reloaded')
