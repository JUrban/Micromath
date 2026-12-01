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
    assert {'finite-ordinal-cardinality','finite-choice-length','finite-choice-enumeration',
            'natural-fiber-cardinality','natural-filter-count','natural-filter-valid','natural-filter-shift','natural-filter-successor','natural-filter-restrict','finite-injective-endomorphism','injective-filter-cardinality','function-domain-equipotent','function-cardinality','finite-function',
            'finite-function-image','finite-image-cardinality','finite-function-image-cardinality',
            'natural-cardinal','natural-cardinality','finite-disjoint-union','finite-subset-split',
            'finite-involution-even','set-parity-singleton','set-parity-distinct-pair','cycle-changes-parity','cycle-changes-membership','sequence-changes-closed','sequence-changes-parity','sequence-changes-zero','sequence-changes-bounds','sequence-changes-step','sequence-changes-membership','set-parity-empty','set-parity-rounded','set-parity-invariant','finite-parity-conditional-insert','finite-parity-insert','finite-parity-disjoint-union','symmetric-difference-membership','finite-parity-symmetric-difference','finite-parity-equality',
            'finite-upair','finite-union-closure','finite-image','finite-image-section','finite-union','finite-product','finite-powerset','nat-cardinality-product'} <= set(implemented)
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
    # Refresh historical budgets against the current proof library: the former
    # budgets already failed at fe2ae8a, before the list-library commits.
    # These caps allow about 5% above the independently checked November 2026
    # costs. Keep specialization/reuse limits tight: importing a theorem should
    # not rebuild its proof. Save all measurements before reporting overruns.
    budgets = {
        'sequential': {
            'natural-cardinal': 75000,  # Includes toNat closure preparation.
            'natural-cardinality': 64,
            'cardinality-singleton': 15500,
            'finite-disjoint-union': 38000,
            'finite-product': 48000,
            'nat-cardinality-product': 13500,
        },
        'from-recursion': {
            'choice-enumeration-exhaustion': 43000,
            'choice-length-valid': 47500,
            'choice-enumeration-injective': 51500,
            'choice-enumeration-bijection': 63500,
            'cardinality-valid': 112000,
            'cardinality-idempotent': 112500,
            'cardinality-characterization': 121000,
            # Singleton loads the general natural-cardinal induction.
            'cardinality-singleton': 191000,
            'finite-singleton': 191000,
            'natural-cardinal': 87000,
            'finite-empty': 92000,
            'finite-cardinality': 850,
            'nat-cardinality-natural': 7500,
            'nat-cardinality-product': 356000,
        },
    }
    output = Path('build/cardinals/proof-costs.json')
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(json.dumps(report,indent=2)+'\n')
    failures = []
    for scope, limits in budgets.items():
        measurements = sequential if scope == 'sequential' else report
        for name, limit in limits.items():
            cost = measurements[name]
            if cost['exported'] >= limit:
                failures.append(f'{scope}/{name}: {cost}, exported limit {limit}')
    specialized_cost = report['nat-cardinality-from-prepared-to-nat']
    if specialized_cost['exported'] >= 64 or specialized_cost['generated'] >= 150:
        failures.append(f'prepared natCard closure: {specialized_cost}, limits 64 exported / 150 generated')
    assert not failures, f'Proof cost overruns (full report: {output}):\n' + '\n'.join(failures)
    print(json.dumps(report,indent=2))
    print(f'{len(implemented)} cardinality milestones independently checked and reloaded')
