"""Replay the completed rational lemmas with the standalone checker."""
from pathlib import Path
import subprocess
import re
import tempfile

NAMES = (
    'kuratowski-injective',
    'kuratowski-unpair',
    'kuratowski-not-natural',
    'kuratowski-not-integer',
    'rat-pair-unpair',
    'rat-pair-injective',
    'rat-pair-valid',
    'rat-pair-one',
    'rat-pair-components',
    'rat-pair-roundtrip',
    'rat-equivalent-reflexive',
    'rat-equivalent-symmetric',
    'rat-equivalent-transitive',
    'rat-least-denominator-positive',
    'rat-normalize-equivalent',
    'rat-normalize-minimal',
    'rat-normalize-unique',
    'rat-normalize-idempotent',
    'rat-normalize-closed',
    'rational-minimal',
    'rational-unique',
    'rat-pair-add-valid',
    'rat-pair-mul-valid',
    'rat-pair-add-congruence',
    'rat-pair-mul-congruence',
    'rat-pair-add-normalize',
    'rat-pair-mul-normalize',
    'rat-add-raw',
    'rat-mul-raw',
    'rat-add-comm',
    'rat-mul-comm',
    'to-rat-identity',
    'to-rat-outside',
    'rational-integer',
    'to-rat-closed',
    'to-rat-idempotent',
    'to-rat-integer',
    'rat-add-closed',
    'rat-mul-closed',
    'rat-add-normalize',
    'rat-mul-normalize',
    'rat-neg-normalize',
    'rat-inv-normalize',
    'rat-pos-normalize',
    'rat-add-zero',
    'rat-mul-one',
    'rat-inv-zero',
    'rat-mul-zero',
    'rat-div-zero',
    'rat-pair-mul-assoc',
    'rat-pair-add-assoc',
    'rat-mul-assoc',
    'rat-add-assoc',
    'rat-pair-neg-valid',
    'rat-pair-neg-congruence',
    'rat-pair-neg-normalize',
    'rat-pair-add-neg',
    'rat-pair-neg-involution',
    # Fresh closure exhausts the recipe cache before integer cancellation:
    # concrete normalization must simplify both sides, including zero branches.
    'rat-neg-closed',
    'rat-add-neg',
    'rat-neg-involution',
    'rat-sub-self',
    'rat-sub-add',
    'rat-sub-closed',
    'rat-pair-distributive',
    'rat-distributive',
    'rat-sub-normalize',
    'rat-neg-add',
    'rat-pair-inv-valid',
    'rat-inv-closed',
    'rat-div-closed',
    'rat-div-normalize',
    'rat-pair-mul-inv',
    'rat-mul-inv',
    'rat-div-self',
    'rat-unit-nonzero',
    'rat-inverse-unique',
    'rat-inv-involution',
    'rat-inv-mul',
    'rat-add-integer',
    'rat-mul-integer',
    'rat-neg-integer',
    'rat-pos-integer',
    'rat-sub-integer',
    'rat-min-integer',
    'rat-max-integer',
    'rat-pair-pos-valid',
    'rat-pair-pos-congruence',
    'rat-pair-pos-normalize',
    'rat-pair-pos-idempotent',
    'rat-pos-closed',
    'rat-pos-idempotent',
    'rat-min-closed',
    'rat-max-closed',
    'rat-min-normalize',
    'rat-max-normalize',
    'rat-min-comm',
    'rat-min-assoc',
    'rat-min-translate',
    'rat-pos-decompose',
    'rat-min-idempotent',
    'rat-min-absorption',
    'rat-max-idempotent',
    'rat-max-comm',
    'rat-max-assoc',
    'rat-max-absorption',
    'rat-max-translate',
    'rat-pos-add',
    'rat-pos-disjoint',
    'rat-pos-nonnegative',
    'rat-min-mul-nonnegative',
    'rat-reduce-one',
    'rat-half-add',
    'rat-min-cases',
    'rat-le-reflexive',
    'rat-le-total',
    'rat-le-antisymmetric',
    'rat-le-transitive',
    'rat-le-translate',
    'rat-le-add',
    'rat-le-scale',
    'rat-less-le',
    'rat-mul-cancel',
    'rat-less-add',
    'rat-less-scale',
    'rat-eq-order',
    'rat-less-translate',
    'rat-le-difference',
    'rat-less-difference',
    'rat-less-irreflexive',
    'rat-midpoint-closed',
    'rat-midpoint-double',
    'rat-midpoint-between',
    'rat-predecessor-less',
    'rat-less-transitive',
    'rat-inv-positive',
    'rat-inv-antitone',
    'rat-inv-strict-antitone',
    'rat-inv-neg',
    'rat-max-cases',
    'rat-product-dense',
    'rat-add-dense',
    'rat-positive-scale',
    'rat-positive-add',
    'rat-nonnegative-nonzero-positive',
    'rat-positive-product',
    'rat-signed-product',
    'rat-numerator-product',
    'rat-positive-natural-bound',
    'rat-natural-upper',
    'rat-natural-bound',
    'rat-natural-successor',
    'rat-progression-successor',
    'rat-progression-bound',
    'rat-relative-gap',
    'rat-less-integer',
    'rat-le-integer',
    'rat-less-le-transitive',
    'rat-le-less-transitive',

)

def run(*argv):
    result = subprocess.run(argv, capture_output=True, text=True)
    assert result.returncode == 0, (argv, result.stdout, result.stderr)
    return result

with tempfile.TemporaryDirectory(prefix='rational-proofs-') as directory:
    root = Path(directory)
    base = root / 'finitary.umd'
    run('./build-axioms', '--fragment', 'finitary', str(base))
    available={line.split()[0] for line in run('./prover/prove-rationals','--list').stdout.splitlines() if 'implemented' in line}
    assert available == set(NAMES), (available, set(NAMES))
    challenges={line.split()[0] for line in run('./definitions/build-rational-challenge','--list').stdout.splitlines()}
    assert available == challenges, (available ^ challenges)
    for name in NAMES:
        challenge = root / f'{name}.umd'
        proof = root / f'{name}.ump'
        run('./definitions/build-rational-challenge', name, str(base), str(challenge))
        options = []
        if name == 'rat-normalize-equivalent':
            options = ['--profile', '--save-state', str(root / 'normalization-state.umd')]
        if name in ('rat-pair-distributive', 'rat-min-comm'):
            options = ['--profile']
        generated = run('./prover/prove-rationals', str(challenge), str(proof), *options)
        if name == 'rat-pair-distributive':
            for label, count in (('raw fraction coordinate preparation', 2),
                                 ('positive natural product preparation', 1)):
                row = re.search(r'^PROFILE ' + label + r' \| (\d+) ', generated.stderr, re.M)
                assert row and int(row[1]) == count, generated.stderr
        if name == 'rat-min-comm':
            for label, count in (('typed fraction coordinate preparation', 1),
                                 ('fraction scaling preparation', 1),
                                 ('fixed denominator operation preparation', 5)):
                row = re.search(r'^PROFILE ' + label + r' \| (\d+) ', generated.stderr, re.M)
                assert row and int(row[1]) == count, generated.stderr
        if name == 'rat-normalize-equivalent':
            for dependency in ('membershipRecursion', 'recursionSolution', 'graphApply',
                               'graphRestrict', 'domain', 'function', 'relation', 'tc',
                               'transitiveCover', 'kuratowskiUnpair'):
                row = re.search(r'^PROFILE ' + dependency + r' \| (\d+) ', generated.stderr, re.M)
                # With function(X) reusing its symbol, relation can be
                # traversed as a shared body without a separate transport law.
                # If requested, that law must still be derived only once.
                if dependency == 'relation' and row is None:
                    continue
                assert row and int(row[1]) == 1, (dependency, generated.stderr)
        checked = run('./check-solution', str(challenge), str(proof))
        assert checked.stdout.strip() == 'challenge proven', (name, checked.stdout)
        print(name, generated.stderr.splitlines()[0])

    # A different theorem must reuse the saved context laws, including all
    # recursive dependencies; it cannot merely return the saved final proof.
    continued = root / 'continued-positive.umd'
    run('./definitions/build-rational-challenge', 'rat-least-denominator-positive',
        str(root / 'normalization-state.umd'), str(continued))
    proof = root / 'continued-positive.ump'
    result = run('./prover/prove-rationals', str(continued), str(proof), '--profile')
    assert 'PROFILE context theorem derivation' not in result.stderr, result.stderr
    assert run('./check-solution', str(continued), str(proof)).stdout.strip() == 'challenge proven'
    print('continued rat-least-denominator-positive', result.stderr.splitlines()[0])

    # Continue one library in mathematical dependency order. These limits
    # measure each new theorem, separately from its prerequisite library.
    # Temporary recipe schemas are not checkpointed. Allow their small rebuild
    # cost here; substantial mathematical lemmas remain named library facts.
    state = root / 'normalization-state.umd'
    milestones = (
        ('rat-equivalent-transitive', None),
        ('rat-normalize-minimal', None),
        ('rat-normalize-unique', 4000),
        ('rat-normalize-idempotent', 200),
        ('rat-normalize-closed', 250),
        ('rational-unique', 500),
        ('rational-minimal', 1000),
        ('rat-pair-mul-valid', None),
        ('rat-pair-add-valid', None),
        ('rat-pair-mul-congruence', 2500),
        ('rat-pair-add-congruence', 3000),
        ('rat-pair-mul-normalize', 400),
        ('rat-pair-add-normalize', 400),
        ('rat-add-raw', 3500),
        ('rat-mul-raw', 1500),
        ('rat-add-comm', 1500),
        ('rat-mul-comm', 1500),
        ('rational-integer', 6800),
        ('to-rat-identity', None),
        ('to-rat-outside', None),
        ('to-rat-closed', 3500),
        ('to-rat-idempotent', 250),
        ('to-rat-integer', 200),
        ('rat-add-closed', 600),
        ('rat-mul-closed', 600),
        ('rat-add-normalize', 150),
        ('rat-mul-normalize', 150),
        ('rat-neg-normalize', 150),
        ('rat-inv-normalize', 150),
        ('rat-pos-normalize', 150),
        ('rat-add-zero', 1500),
        ('rat-mul-one', 1500),
        ('rat-inv-zero', 600),
        ('rat-mul-zero', 3500),
        ('rat-div-zero', 150),
        ('rat-pair-mul-assoc', 1600),
        ('rat-pair-add-assoc', 2200),
        ('rat-mul-assoc', 2000),
        ('rat-add-assoc', 2200),
        ('rat-pair-neg-valid', 850),
        ('rat-pair-neg-congruence', 2000),
        ('rat-pair-neg-normalize', 300),
        ('rat-pair-add-neg', 3500),
        ('rat-pair-neg-involution', 1000),
        ('rat-neg-closed', 300),
        ('rat-add-neg', 800),
        ('rat-neg-involution', 600),
        ('rat-sub-self', 100),
        ('rat-sub-add', 500),
        ('rat-sub-closed', 100),
        ('rat-pair-distributive', 3000),
        ('rat-distributive', 2200),
        ('rat-sub-normalize', 200),
        ('rat-neg-add', 1200),
        ('rat-pair-inv-valid', 7000),
        ('rat-inv-closed', 300),
        ('rat-div-closed', 100),
        ('rat-div-normalize', 200),
        ('rat-pair-mul-inv', 4000),
        ('rat-mul-inv', 1800),
        ('rat-div-self', 2000),
        ('rat-unit-nonzero', 1000),
        ('rat-inverse-unique', 1000),
        ('rat-inv-involution', 1400),
        ('rat-inv-mul', 3500),
        ('rat-add-integer', 1500),
        ('rat-mul-integer', 1200),
        ('rat-neg-integer', 650),
        ('rat-pos-integer', 700),
        ('rat-sub-integer', 750),
        ('rat-min-integer', 1000),
        ('rat-max-integer', 800),
        ('rat-pair-pos-valid', 900),
        ('rat-pair-pos-congruence', 2700),
        ('rat-pair-pos-normalize', 300),
        ('rat-pair-pos-idempotent', 650),
        ('rat-pos-closed', 300),
        ('rat-pos-idempotent', 500),
        ('rat-min-closed', 100),
        ('rat-max-closed', 100),
        ('rat-min-normalize', 150),
        ('rat-max-normalize', 150),
        ('rat-min-comm', 12000),
        ('rat-min-assoc', 4500),
        ('rat-min-translate', 4200),
        ('rat-pos-decompose', 1700),
        ('rat-min-idempotent', 500),
        ('rat-min-absorption', 5000),
        ('rat-max-idempotent', 200),
        ('rat-max-comm', 200),
        ('rat-max-assoc', 450),
        ('rat-max-absorption', 300),
        ('rat-max-translate', 450),
        ('rat-pos-add', 2800),
        ('rat-pos-disjoint', 6000),
        ('rat-pos-nonnegative', 850),
        ('rat-min-mul-nonnegative', 5000),
        ('rat-reduce-one', 7500),
        ('rat-half-add', 800),
        ('rat-min-cases', 2500),
        ('rat-le-reflexive', 100),
        ('rat-le-total', 100),
        ('rat-le-antisymmetric', 500),
        ('rat-le-transitive', 1500),
        ('rat-le-translate', 2000),
        ('rat-le-add', 300),
        ('rat-le-scale', 800),
        ('rat-less-le', 350),
        ('rat-mul-cancel', 700),
        ('rat-less-add', 550),
        ('rat-less-scale', 1200),
        ('rat-eq-order', 600),
        ('rat-less-translate', 100),
        ('rat-le-difference', 100),
        ('rat-less-difference', 100),
        ('rat-less-irreflexive', 100),

    )
    for name, limit in milestones:
        challenge = root / 'continued.umd'
        proof = root / 'continued.ump'
        next_state = root / f'{name}-state.umd'
        run('./definitions/build-rational-challenge', name, str(state), str(challenge))
        result = run('./prover/prove-rationals', str(challenge), str(proof), '--save-state', str(next_state), '--profile')
        if name in ('rat-pair-add-assoc', 'rat-pair-mul-assoc', 'rat-pair-distributive'):
            assert 'PROFILE raw fraction coordinate preparation' not in result.stderr, result.stderr
            assert 'PROFILE positive natural product preparation' not in result.stderr, result.stderr
        if name in ('rat-pair-mul-inv', 'rat-mul-inv', 'rat-div-self',
                    'rat-unit-nonzero', 'rat-inverse-unique', 'rat-inv-involution', 'rat-inv-mul'):
            assert 'PROFILE raw reciprocal coordinate preparation' not in result.stderr, result.stderr
            assert 'PROFILE raw fraction coordinate preparation' not in result.stderr, result.stderr
            assert 'PROFILE positive natural product preparation' not in result.stderr, result.stderr
        if name in ('rat-min-assoc', 'rat-min-translate', 'rat-pos-decompose', 'rat-min-mul-nonnegative'):
            for label in ('typed fraction coordinate preparation', 'fraction scaling preparation',
                          'fixed denominator operation preparation', 'fraction multiplication preparation'):
                assert 'PROFILE ' + label not in result.stderr, result.stderr
        if name == 'rat-min-mul-nonnegative':
            # The integer scaling law survives recipe-cache exhaustion and
            # state reload; instantiating it must not rebuild its proof.
            assert 'PROFILE integer minimum scaling preparation' not in result.stderr, result.stderr
            generated_steps = int(re.search(r'Exported \d+ of (\d+)', result.stderr)[1])
            assert generated_steps < 12000, result.stderr
        steps = int(re.search(r'Exported (\d+) of', result.stderr)[1])
        assert limit is None or steps < limit, (name, result.stderr)
        assert run('./check-solution', str(challenge), str(proof)).stdout.strip() == 'challenge proven'
        print('continued', name, result.stderr.splitlines()[0])
        if name == 'rat-pair-distributive':
            # Persistent operation laws must survive even without the bounded
            # recipe table; concrete rewrites must never rebuild their typing.
            uncached = run('./prover/prove-rationals', str(challenge), str(proof),
                           '--no-recipes', '--profile')
            assert 'PROFILE raw fraction coordinate preparation' not in uncached.stderr, uncached.stderr
            assert 'PROFILE positive natural product preparation' not in uncached.stderr, uncached.stderr
            assert run('./check-solution', str(challenge), str(proof)).stdout.strip() == 'challenge proven'
        state = next_state

    # A versioned public theorem is also fetched directly from the final dump.
    result = run('./prover/prove-rationals', str(state), str(proof))
    assert re.search(r'Exported 4 of \d+ kernel steps', result.stderr), result.stderr
    assert run('./check-solution', str(state), str(proof)).stdout.strip() == 'challenge proven'
