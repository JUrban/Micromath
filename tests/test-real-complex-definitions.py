"""Definition-only real/complex catalogs: construction, scopes, reuse, guards.
These tests do not claim to prove any catalog theorem.
"""
from pathlib import Path
import subprocess

out = Path('build/real-complex-definitions/check')
out.mkdir(parents=True, exist_ok=True)

def run(*args, data=None):
    p = subprocess.run(list(map(str, args)), input=data, capture_output=True)
    assert p.returncode == 0, (args, p.stdout, p.stderr)
    assert not p.stderr, (args, p.stderr)
    return p.stdout

base = out / 'base.umd'
run('./build-axioms', '--universes', '2', base)
initial = run('./print-dump', '--named', base).decode()
axioms = [line for line in initial.splitlines() if line.startswith('axiom ')]
state = base
counts = {}
printed_parts = []
for topic in ['real', 'complex']:
    builder = './definitions/build-' + topic + '-challenge'
    names = [line.split()[0] for line in run(builder, '--list').decode().splitlines()]
    counts[topic] = len(names)
    for name in names:
        target = out / (name + '.umd')
        run(builder, name, state, target)
        repeated = out / 'repeated.umd'
        run(builder, name, target, repeated)
        assert target.read_bytes() == repeated.read_bytes(), name
        # No axioms added by any recipe, including dependencies.
        printed = run('./print-dump', '--named', target).decode()
        assert [l for l in printed.splitlines() if l.startswith('axiom ')] == axioms, name
        fresh = out / "fresh-print.umd"
        run(builder, name, base, fresh)
        printed_parts.append(run("./print-dump", "--math", fresh).decode())
        state = target

printed = '\n'.join(printed_parts)
# Multiplication uses the supremum's actual union, not a second cut product.
assert all(name not in printed for name in ['cutPositiveMul', 'cutAdd', 'cutNeg', 'cutPositiveInv'])
assert 'def (realProductLowerSet X Y) = bigunion (image ' in printed

expected = [
    'def (challenge X Y) = (((realSupDefined X) && (Y < (realSup X))) => (existsAnd (b0. b0 ∈ X) (b0. Y < b0)))',
    'def (X min Y) = realNeg ((realNeg X) max (realNeg Y))',
    'def (realNeg X) = realSup (realNegFamily (realCut X))',
    'def (realSumLowerSet X Y) = bigunion (image ',
    'def (realNegLowerSet X) = bigunion (image ',
    'def (realInverseLowerSet X) = bigunion (image ',
    'def (realAdd X Y) = realSupOver (cartProd (realCut X) (realCut Y)) (b0. ratAdd b0_0 b0_1)',
    'def (realSupOver X (b0. Y b0)) = realSup (image X (b0. Y b0))',
    'def (realMax X Y) = realSup (upair (toReal X) (toReal Y))',
    'def (realLe X Y) = ((realMax X Y) = (toReal Y))',
    'def (toReal X) = ite (real X) (X, 0)',
    'def (toCpx X) = ite (complex X) (X, 0)',
    'def (rationalCut X) = select rationals (b0. ratLess b0 X)',
    'def dedekindCuts = select (powerset rationals) (b0. dedekindCut b0)',
    'def reals = image dedekindCuts (b0. realEncode b0)',
    'def complexes = image (cartProd reals reals) (b0. cpxPair b0_0 b0_1)',
    'allImpl (b0. b0 ∈ X) (b0. existsAnd (b1. b1 ∈ X) (b1. ratLess b0 b1))',
]
for text in expected:
    assert text in printed, text
(out / 'catalog.txt').write_text(printed)
# Public entry points work from bare axioms too, and the resulting bytes are
# deterministic independently of earlier challenges or a saved prover library.
for topic, name in [('real', 'real-sup-least'), ('complex', 'cpx-norm-mul')]:
    builder = './definitions/build-' + topic + '-challenge'
    fresh = out / ('fresh-' + topic + '.umd')
    run(builder, name, base, fresh)
    stream = run(builder, name, '-', '-', data=base.read_bytes())
    assert stream == fresh.read_bytes()
    for spec in ['w', 'V']:
        foundation = out / (spec + '.umd')
        run('./build-axioms', '--universes', spec, foundation)
        run(builder, name, foundation, out / ('supported-' + topic + '.umd'))
    for flags in [('--universes', '0'), ('--fragment', 'finitary')]:
        foundation = out / 'unsupported.umd'
        run('./build-axioms', *flags, foundation)
        rejected = out / 'rejected.umd'
        rejected.unlink(missing_ok=True)
        p = subprocess.run([builder, name, str(foundation), str(rejected)], capture_output=True)
        assert p.returncode != 0 and not rejected.exists()
        if flags[1] == '0':
            assert b'univ(0) requires at least one universe' in p.stderr
# Full named catalogs preserve every statement, without a checker challenge
# role. Only the selected arithmetic layer receives infix notation.
real_catalog = out / 'all-reals.umd'
complex_catalog = out / 'all-complexes.umd'
run('./definitions/build-real-challenge', '--all', base, real_catalog)
real_text = run('./print-dump', '--math', real_catalog).decode()
assert real_text.count('def (challenge_') + real_text.count('def challenge_') == counts['real']
assert 'def (challenge_real_add_comm X Y) = ((X + Y) = (Y + X))' in real_text
run('./definitions/build-complex-challenge', '--all', real_catalog, complex_catalog)
complex_text = run('./print-dump', '--math', complex_catalog).decode()
# Nullary challenge declarations do not have an argument list.
assert complex_text.count('def (challenge_') + complex_text.count('def challenge_') == sum(counts.values())
assert 'def (challenge_cpx_add_comm X Y) = ((X + Y) = (Y + X))' in complex_text
assert 'def (challenge_real_add_comm X Y) = ((realAdd X Y) = (realAdd Y X))' in complex_text
for topic, source in [('real', real_catalog), ('complex', complex_catalog)]:
    again = out / 'catalog-again.umd'
    run('./definitions/build-' + topic + '-challenge', '--all', source, again)
    assert source.read_bytes() == again.read_bytes()

print('Definition catalogs and arithmetic notation checked:', counts)

# The nullary carrier challenge requires univ(1), including a full catalog.
one=out/'one-universe.umd'
run('./build-axioms','--universes','1',one)
for name in ['real-set-in-universe','--all']:
    rejected=out/'rejected-one.umd';rejected.unlink(missing_ok=True)
    p=subprocess.run(['./definitions/build-real-challenge',name,str(one),str(rejected)],capture_output=True)
    assert p.returncode and b'at least two universes' in p.stderr and not rejected.exists()
assert 'def challenge_real_set_in_universe = (reals ∈ (univ 1))' in real_text

# The complex carrier uses the same second universe as the real carrier.
assert 'def challenge_cpx_set_in_universe = (complexes ∈ (univ 1))' in complex_text
for name in ['cpx-set-in-universe','--all']:
    rejected=out/'rejected-complex-carrier.umd'
    rejected.unlink(missing_ok=True)
    p=subprocess.run(['./definitions/build-complex-challenge',name,str(one),str(rejected)],capture_output=True)
    assert p.returncode and b'at least two universes' in p.stderr and not rejected.exists()
