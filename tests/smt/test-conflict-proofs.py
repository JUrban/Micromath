"""Replay C-produced congruence certificates with the independent kernel checker."""
from pathlib import Path
import random
import re
import subprocess
import tempfile
from workloads import problem, small, wide, cyclic, chain


def run(args, good=True):
    p = subprocess.run(args, capture_output=True, text=True)
    assert (p.returncode == 0) == good, (args, p.stdout, p.stderr)
    return p


signature = '(declare-const a U) (declare-const b U) (declare-const c U) (declare-fun f (U) U)'
fixtures = [Path('smt/example.primo').read_text(), Path('smt/branching.primo').read_text(),
            Path('smt/cyclic.primo').read_text(), small(16), wide(16), wide(17, False), cyclic(32), chain(16),
            problem(signature, ['(not (= a a))', 'false', '(= a b) (not (= b a))']),
            problem(signature, []),
            problem('(declare-const |odd name| U) (declare-const challenge U) (declare-const conflict1 U)',
                    ['(= |odd name| challenge) (not (= challenge |odd name|))']),
            problem(signature, ['true (= a b) (= a b) (not (= (f a) (f b)))']),
            Path('smt/cejtin.primo').read_text()]
# Vary directions, branch shape, redundant assumptions and merging order.
rng = random.Random(314159)
for _ in range(12):
    n = rng.randrange(2, 10)
    sig = ' '.join(f'(declare-const c{i} U)' for i in range(n+1)) + ' (declare-fun h (U U) U)'
    assumptions = [f'(= c{i} c{i+1})' if rng.randrange(2) else f'(= c{i+1} c{i})' for i in range(n)]
    rng.shuffle(assumptions)
    assumptions.append(f'(not (= (h c0 c{n}) (h c{n} c0)))')
    fixtures.append(problem(sig, [' '.join(assumptions)]))

with tempfile.TemporaryDirectory(prefix='micromath-smt-proof-test-') as tmp:
    root = Path(tmp)
    foundation, source, goal, proof = [root/name for name in ('axioms.umd','input.primo','goal.umd','proof.ump')]
    run(['./build-axioms', '--fragment', 'equality', str(foundation)])
    certificates = 0
    function_preparation = {}
    for i, fixture in enumerate(fixtures):
        source.write_text(fixture)
        snapshots = []
        for mode in ('eq','eq-meet','ite','ite-meet'):
            flags = ['--'+mode]
            if i == 2: flags += ['--raw', '--no-recipes']  # independent fallback derivation/replay
            output = run(['./smt/prove-conflicts', str(foundation), str(source), str(goal), str(proof), *flags])
            if i in (0,3):  # same f in one vs sixteen distinct conflicts: build its lemma once
                function_preparation[i,mode] = int(re.search(r'function_lemmas (\d+)', output.stderr)[1])
            assert run(['./check-solution', str(goal), str(proof)]).stdout.strip() == 'challenge proven'
            snapshots.append(goal.read_bytes())
            certificates += 1
        assert all(s == snapshots[0] for s in snapshots), 'backend changed the statement'
    for mode in ('eq','eq-meet','ite','ite-meet'):
        assert function_preparation[0,mode] == function_preparation[3,mode]
    # Stronger foundations work; weaker ones and invalid conflicts fail.
    run(['./build-axioms', '--fragment', 'finitary', str(foundation)])
    source.write_text(fixtures[1])
    run(['./smt/prove-conflicts', str(foundation), str(source), str(goal), str(proof)])
    assert 'challenge proven' in run(['./check-solution', str(goal), str(proof)]).stdout
    run(['./build-axioms', '--fragment', 'bool', str(foundation)])
    run(['./smt/prove-conflicts', str(foundation), str(source), str(goal), str(proof)], good=False)
    saved = proof.read_bytes(), goal.read_bytes()
    source.write_text(problem(signature, ['(= (f a) (f b)) (not (= a b))']))
    p = run(['./smt/prove-conflicts', str(foundation), str(source), str(goal), str(proof)], good=False)
    assert 'conflict 1 is consistent' in p.stderr
    assert saved == (proof.read_bytes(), goal.read_bytes())
    # The conflict checker cannot use the CNF or earlier conflicts as premises.
    source.write_text(problem(signature, ['(= a b) (not (= a b))', '(not (= a b))'], '(clause (= a b))'))
    p = run(['./smt/check-conflicts', str(source), '--explain'], good=False)
    assert 'conflict 2 is consistent' in p.stderr
print(f'C congruence proofs: {certificates+1} certificates independently replayed; cyclic chains, tuples, names, isolated guards and foundations passed.')
