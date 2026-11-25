"""Finitary definitions, binder scopes, and ordinary-theory proof replay."""
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BUILDER = ROOT / 'definitions/build-four-color-finitary-challenge'
PROVER = ROOT / 'prover/prove-four-color-finitary'
NAMES = ['bulk-readback', 'bulk-readback-block', 'bulk-range-length', 'bulk-list-valid', 'bulk-fold-default', 'bulk-rule-fork', 'bulk-fold-fork', 'bulk-fold-agreement', 'bulk-fold-solution', 'bulk-rule-leaf', 'bulk-fold-leaf', 'bulk-fold-valuation', 'bulk-rule-locality'] + ['embedding-patch-geometry', 'embedding-patch-arities', 'embedding-patch-radius', 'embedding-pre-typed', 'embedding-pre-faces', 'embedding-pre-arities', 'embedding-pre-cover', 'embedding-pre-connected', 'embedding-occurs-patch', 'embedding-occurs-pre'] + ['contract-kernel-disjoint-band', 'contract-valid-off-ring', 'contract-valid-sparse', 'contract-valid-size', 'contract-valid-triad', 'contract-endpoints-empty', 'contract-size-empty', 'contract-coloring-face', 'diagram-matching-witness-data', 'color-matching-matrix-empty', 'diagram-decode-graph', 'diagram-decode-ring', 'diagram-bad-valid', 'diagram-invalid-good', 'diagram-model-empty', 'color-predecessors-empty', 'color-matching-partners-empty', 'color-move-coverage-empty', 'color-move-cover-empty', 'color-code-append-empty', 'color-code-head-empty', 'diagram-path-empty', 'diagram-seeds-empty', 'diagram-interior-empty', 'diagram-edge-irreflexive', 'diagram-colors-partition', 'minimal-map-noncolorable', 'minimal-map-eligible',
         'to-finite-map-identity', 'to-color-word-identity', 'to-color-identity',
         'to-color-word-idempotent', 'to-trace-idempotent',
         'diagram-extension-good', 'matching-involution',
         'kempe-cover-hit', 'diagram-cover-good',
         'matching-selection-closure', 'matching-chord-selection',
         'matching-selection-complement', 'matching-carrier', 'matching-restriction',
         'matching-chord-restriction', 'matching-even', 'matching-selection-union',
         'matching-edge-selection', 'matching-first-split']


NAMES = ['graph-contract-edge', 'palette-normal-prefix', 'diagram-candidate-contract'] + NAMES
NAMES = ['color-cases', 'color-distinct'] + [f'color-codec-{i}' for i in range(4)] + ['color-edge-clauses', 'color-contract-clauses'] + NAMES


def run(*args, data=None, cwd=ROOT):
    r = subprocess.run([str(x) for x in args], input=data, capture_output=True, cwd=cwd)
    assert r.returncode == 0, (args, r.stdout.decode(), r.stderr.decode())
    return r.stdout


def printed(path, mode='--math'):
    return run(ROOT / 'print-dump', mode, path).decode()


assert 'Usage:' in run(BUILDER, '--help').decode()
assert [l.split()[0] for l in run(BUILDER, '--list').decode().splitlines()] == NAMES
with tempfile.TemporaryDirectory(prefix='four-color-finitary-', dir=ROOT / 'build') as directory:
    d = Path(directory)
    base, all_defs, repeat = d / 'base.umd', d / 'all.umd', d / 'repeat.umd'
    run(ROOT / 'build-axioms', '--fragment', 'finitary', base)
    run(BUILDER, '--all', base, all_defs)
    run(BUILDER, '--all', all_defs, repeat)
    assert all_defs.read_bytes() == repeat.read_bytes()
    assert run(BUILDER, '--all', '-', '-', data=base.read_bytes()) == all_defs.read_bytes()
    axioms = lambda path: [l for l in printed(path, '--named').splitlines() if l.startswith('axiom ')]
    assert axioms(base) == axioms(all_defs)
    text = printed(all_defs)
    assert not any(name in text for name in ['rawUniv', 'complexes', 'reals', 'experiment.'])
    # N F E = identity, on the carrier; all three permutations must be exact.
    assert '(permutationOn X0 X10)' in text and '(permutationOn X0 X110)' in text and '(permutationOn X0 X111)' in text
    assert '(graphApply X110 (graphApply X111 (graphApply X10 b0))) = b0' in text
    # The orbit point remains b0 under the binder for the closed subset b1.
    assert '(b1. b0 ∈ b1)' in text
    # Components count as twice their cardinality, also for empty/disconnected maps.
    assert '(intAdd (natCard (mapComponents X)) (natCard (mapComponents X)))' in text
    assert '(not (mapColorable X))' in text
    assert '((natCard (mapDarts b0)) ∈ (natCard (mapDarts X)))' in text
    assert 'def (toFiniteMap X) = ite (isFiniteMap X) (X, emptyFiniteMap)' in text
    assert 'def (toColorWord X) = ite (isColorWord X) (X, 0)' in text
    assert 'def (diagramExtends X Y) = diagramExtensionAtTrace X (toTrace Y)' in text
    # The raw goodness interface does not normalize a flipped trace away.
    assert 'def (diagramGoodAtTrace X Y) = ((Y ∈ (traceSpace (listLength X1)))' in text
    assert 'def (matchingCover X Y) = allImpl (b0. noncrossingMatching X b0)' in text
    carrier_definition = next(l for l in text.splitlines()
                              if l.startswith('def (noncrossingMatchingOn X Y) ='))
    assert '(permutationOn X Y)' in carrier_definition
    assert 'toNat' not in carrier_definition  # retain actual port indices
    # No fictitious pairing of boundary vertices: ports are active edge positions,
    # and the mask index is the number of preceding active positions.
    assert '(natCard ((traceActive (toTrace X) (toKempeDirection Y0)) ∩ b0)) ∈ Y1' in text
    assert 'existsAnd (b1. noncrossingMatching (natCard (traceActive b0_0 b0_1)) b1)' in text
    assert '(b2. (traceFlip b0_0 (b0_1, b2)) ∈ Y)' in text
    assert '(b0. existsAnd (b1. b1 ∈ b0) (b1. diagramExtensionAtTrace X b1))' in text
    assert 'def (diagramDecode X) = ((diagramCodeGraph X), (diagramCodeRing X))' in text
    assert 'def (graphContractColoring X Y) = allImpl (b0. (upair b0_0 b0_1) ∈ X01)' in text
    assert '((toColor (graphApply Y b0_0)) = (toColor (graphApply Y b0_1))) = ((upair b0_0 b0_1) ∈ X1)' in text
    assert 'def (paletteSeenBefore X Y) = existsAnd (b0. b0 ∈ (toNat X1))' in text
    assert 'def (paletteNormal X Y) = allImpl (b0. b0 ∈ (listLength X)) (b0. palettePrefix (X, b0) Y)' in text
    assert '(graphContractColoring ((diagramCodeGraph X0), X10) Y)' in text
    assert '(paletteNormal X11 Y)' in text
    assert '(injectiveFun (diagramCodeRing X))' in text
    assert '(2 ∈ (listLength (diagramCodeRing X)))' in text
    assert 'upair (1, (p0 b0)) (0, b1)' in text
    assert 'def (diagramModelGood X Y) = ((diagramSeedEvaluation X1 (X0, (0, Y))) || (diagramCodeGood X0 Y))' in text
    assert 'def (colorMatchingMatrix X Y) = naturalRecursion (0, X)' in text
    assert '(allImpl (b1. b1 ∈ b0) (b1. not (diagramExtensionAtTrace (diagramDecode X) b1)))' in text
    assert '(b1. (traceFlip X1 (Y, b1)) ∈ (diagramBadFamily X0 X1))' in text
    assert 'def (mapContractSparse X Y) = mapSparse X (mapContractDarts X Y)' in text
    assert '(injectiveFun (functionGraph (listLength (toList Y)) (b0. mapNodeOrbit X (graphApply (toList Y) b0))))' in text
    assert '(((listLength Y) = fourColors) => (mapContractTriadExists X Y))' in text
    assert '(b0. mapContractTriad (X0, (mapContractDarts X0 Y)) b0)' in text
    assert '(b0. mapFaceAdjacent X0 (Y, b0))' in text
    # Occurrence has the exact source/target/region layout and does not assume
    # injectivity of h. Restricted connectivity starts at node(face(x)), not x.
    assert 'def (mapFaceAdjacent X Y) = existsAnd (b0. b0 ∈ (mapFaceOrbit X Y0)) (b0. (graphApply (mapEdge X) b0) ∈ (mapFaceOrbit X Y1))' in text
    assert 'def (mapConfigurationOccurs X Y) = ((mapEmbeddable X0 X1) && (mapPreembedding (X0, (Y0, (mapRingKernel X0 X1))) Y1))' in text
    assert 'def (mapPreembeddingTyped X Y) = allImpl (b0. b0 ∈ (mapDarts X0)) (b0. (graphApply Y b0) ∈ (mapDarts X10))' in text
    assert '(graphApply Y (graphApply (mapFace X0) b0)) = (graphApply (mapFace X10) (graphApply Y b0))' in text
    assert '(natCard (mapFaceOrbit X0 b0)) = (natCard (mapFaceOrbit X10 (graphApply Y b0)))' in text
    assert '(mapFaceClosure X0 (mapEdgeCentral (X0, X10) Y))' in text
    assert 'def (mapRlinkConnected X Y) = allImpl (b0. (b0_0 ∈ (mapRegion X Y)) && (b0_1 ∈ (mapRegion X Y))) (b0. existsAnd (b1. (funImage (toList b1)) ⊆ (mapRegion X Y)) (b1. mapRlinkPath X ((graphApply (mapNode X) (graphApply (mapFace X) b0_0)), (listSnoc b1 b0_1))))' in text
    assert '(b1. mapAtRadiusTwo (X, (mapRegion X Y)) (b0, b1))' in text
    pre = next(l for l in text.splitlines() if l.startswith('def (mapPreembedding X Y) ='))
    assert 'injectiveFun' not in pre
    for name in NAMES:
        challenge, proof, state = d / 'challenge.umd', d / 'proof.ump', d / 'state.umd'
        run(BUILDER, name, base, challenge)
        run(PROVER, challenge, proof, '--save-state', state)
        assert b'challenge proven' in run(ROOT / 'check-solution', challenge, proof)
        # A separately implemented checker, with no prover or definition linkage.
        assert b'challenge proven' in run(ROOT / 'build/four-color/independent-check',
                                         data=proof.read_bytes(), cwd=d)
        run(PROVER, state, proof)
        assert b'challenge proven' in run(ROOT / 'check-solution', state, proof)
    # Named pair views can differ after loading earlier library results. This
    # chain previously passed fresh but failed at a subset-membership boundary.
    previous = base
    for name in ['bulk-fold-solution', 'bulk-fold-agreement', 'bulk-rule-fork', 'bulk-fold-fork', 'bulk-fold-default', 'bulk-list-valid', 'bulk-range-length', 'bulk-readback-block', 'bulk-readback']:
        run(BUILDER, name, previous, challenge)
        run(PROVER, challenge, proof, '--save-state', state)
        assert b'challenge proven' in run(ROOT / 'check-solution', challenge, proof)
        assert b'challenge proven' in run(ROOT / 'build/four-color/independent-check',
                                         data=proof.read_bytes(), cwd=d)
        previous = state
    # Regression for automatic arity proofs of named constant dependencies:
    # the seed theorem transports traceSpace and nonzeroColors under binders.
    for name in ['diagram-extension-good', 'diagram-cover-good', 'matching-chord-selection', 'matching-restriction', 'matching-selection-union', 'matching-edge-selection']:
        run(BUILDER, name, base, challenge)
        run(PROVER, challenge, proof, '--no-cache', '--no-recipes')
        assert b'challenge proven' in run(ROOT / 'check-solution', challenge, proof)
        assert b'challenge proven' in run(ROOT / 'build/four-color/independent-check',
                                         data=proof.read_bytes(), cwd=d)
    # Disable caches only after preparing the pre-existing cardinal theory.
    # This exercises the NEW halves/evenness derivation, not reuse of its result.
    # Cold recipe-disabled construction of the old recursion/cardinality chain
    # has separate named/raw natural and membershipRecursion alignment issues.
    current = base
    for index, name in enumerate(['finite-parity-disjoint-union',
                                  'set-parity-invariant', 'finite-subset']):
        run(ROOT / 'definitions/build-cardinal-challenge', name, current, challenge)
        current = d / f'cardinal-preparation-{index}.umd'
        run(ROOT / 'prover/prove-cardinals', challenge, proof, '--save-state', current)
        assert b'challenge proven' in run(ROOT / 'check-solution', challenge, proof)
    run(ROOT / 'definitions/build-cardinal-challenge', 'finite-involution-even', current, challenge)
    run(ROOT / 'prover/prove-cardinals', challenge, proof, '--no-cache', '--no-recipes',
        '--save-state', state)
    assert b'challenge proven' in run(ROOT / 'check-solution', challenge, proof)
    assert b'challenge proven' in run(ROOT / 'build/four-color/independent-check',
                                     data=proof.read_bytes(), cwd=d)
    run(BUILDER, 'matching-even', state, challenge)
    run(PROVER, challenge, proof, '--no-cache', '--no-recipes')
    assert b'challenge proven' in run(ROOT / 'check-solution', challenge, proof)
    assert b'challenge proven' in run(ROOT / 'build/four-color/independent-check',
                                     data=proof.read_bytes(), cwd=d)
print(f'Four-color finitary: {len(NAMES)} fresh/reused proofs, both checkers, no admissions; binder/normalization/stream tests passed')
