"""Definition-only checks; no Jordan/topology theorem is claimed proven."""
from pathlib import Path
import subprocess

out = Path('build/jordan/check')
out.mkdir(parents=True, exist_ok=True)
builder = './definitions/build-jordan-challenge'


def run(*args, data=None):
    p = subprocess.run(list(map(str, args)), input=data, capture_output=True)
    assert p.returncode == 0, (args, p.stdout, p.stderr)
    assert not p.stderr, (args, p.stderr)
    return p.stdout


def axioms(path):
    return [s for s in run('./print-dump', '--named', path).splitlines()
            if s.startswith(b'axiom ')]


base = out / 'base.umd'
run('./build-axioms', '--universes', '1', base)
original = axioms(base)
names = [line.split()[0] for line in run(builder, '--list').decode().splitlines()]
assert len(names) == 1276
assert {'jordan-curve', 'jordan-crosscut-with-boundary-arcs', 'drawn-ear-insertion'} <= set(names)
assert {'plane-side-reversal', 'plane-side-endpoints', 'plane-half-ball-connected'} <= set(names)
assert not {'plane-polygonal-edge-and-turn', 'plane-polygonal-sides-joined', 'square-retained-turn'} & set(names)
for name in names:
    dest, repeat = out / (name + '.umd'), out / 'repeat.umd'
    run(builder, name, base, dest)
    assert axioms(dest) == original, name
    run(builder, name, dest, repeat)
    assert dest.read_bytes() == repeat.read_bytes(), name
    assert run(builder, name, '-', '-', data=base.read_bytes()) == dest.read_bytes()
    run('./print-dump', '--math', dest)

# Attainment is part of the extrema contract: four points of the image,
# not merely four loose scalar bounds. The target only assumes simplicity.
extrema = run('./print-dump', '--math', out / 'closed-curve-coordinate-extrema.umd').decode()
assert '((Y00 ∈ X) && (Y01 ∈ X)) && ((Y10 ∈ X) && (Y11 ∈ X))' in extrema
assert '((realPart Y00) <= (realPart b0))' in extrema
assert '((realPart b0) <= (realPart Y01))' in extrema
assert '((imagPart Y10) <= (imagPart b0))' in extrema
assert '((imagPart b0) <= (imagPart Y11))' in extrema
assert 'def (challenge X Y) = ((simpleClosedCurve X) => (exists (b0. coordinateExtremaC (curveImage X) b0)))' in extrema

# Strict spans are proved for any supplied attained-extrema record. No
# separation/interior assumption is added to the simple-closed premise.
span = run('./print-dump', '--math', out / 'closed-curve-positive-span.umd').decode()
assert 'def (challenge X Y) = (((simpleClosedCurve X) && (coordinateExtremaC (curveImage X) Y)) => (((realPart Y00) < (realPart Y01)) && ((imagPart Y10) < (imagPart Y11))))' in span
for axis in ('real', 'imag'):
    ivt = run('./print-dump', '--math', out / f'connected-{axis}-intermediate.umd').decode()
    assert 'existsAnd (b0. b0 ∈ X)' in ivt
    assert f'({axis}Part b0) = Y0' in ivt

# The outer-crosscut challenge has only the simple-closed premise. Its paired
# witness retains the extrema and exact contacts for the next crosscut.
outer = run('./print-dump', '--math', out / 'closed-curve-outer-crosscut.umd').decode()
assert 'def (challenge X Y) = ((simpleClosedCurve X) => (existsAnd (b0. coordinateExtremaC (curveImage X) b0_0) (b0. outerCrosscutC ((curveImage X), b0_0) b0_1)))' in outer
assert '(((curveImage Y) ∩ X0) = (upair (graphApply Y 0) (graphApply Y 1)))' in outer
assert '((imagPart (graphApply Y 0)) = (imagPart X111))' in outer
assert '((imagPart (graphApply Y 1)) = (imagPart X110))' in outer
assert '((realPart X101) < (realPart b0))' in outer

# Middle/outer crosscuts retain all four parametrized arcs and the attained
# extrema. The only premise is the original simple closed curve.
two = run('./print-dump', '--math', out / 'closed-curve-two-crosscuts.umd').decode()
assert 'def (challenge X Y) = ((simpleClosedCurve X) => (existsAnd (b0. coordinateExtremaC (curveImage X) b0_0) (b0. twoCrosscutsC ((curveImage X), b0_0) b0_1)))' in two
assert '(outerCrosscutC X Y10)' in two
assert '(arcDecompositionC X0 Y0)' in two
assert '(arcTargetContactsC Y11 ((curveImage Y00), (curveImage Y01)))' in two
assert '((curveImage Y11) ∩ X0)' in two
assert '(disjoint (curveImage Y11) (curveImage Y10))' in two

# Five-arc assembly keeps the connected-complement assumption explicit.
five = run('./print-dump', '--math', out / 'connected-complement-five-arcs.umd').decode()
assert 'def (challenge X Y) = (((simpleClosedCurve X) && (connectedC (cpxComplement (curveImage X)))) => (existsAnd (b0. coordinateExtremaC (curveImage X) b0_0) (b0. fiveArcsC ((curveImage X), b0_0) b0_1)))' in five
assert '(twoCrosscutsC X Y0)' in five
assert '(crosscutJoinC (X0, (Y011, Y010)) Y1)' in five
assert '(arcTargetContactsC Y ((curveImage X10), (curveImage X11)))' in five
assert '((curveImage Y) ⊆ (cpxComplement X0))' in five

# The five-arc incidence theorem has the full checked embedding contract;
# disconnectedness itself assumes only simplicity of the original curve.
embedding = run('./print-dump', '--math', out / 'five-arcs-k33-embedding.umd').decode()
assert 'def (challenge X Y) = ((fiveArcsC X Y) => (exists (b0. k33EmbeddingC b0_0 b0_1)))' in embedding
separation = run('./print-dump', '--math', out / 'jordan-complement-disconnected.umd').decode()
assert 'def (challenge X Y) = ((simpleClosedCurve X) => (not (connectedC (cpxComplement (curveImage X)))))' in separation

# Exact two-component assembly retains the plane typing premise in the
# general lemma, and supplies precisely the existing Jordan consumer's witness.
count = run('./print-dump', '--math', out / 'two-path-components-from-bounds.umd').decode()
assert 'def (challenge X Y) = (((X ⊆ complexes) && ((not (connectedC X)) && (atMostTwoPathComponentsC X))) => (exists (b0. twoPathComponentsC X b0)))' in count
witness = '(exists (b0. twoPathComponentsC (cpxComplement (curveImage X)) b0))'
two_components = run('./print-dump', '--math', out / 'jordan-two-path-components.umd').decode()
assert f'def (challenge X Y) = ((simpleClosedCurve X) => {witness})' in two_components
consumer = run('./print-dump', '--math', out / 'jordan-from-path-components.umd').decode()
assert f'def (challenge X Y) = (((simpleClosedCurve X) && {witness}) =>' in consumer

# Both closure equalities must use the caller's component record. The local
# corollary must preserve both mark orders and test the original curve trace.
boundary = run('./print-dump', '--math', out / 'jordan-common-boundary.umd').decode()
assert ('def (challenge X Y) = (((simpleClosedCurve X) && (twoComponentsC (cpxComplement (curveImage X)) Y)) '
        '=> (((closureC Y0) = (Y0 ∪ (curveImage X))) && ((closureC Y1) = (Y1 ∪ (curveImage X)))))') in boundary
for name, curve in (('jordan-transverse-separation', 'X'), ('jordan-transverse-separation-with-components', 'X0')):
    dump = run('./print-dump', '--math', out / f'{name}.umd').decode()
    statement = next(line for line in dump.splitlines() if line.startswith('def (challenge X Y)'))
    trace = f'(curveImage {curve})'
    assert f'(b0. (b0 ∈ {trace}) = ((planeSideValue (Y00, Y010) b0) = 0))' in statement
    assert '(((0 < (planeSideValue (Y00, Y010) Y10)) && ((planeSideValue (Y00, Y010) Y11) < 0)) || (((planeSideValue (Y00, Y010) Y10) < 0) && (0 < (planeSideValue (Y00, Y010) Y11))))' in statement
    assert statement.endswith(f'=> (not (pathJoinedC Y1 (cpxComplement {trace}))))')
    assert (f'(twoComponentsC (cpxComplement {trace}) X1)' in statement) == (curve == 'X0')

# Finite walks use n+1 vertices and include their start even when n=0.
walk = run('./print-dump', '--math', out / 'zero-walk-valid.umd').decode()
assert 'def (rectilinearWalkC X) = ((isList X) && ((not ((listLength X) = 0))' in walk
assert 'allImpl (b0. b0 ∈ (walkLength X))' in walk
trace = run('./print-dump', '--math', out / 'zero-walk-trace.umd').decode()
assert 'def (walkTraceC X) = ((singleton (walkStartC X)) ∪ (iunion (toNat (walkLength X))' in trace
edge = run('./print-dump', '--math', out / 'axis-curve-endpoints.umd').decode()
assert '((graphApply (axisCurveC X Y) 0) = (toCpx X))' in edge
assert '((graphApply (axisCurveC X Y) 1) = (toCpx Y))' in edge

joined = run('./print-dump', '--math', out / 'rectilinear-joined-reflexive.umd').decode()
assert 'def (rectilinearJoinedC X Y) = existsAnd (b0. walkInC b0 Y) (b0. ((walkStartC b0) = X0) && ((walkEndC b0) = X1))' in joined
assert 'def (walkInC X Y) = ((rectilinearWalkC X) && ((walkTraceC X) ⊆ Y))' in joined

edge_walk = run('./print-dump', '--math', out / 'edge-walk-endpoints.umd').decode()
assert 'def (edgeWalkC X Y) = appendWalkC (zeroWalkC X) Y' in edge_walk
assert '((walkEndC (edgeWalkC X Y)) = (toCpx Y))' in edge_walk

append = run('./print-dump', '--math', out / 'append-walk-function.umd').decode()
assert 'def (appendWalkC X Y) = listSnoc X (toCpx Y)' in append
append_valid = run('./print-dump', '--math', out / 'append-walk-valid.umd').decode()
assert 'def (challenge X Y) = (((rectilinearWalkC X) && (axisAlignedC (walkEndC X) Y)) => (rectilinearWalkC (appendWalkC X Y)))' in append_valid
append_trace = run('./print-dump', '--math', out / 'append-walk-trace.umd').decode()
assert '((walkTraceC (appendWalkC X Y)) = ((walkTraceC X) ∪ (axisTraceC (walkEndC X) (toCpx Y))))' in append_trace
ball_walk = run('./print-dump', '--math', out / 'ball-rectilinear-joined.umd').decode()
assert 'def (challenge X Y) = (((X0 ∈ (cpxBall Y0 Y1)) && (X1 ∈ (cpxBall Y0 Y1))) => (rectilinearJoinedC X (cpxBall Y0 Y1)))' in ball_walk
region = run('./print-dump', '--math', out / 'rectilinear-component-open.umd').decode()
assert 'def (rectilinearComponentC X Y) = select Y (b0. rectilinearJoinedC (X, b0) Y)' in region
assert 'def (challenge X Y) = ((openC Y) => (openC (rectilinearComponentC X Y)))' in region
grid = run('./print-dump', '--math', out / 'next-coordinate-interval.umd').decode()
assert 'def (challenge X Y) = (((nextCoordinateR X Y0) && ((Y1 ∈ Y0) && (Y1 ∈ (realInterval X0 X1)))) => ((Y1 = X0) || (Y1 = X1)))' in grid
assert '(allImpl (b0. b0 ∈ Y) (b0. not ((X0 < b0) && (b0 < X1))))' in grid
vertices = run('./print-dump', '--math', out / 'grid-edge-vertices.umd').decode()
assert 'def (gridVertexC X Y) = ((X ∈ complexes) && (((realPart X) ∈ Y0) && ((imagPart X) ∈ Y1)))' in vertices
assert 'def (challenge X Y) = ((gridEdgeC X Y) => ((gridVertexC X0 Y) && (gridVertexC X1 Y)))' in vertices
segment = run('./print-dump', '--math', out / 'vertical-segment-coordinates.umd').decode()
assert 'def (challenge X Y) = ((Y1 ∈ (curveImage (verticalSegment X Y0))) => (((realPart Y1) = (toReal Y0)) && ((imagPart Y1) ∈ (realInterval (X0 min X1) (X0 max X1)))))' in segment
endpoint = run('./print-dump', '--math', out / 'grid-edge-vertex-endpoint.umd').decode()
assert 'def (challenge X Y) = (((gridEdgeC X0 Y) && ((gridVertexC X1 Y) && (X1 ∈ (axisTraceC X00 X01)))) => ((X1 = X00) || (X1 = X01)))' in endpoint
coordinate_eq = run('./print-dump', '--math', out / 'complex-coordinate-equality.umd').decode()
assert 'def (challenge X Y) = ((((X ∈ complexes) && (Y ∈ complexes)) && (((realPart X) = (realPart Y)) && ((imagPart X) = (imagPart Y)))) => (X = Y))' in coordinate_eq
crossing = run('./print-dump', '--math', out / 'grid-transverse-intersection.umd').decode()
assert 'def (challenge X Y) = ((((gridEdgeC X0 Y0) && (gridEdgeC X1 Y0)) && ((((realPart X00) = (realPart X01)) && ((imagPart X10) = (imagPart X11))) && ((Y1 ∈ (axisTraceC X00 X01)) && (Y1 ∈ (axisTraceC X10 X11))))) => (((Y1 = X00) || (Y1 = X01)) && ((Y1 = X10) || (Y1 = X11))))' in crossing
overlap = run('./print-dump', '--math', out / 'next-coordinate-overlap.umd').decode()
assert 'def (challenge X Y) = ((((nextCoordinateR X0 Y0) && (nextCoordinateR X1 Y0)) && ((Y1 ∈ (realInterval X00 X01)) && (Y1 ∈ (realInterval X10 X11)))) => (((X00 = X10) && (X01 = X11)) || (((Y1 = X00) || (Y1 = X01)) && ((Y1 = X10) || (Y1 = X11)))))' in overlap
unoriented = run('./print-dump', '--math', out / 'grid-neighbor-overlap.umd').decode()
assert 'def (challenge X Y) = ((((gridNeighborR X0 Y0) && (gridNeighborR X1 Y0)) && ((Y1 ∈ (realInterval (X00 min X01) (X00 max X01))) && (Y1 ∈ (realInterval (X10 min X11) (X10 max X11))))) => ((((X00 = X10) && (X01 = X11)) || ((X00 = X11) && (X01 = X10))) || (((Y1 = X00) || (Y1 = X01)) && ((Y1 = X10) || (Y1 = X11)))))' in unoriented
intersection = run('./print-dump', '--math', out / 'grid-edge-intersection.umd').decode()
assert 'def (challenge X Y) = ((((gridEdgeC X0 Y0) && (gridEdgeC X1 Y0)) && ((Y1 ∈ (axisTraceC X00 X01)) && (Y1 ∈ (axisTraceC X10 X11)))) => ((((X00 = X10) && (X01 = X11)) || ((X00 = X11) && (X01 = X10))) || (((Y1 = X00) || (Y1 = X01)) && ((Y1 = X10) || (Y1 = X11)))))' in intersection
minimum = run('./print-dump', '--math', out / 'finite-real-minimum.umd').decode()
assert 'def (leastReal X Y) = ((real X) && ((X ∈ Y) && (allImpl (b0. b0 ∈ Y) (b0. X <= b0))))' in minimum
assert 'def (realSetMinimum X) = choice (b0. leastReal b0 X)' in minimum
assert 'def (challenge X Y) = (((finite X) && ((X ⊆ reals) && (not (X = 0)))) => (leastReal (realSetMinimum X) X))' in minimum
successor = run('./print-dump', '--math', out / 'finite-next-coordinate-bounded.umd').decode()
assert 'def (upperCoordinatesR X Y) = select Y (b0. X < b0)' in successor
assert 'def (followingCoordinateR X Y) = realSetMinimum (upperCoordinatesR X Y)' in successor
assert 'def (challenge X Y) = (((finite Y) && ((Y ⊆ reals) && (((X0 ∈ Y) && (X1 ∈ Y)) && (X0 < X1)))) => ((nextCoordinateR (X0, (followingCoordinateR X0 Y)) Y) && ((followingCoordinateR X0 Y) <= X1)))' in successor
tail_count = run('./print-dump', '--math', out / 'next-coordinate-cardinality.umd').decode()
assert 'def (challenge X Y) = (((finite Y) && ((Y ⊆ reals) && (nextCoordinateR X Y))) => ((natural (card (upperCoordinatesR X1 Y))) && ((card (upperCoordinatesR X0 Y)) = (succ (card (upperCoordinatesR X1 Y))))))' in tail_count
split_interval = run('./print-dump', '--math', out / 'interval-split.umd').decode()
assert 'def (challenge X Y) = (((X0 <= X1) && (X1 <= Y)) => ((realInterval X0 Y) = ((realInterval X0 X1) ∪ (realInterval X1 Y))))' in split_interval
coordinate_walk = run('./print-dump', '--math', out / 'append-coordinate-walk.umd').decode()
assert 'def (coordinateWalkR X Y) = ((rectilinearWalkC X) && ((Y ⊆ reals) && (((funImage X) ⊆ Y) && (walkEdges X (b0. nextCoordinateR b0 Y)))))' in coordinate_walk
assert 'def (challenge X Y) = (((coordinateWalkR X0 Y) && (nextCoordinateR ((walkEndC X0), X1) Y)) => (coordinateWalkR (appendWalkC X0 X1) Y))' in coordinate_walk
progress = run('./print-dump', '--math', out / 'advance-coordinate-walk.umd').decode()
assert 'def (advanceCoordinateWalkR X Y) = appendWalkC X (followingCoordinateR (walkEndC X) Y)' in progress
assert 'def (challenge X Y) = (((finite Y) && ((coordinateWalkR X Y) && (not ((upperCoordinatesR (walkEndC X) Y) = 0)))) => ((coordinateWalkR (advanceCoordinateWalkR X Y) Y) && (((walkStartC (advanceCoordinateWalkR X Y)) = (walkStartC X)) && ((nextCoordinateR ((walkEndC X), (walkEndC (advanceCoordinateWalkR X Y))) Y) && ((natural (card (upperCoordinatesR (walkEndC (advanceCoordinateWalkR X Y)) Y))) && ((card (upperCoordinatesR (walkEndC X) Y)) = (succ (card (upperCoordinatesR (walkEndC (advanceCoordinateWalkR X Y)) Y)))))))))' in progress
finite_walk = run('./print-dump', '--math', out / 'finite-coordinate-walk.umd').decode()
assert 'def (challenge X Y) = (((finite Y) && ((Y ⊆ reals) && (((X0 ∈ Y) && (X1 ∈ Y)) && (X0 <= X1)))) => (existsAnd (b0. coordinateWalkR b0 Y) (b0. ((walkStartC b0) = X0) && ((walkEndC b0) = X1))))' in finite_walk
range_bound = run('./print-dump', '--math', out / 'coordinate-walk-range-bounds.umd').decode()
assert 'def (challenge X Y) = ((coordinateWalkR X Y) => ((funImage X) ⊆ (realInterval (walkStartC X) (walkEndC X))))' in range_bound
polygonal = run('./print-dump', '--math', out / 'open-connected-rectilinear-joined.umd').decode()
assert 'def (challenge X Y) = (((openC Y) && ((connectedC Y) && ((X0 ∈ Y) && (X1 ∈ Y)))) => (rectilinearJoinedC X Y))' in polygonal

local = run('./print-dump', '--math', out / 'relative-open-local.umd').decode()
assert 'def (challenge X Y) = ((openInC X Y) = ((X ⊆ Y) && ((X ⊆ complexes) && (allImpl (b0. b0 ∈ X) (b0. existsAnd (b1. (real b1) && (0 < b1)) (b1. ((cpxBall b0 b1) ∩ Y) ⊆ X))))))' in local
preimage = run('./print-dump', '--math', out / 'continuous-preimage-open.umd').decode()
assert 'def (curvePreimage X Y) = select reals (b0. (graphApply X b0) ∈ Y)' in preimage
assert 'def (challenge X Y) = (((continuousRC X) && (openC Y)) => (openInC (curvePreimage X Y) reals))' in preimage

image = run('./print-dump', '--math', out / 'continuous-image-connected.umd').decode()
assert 'def (curveImageOn X Y) = image Y (b0. graphApply X b0)' in image
assert 'def (challenge X Y) = (((continuousRC X) && ((Y ⊆ reals) && (connectedC Y))) => (connectedC (curveImageOn X Y)))' in image
interval_image = run('./print-dump', '--math', out / 'continuous-interval-image.umd').decode()
assert 'def (challenge X Y) = ((continuousRC X) => (connectedC (curveImageOn X (realInterval Y0 Y1))))' in interval_image
curve_image = run('./print-dump', '--math', out / 'continuous-curve-image.umd').decode()
assert 'def (challenge X Y) = ((continuousRC X) => (connectedC (curveImage X)))' in curve_image

criterion = run('./print-dump', '--math', out / 'connected-by-subsets.umd').decode()
assert 'def (challenge X Y) = (((X ⊆ complexes) && (allImpl (b0. (b0_0 ∈ X) && (b0_1 ∈ X)) (b0. existsAnd (b1. connectedC b1) (b1. (b1 ⊆ X) && (((p0 b0) ∈ b1) && ((p1 b0) ∈ b1)))))) => (connectedC X))' in criterion
for axis, body in [('horizontal', 'cpxPair b0 X'), ('vertical', 'cpxPair X b0')]:
    coordinate = run('./print-dump', '--math', out / ('nonexpansive-' + axis + '.umd')).decode()
    assert 'def (' + axis + 'Curve X) = functionGraph reals (b0. ' + body + ')' in coordinate

compact = run('./print-dump', '--math', out / 'interval-compact.umd').decode()
for expected in [
    'def (openCoverC X Y) = ((X ⊆ (bigunion Y)) && (allImpl (b0. b0 ∈ Y) (b0. openC b0)))',
    'def (finiteSubcoverC X Y) = existsAnd (b0. finite b0) (b0. (b0 ⊆ Y) && (X ⊆ (bigunion b0)))',
    'def (compactC X) = ((X ⊆ complexes) && (allImpl (b0. openCoverC X b0) (b0. finiteSubcoverC X b0)))',
    'def (challenge X Y) = compactC (realInterval X Y)',
]:
    assert expected in compact, expected

union_cover = run('./print-dump', '--math', out / 'finite-subcover-union.umd').decode()
assert 'def (challenge X Y) = (((finiteSubcoverC X0 Y) && (finiteSubcoverC X1 Y)) => (finiteSubcoverC (X0 ∪ X1) Y))' in union_cover
# Binder transport keeps the indexed function's argument and drops only the
# existential index-set binder. The envelope is a plain set construction.
indexed = run('./print-dump', '--math', out / 'finite-subcover-indexed.umd').decode()
assert 'def (challenge X (b0. Y b0)) = ((finiteSubcoverC X0 (image X1 (b0. Y b0))) => (existsAnd (b0. finite b0) (b0. (b0 ⊆ X1) && (X0 ⊆ (bigunion (image b0 (b1. Y b1)))))))' in indexed
envelope = run('./print-dump', '--math', out / 'relative-open-envelope.umd').decode()
assert 'def (openEnvelopeC X Y) = bigunion (select (powerset complexes) (b0. (openC b0) && ((b0 ∩ Y) ⊆ X)))' in envelope
assert 'def (challenge X Y) = ((openInC X Y) => (X = ((openEnvelopeC X Y) ∩ Y)))' in envelope
hausdorff = run('./print-dump', '--math', out / 'plane-hausdorff.umd').decode()
assert 'def (challenge X Y) = ((((X ∈ complexes) && (Y ∈ complexes)) && (not (X = Y))) => (exists (b0. ((openC b0_0) && (openC b0_1)) && (((X ∈ b0_0) && (Y ∈ b0_1)) && (disjoint b0_0 b0_1)))))' in hausdorff
separated = run('./print-dump', '--math', out / 'point-separated-union.umd').decode()
assert 'def (pointSeparatedC X Y) = existsAnd (b0. openC b0) (b0. (X ∈ b0) && (disjoint b0 Y))' in separated
closed = run('./print-dump', '--math', out / 'compact-closed.umd').decode()
assert 'def (closedC X) = ((X ⊆ complexes) && (openC (cpxComplement X)))' in closed
finite_separation = run('./print-dump', '--math', out / 'point-separated-finite.umd').decode()
assert 'def (challenge X Y) = (((X ∈ complexes) && ((finite Y) && (allImpl (b0. b0 ∈ Y) (b0. pointSeparatedC X b0)))) => (pointSeparatedC X (bigunion Y)))' in finite_separation
compact_separation = run('./print-dump', '--math', out / 'compact-point-separation.umd').decode()
assert 'def (challenge X Y) = (((compactC Y) && ((X ∈ complexes) && (not (X ∈ Y)))) => (pointSeparatedC X Y))' in compact_separation
bounded = run('./print-dump', '--math', out / 'compact-bounded.umd').decode()
assert 'def (boundedC X) = existsAnd (b0. (real b0) && (0 < b0)) (b0. X ⊆ (cpxBall 0 b0))' in bounded
assert 'def (challenge X Y) = ((compactC X) => (boundedC X))' in bounded
compact_union = run('./print-dump', '--math', out / 'compact-union.umd').decode()
assert 'def (challenge X Y) = (((compactC X) && (compactC Y)) => (compactC (X ∪ Y)))' in compact_union

extension = run('./print-dump', '--math', out / 'finite-subcover-adjoin.umd').decode()
assert 'def (challenge X Y) = (((finiteSubcoverC X0 Y) && (X1 ∈ Y)) => (finiteSubcoverC (X0 ∪ X1) Y))' in extension
singleton_interval = run('./print-dump', '--math', out / 'interval-singleton.umd').decode()
assert 'def (challenge X Y) = ((realInterval X X) = (singleton (toReal X)))' in singleton_interval

text = run('./print-dump', '--math', out / 'jordan-curve.umd').decode()
# Inspect the public semantic boundary and all alternated binder scopes.
expected = [
    'def (mapRC X) = ((function X) && (((domain X) = reals) && ((funImage X) ⊆ complexes)))',
    'def (continuousAtRC X Y) = allImpl (b0. (real b0) && (0 < b0)) (b0. existsAnd (b1. (real b1) && (0 < b1)) (b1. allImpl (b2. (real b2) && ((realAbs (b2 - Y)) < b1)) (b2. (cpxMaxDist (graphApply X b2) (graphApply X Y)) < b0)))',
    'def (continuousRC X) = ((mapRC X) && (allImpl (b0. real b0) (b0. continuousAtRC X b0)))',
    'def (curveImage X) = image unitInterval (b0. graphApply X b0)',
    'def (openC X) = ((X ⊆ complexes) && (allImpl (b0. b0 ∈ X) (b0. existsAnd (b1. (real b1) && (0 < b1)) (b1. (cpxBall b0 b1) ⊆ X))))',
    'def (openInC X Y) = ((X ⊆ Y) && (existsAnd (b0. openC b0) (b0. X = (b0 ∩ Y))))',
    '(b0. ((graphApply X b0_0) = (graphApply X b0_1)) => (b0_0 = b0_1))',
    'def (connectedC X) = ((X ⊆ complexes) && (allImpl (b0. ((openInC b0_0 X) && (openInC b0_1 X)) && ((disjoint b0_0 b0_1) && ((b0_0 ∪ b0_1) = X))) (b0. (b0_0 = 0) || (b0_1 = 0))))',
    'def (twoComponentsC X Y) = (((openC Y0) && (openC Y1)) && (((connectedC Y0) && (connectedC Y1)) && (((not (Y0 = 0)) && (not (Y1 = 0))) && ((disjoint Y0 Y1) && ((Y0 ∪ Y1) = X)))))',
    'def (challenge X Y) = ((simpleClosedCurve X) => (exists (b0. twoComponentsC (cpxComplement (curveImage X)) b0)))',
]
for line in expected:
    assert line in text, line

# Nonexpansiveness quantifies the independent input pair in one binder;
# the graph and both parameter projections must retain their intended scope.
axis = run('./print-dump', '--math', out / 'nonexpansive-real-axis.umd').decode()
assert 'def realAxisCurve = functionGraph reals (b0. toReal b0)' in axis
assert 'def (nonexpansiveRC X) = ((mapRC X) && (allImpl (b0. (real b0_0) && (real b0_1)) (b0. (cpxMaxDist (graphApply X b0_0) (graphApply X b0_1)) <= (realAbs (b0_0 - b0_1)))))' in axis

interval = run('./print-dump', '--math', out / 'interval-supremum.umd').decode()
assert 'def (realInterval X Y) = select reals (b0. (X <= b0) && (b0 <= Y))' in interval
assert 'def (challenge X Y) = (((not (X0 = 0)) && (X0 ⊆ (realInterval X1 Y))) => ((realSup X0) ∈ (realInterval X1 Y)))' in interval

# All challenges are loadable together; selecting one afterward reuses them.
all_dump = out / 'all.umd'
run(builder, '--all', base, all_dump)
assert axioms(all_dump) == original
run(builder, 'jordan-curve', all_dump, out / 'selected.umd')
run('./print-dump', '--math', out / 'selected.umd')

# Also reuse definitions already present in a developed definition catalog.
# (The same lookup mechanism is used when the input carries proven theorems.)
run(builder, '--all', all_dump, out / 'all-repeat.umd')
assert all_dump.read_bytes() == (out / 'all-repeat.umd').read_bytes()
for strength in ['0', 'w', 'V']:
    foundation = out / ('axioms-' + strength + '.umd')
    run('./build-axioms', '--universes', strength, foundation)
    dest = out / ('jordan-' + strength + '.umd')
    if strength == '0':
        dest.unlink(missing_ok=True)
        p = subprocess.run([builder, 'jordan-curve', str(foundation), str(dest)], capture_output=True)
        assert p.returncode != 0 and not dest.exists()
        assert b'universe' in p.stderr.lower()
    else:
        run(builder, 'jordan-curve', foundation, dest)

# Three nested binders: epsilon, delta, and a single pair of input points.
# In particular, the last two bounds refer to delta and epsilon respectively.
uniform = run('./print-dump', '--math', out / 'compact-uniform.umd').decode()
assert 'def (uniformRC X Y) = ((mapRC X) && ((Y ⊆ reals) && (allImpl (b0. (real b0) && (0 < b0)) (b0. existsAnd (b1. (real b1) && (0 < b1)) (b1. allImpl (b2. ((b2_0 ∈ Y) && (b2_1 ∈ Y)) && ((realAbs (b2_0 - b2_1)) < b1)) (b2. (cpxMaxDist (graphApply X b2_0) (graphApply X b2_1)) < b0))))))' in uniform
assert 'def (challenge X Y) = (((continuousRC X) && ((Y ⊆ reals) && (compactC Y))) => (uniformRC X Y))' in uniform
lower = run('./print-dump', '--math', out / 'finite-positive-lower-bound.umd').decode()
assert 'def (challenge X Y) = (((finite X) && (allImpl (b0. b0 ∈ X) (b0. (real b0) && (0 < b0)))) => (existsAnd (b0. (real b0) && (0 < b0)) (b0. allImpl (b1. b1 ∈ X) (b1. b0 <= b1))))' in lower

local = run('./print-dump', '--math', out / 'continuous-local-oscillation.umd').decode()
assert 'def (challenge X Y) = (((continuousRC X) && ((real Y0) && ((real Y1) && (0 < Y1)))) => (existsAnd (b0. (real b0) && (0 < b0)) (b0. allImpl (b1. ((real b1_0) && (real b1_1)) && (((cpxMaxDist b1_0 Y0) < (b0 + b0)) && ((cpxMaxDist b1_1 Y0) < (b0 + b0)))) (b1. (cpxMaxDist (graphApply X b1_0) (graphApply X b1_1)) < Y1))))' in local

separation = run('./print-dump', '--math', out / 'compact-closed-separation.umd').decode()
assert 'def (metricSeparatedC X Y) = ((X ⊆ complexes) && ((Y ⊆ complexes) && (existsAnd (b0. (real b0) && (0 < b0)) (b0. allImpl (b1. (b1_0 ∈ X) && (b1_1 ∈ Y)) (b1. b0 <= (cpxMaxDist b1_0 b1_1))))))' in separation
assert 'def (challenge X Y) = (((compactC X) && ((closedC Y) && (disjoint X Y))) => (metricSeparatedC X Y))' in separation
cover_radius = run('./print-dump', '--math', out / 'compact-ball-cover-radius.umd').decode()
assert 'def (challenge X Y) = (((compactC X) && ((X ⊆ (bigunion (image Y (b0. cpxBall b0_0 b0_1)))) && (allImpl (b0. b0 ∈ Y) (b0. (real b0_1) && (0 < b0_1))))) => (exists (b0. ((real b0_0) && (0 < b0_0)) && (((finite b0_1) && ((b0_1 ⊆ Y) && (X ⊆ (bigunion (image b0_1 (b1. cpxBall b1_0 b1_1)))))) && (allImpl (b1. b1 ∈ b0_1) (b1. b0_0 <= b1_1))))))' in cover_radius

inverse = run('./print-dump', '--math', out / 'compact-curve-inverse.umd').decode()
assert 'def (graphInjectiveOn X Y) = allImpl (b0. (b0_0 ∈ Y) && (b0_1 ∈ Y)) (b0. ((graphApply X b0_0) = (graphApply X b0_1)) => (b0_0 = b0_1))' in inverse
assert 'def (inverseContinuousRC X Y) = ((mapRC X) && ((Y ⊆ reals) && ((graphInjectiveOn X Y) && (allImpl (b0. openInC b0 Y) (b0. openInC (curveImageOn X b0) (curveImageOn X Y))))))' in inverse
assert 'def (challenge X Y) = (((continuousRC X) && ((Y ⊆ reals) && ((compactC Y) && (graphInjectiveOn X Y)))) => (inverseContinuousRC X Y))' in inverse
relative_complement = run('./print-dump', '--math', out / 'compact-relative-complement.umd').decode()
assert 'def (challenge X Y) = (((compactC X) && (openInC Y X)) => (compactC (select X (b0. not (b0 ∈ Y)))))' in relative_complement

parameter = run('./print-dump', '--math', out / 'clamp-curve-nonexpansive.umd').decode()
assert 'def (unitClamp X) = (1 min (0 max X))' in parameter
assert 'def clampCurve = functionGraph reals (b0. unitClamp b0)' in parameter
wrapper = run('./print-dump', '--math', out / 'real-graph-nonexpansive.umd').decode()
assert 'def (challenge (b0. X b0)) = (((allImpl (b0. real b0) (b0. real (X b0))) && (allImpl (b0. (real b0_0) && (real b0_1)) (b0. (realAbs ((X b0_0) - (X b0_1))) <= (realAbs (b0_0 - b0_1))))) => (nonexpansiveRC (functionGraph reals (b0. X b0))))' in wrapper

reparam = run('./print-dump', '--math', out / 'continuous-reparam-nonexpansive.umd').decode()
assert 'def (reparamCurve X (b0. Y b0)) = functionGraph reals (b0. graphApply X (Y b0))' in reparam
assert '(continuousRC (reparamCurve X (b0. Y b0)))' in reparam
value = run('./print-dump', '--math', out / 'reparam-value.umd').decode()
assert '(reparamCurve X0 (b0. Y b0))' in value
assert '(graphApply X0 (Y X1))' in value
lipschitz = run('./print-dump', '--math', out / 'continuous-lipschitz.umd').decode()
assert 'def (lipschitzRC X Y)' in lipschitz
assert '(graphApply X b0_0)' in lipschitz and '(graphApply X b0_1)' in lipschitz
assert '(Y * (realAbs (b0_0 - b0_1)))' in lipschitz
affine = run('./print-dump', '--math', out / 'affine-lipschitz.umd').decode()
assert 'def (affineParameter X Y) = functionGraph reals (b0. (X * b0) + Y)' in affine
assert 'def (challenge X Y) = lipschitzRC (affineParameter X Y) ((realAbs X) + 1)' in affine
composition = run('./print-dump', '--math', out / 'continuous-compose.umd').decode()
assert 'def (composeCurve X Y) = reparamCurve X (b0. graphApply Y b0)' in composition
assert 'def (continuousRR X) = ((continuousRC X) && (allImpl (b0. real b0) (b0. real (graphApply X b0))))' in composition
maplaw = run('./print-dump', '--math', out / 'reparam-map.umd').decode().split('def (challenge')[-1]
assert '(mapRC X)' in maplaw and 'continuousRC' not in maplaw
pasting = run('./print-dump', '--math', out / 'continuous-glue-cut.umd').decode()
assert 'def (glueCurve X Y) = functionGraph reals (b0.' in pasting
assert 'continuousAtRC (glueCurve X Y) (toReal Y)' in pasting
concat = run('./print-dump', '--math', out / 'continuous-concat.umd').decode()
assert 'def (concatCurve X Y) = glueCurve' in concat
assert '((graphApply X 1) = (graphApply Y 0))' in concat
assert '(continuousRC (concatCurve X Y))' in concat
endpoints = run('./print-dump', '--math', out / 'concat-endpoints.umd').decode()
assert 'def (challenge X Y) = (((graphApply (concatCurve X Y) 0) = (graphApply X 0)) && ((graphApply (concatCurve X Y) 1) = (graphApply Y 1)))' in endpoints
concat_image = run('./print-dump', '--math', out / 'concat-image.umd').decode()
assert 'def (challenge X Y) = (((graphApply X 1) = (graphApply Y 0)) => ((curveImage (concatCurve X Y)) = ((curveImage X) ∪ (curveImage Y))))' in concat_image
paths = run('./print-dump', '--math', out / 'path-joined-symmetric.umd').decode()
assert 'def (pathInC X Y) = ((continuousRC X) && ((curveImage X) ⊆ Y))' in paths
assert 'def (pathJoinedC X Y) = existsAnd (b0. pathInC b0 Y) (b0. ((graphApply b0 0) = X0) && ((graphApply b0 1) = X1))' in paths
components = run('./print-dump', '--math', out / 'path-component-equal.umd').decode()
assert 'def (pathComponentC X Y) = select Y (b0. pathJoinedC (X, b0) Y)' in components
connected = run('./print-dump', '--math', out / 'path-connected.umd').decode()
assert 'def (pathConnectedC X) = ((X ⊆ complexes) && (allImpl (b0. (b0_0 ∈ X) && (b0_1 ∈ X)) (b0. pathJoinedC b0 X)))' in connected
prefix = run('./print-dump', '--math', out / 'prefix-image.umd').decode()
assert 'def (prefixCurve X Y) = composeCurve X (affineParameter Y 0)' in prefix
assert 'def (challenge X Y) = ((Y ∈ unitInterval) => ((curveImage (prefixCurve X Y)) ⊆ (curveImage X)))' in prefix
component_connected = run('./print-dump', '--math', out / 'path-component-path-connected.umd').decode()
assert 'def (challenge X Y) = ((Y ⊆ complexes) => (pathConnectedC (pathComponentC X Y)))' in component_connected
segment = run('./print-dump', '--math', out / 'segment-parameter-range.umd').decode()
assert 'def (segmentParameter X Y) = affineParameter (Y - X) X' in segment
assert 'def (challenge X Y) = ((Y ∈ unitInterval) => ((graphApply (segmentParameter X0 X1) Y) ∈ (realInterval (X0 min X1) (X0 max X1))))' in segment
horizontal = run('./print-dump', '--math', out / 'horizontal-segment-endpoints.umd').decode()
assert 'def (horizontalSegment X Y) = composeCurve (horizontalCurve Y) (segmentParameter X0 X1)' in horizontal
assert 'def (challenge X Y) = (((graphApply (horizontalSegment X Y) 0) = (cpxPair X0 Y)) && ((graphApply (horizontalSegment X Y) 1) = (cpxPair X1 Y)))' in horizontal
vertical = run('./print-dump', '--math', out / 'vertical-segment-value.umd').decode()
assert 'def (verticalSegment X Y) = composeCurve (verticalCurve Y) (segmentParameter X0 X1)' in vertical
assert 'def (challenge X Y) = ((real Y) => ((graphApply (verticalSegment X0 X1) Y) = (cpxPair X1 (graphApply (segmentParameter X00 X01) Y))))' in vertical
ball_coords = run('./print-dump', '--math', out / 'ball-coordinates.umd').decode()
assert 'def (challenge X Y) = (((cpxPair X0 X1) ∈ (cpxBall Y0 Y1)) = (((realAbs (X0 - (realPart Y0))) < Y1) && ((realAbs (X1 - (imagPart Y0))) < Y1)))' in ball_coords
ball_path = run('./print-dump', '--math', out / 'horizontal-path-ball.umd').decode()
assert 'def (challenge X Y) = ((((cpxPair X0 Y0) ∈ (cpxBall Y10 Y11)) && ((cpxPair X1 Y0) ∈ (cpxBall Y10 Y11))) => (pathInC (horizontalSegment X Y0) (cpxBall Y10 Y11)))' in ball_path
joined_ball = run('./print-dump', '--math', out / 'ball-path-joined.umd').decode()
assert 'def (challenge X Y) = (((X0 ∈ (cpxBall Y0 Y1)) && (X1 ∈ (cpxBall Y0 Y1))) => (pathJoinedC X (cpxBall Y0 Y1)))' in joined_ball
component_open = run('./print-dump', '--math', out / 'path-component-open.umd').decode()
assert 'def (challenge X Y) = ((openC Y) => (openC (pathComponentC X Y)))' in component_open
maximal_component = run('./print-dump', '--math', out / 'connected-subset-component.umd').decode()
assert 'def (challenge X Y) = (((openC Y) && ((connectedC X1) && ((X1 ⊆ Y) && (X0 ∈ X1)))) => (X1 ⊆ (pathComponentC X0 Y)))' in maximal_component
open_connected = run('./print-dump', '--math', out / 'open-connected-path-connected.umd').decode()
assert 'def (challenge X Y) = (((openC X) && (connectedC X)) => (pathConnectedC X))' in open_connected
two_paths = run('./print-dump', '--math', out / 'two-path-components.umd').decode()
assert 'def (twoPathComponentsC X Y) = (((Y0 ∈ X) && (Y1 ∈ X)) && ((not (pathJoinedC Y X)) && (allImpl (b0. b0 ∈ X) (b0. (pathJoinedC (Y0, b0) X) || (pathJoinedC (Y1, b0) X)))))' in two_paths
assert 'def (challenge X Y) = (((openC X) && (twoPathComponentsC X Y)) => (twoComponentsC X ((pathComponentC Y0 X), (pathComponentC Y1 X))))' in two_paths
reduction = run('./print-dump', '--math', out / 'jordan-from-path-components.umd').decode()
assert 'def (challenge X Y) = (((simpleClosedCurve X) && (exists (b0. twoPathComponentsC (cpxComplement (curveImage X)) b0))) => (exists (b0. twoComponentsC (cpxComplement (curveImage X)) b0)))' in reduction
# The extracted star allows a moved center, keeps labelled leaves/containment,
# and includes every pairwise contact and all three nondegeneracy claims.
star_dump = run('./print-dump', '--math', out / 'three-arcs-disjoint-star.umd').decode().splitlines()
star_contract = next(line for line in star_dump if line.startswith('def (threeArcStarC '))
assert star_contract.count('(arcC ') == 3
assert star_contract.count(' ∩ ') == 3
assert star_contract.count('(singleton (graphApply X0 0))') == 3
for leaf in ('X0', 'X10', 'X11'):
    assert f'(not ((graphApply X0 0) = (graphApply {leaf} 1)))' in star_contract
assert star_dump[-1].startswith('def (challenge X Y) = ((threeArcArmsC (X, Y)) =>')
assert '(threeArcStarC b0)' in star_dump[-1]
assert star_dump[-1].count(' ⊆ ') == 3
assert star_dump[-1].count(' 1) = (graphApply ') == 3
endpoint = run('./print-dump', '--math', out / 'arc-endpoints-distinct.umd').decode().splitlines()[-1]
assert endpoint == 'def (challenge X Y) = ((arcC X) => (not ((graphApply X 0) = (graphApply X 1))))'

# Six input connections may overlap internally: only different row/column
# stars and nonmatching opposite-side arms are required to be disjoint.
six = run('./print-dump', '--math', out / 'six-stars-k33-embedding.umd').decode().splitlines()
six_contract = next(line for line in six if line.startswith('def (sixArcStarsC '))
assert six_contract.count('(arcC ') == 18
assert six_contract.count('(disjoint ') == 126  # 54 same-side + 72 cross-side
assert six_contract.count(' ∩ ') == 9
assert six_contract.count('(singleton ') == 9
assert six[-1].startswith('def (challenge X Y) = ((sixArcStarsC X Y) =>')
assert 'k33EmbeddingC b0_0 b0_1' in six[-1]
star_arms = run('./print-dump', '--math', out / 'three-arc-star-arms.umd').decode().splitlines()[-1]
assert star_arms == 'def (challenge X Y) = ((threeArcStarC X) => (threeArcArmsC X))'

print(f'Jordan definitions: {len(names)} challenges; scopes, definition-only construction, reuse, streams and universe guards checked')

# The span theorem covers any two valid vertex indices, not only an edge.
span = run('./print-dump', '--math', out / 'coordinate-walk-spans.umd').decode()
assert '(Y0 ∈ (succ (walkLength X0))) && (Y1 ∈ (succ (walkLength X0)))' in span
assert '(realInterval (graphApply X0 Y0) (graphApply X0 Y1))' in span
between = run('./print-dump', '--math', out / 'interval-between-members.umd').decode()
assert '((realInterval X0 X1) ⊆ (realInterval Y0 Y1))' in between

# Mapping binds a vertex value, while functionGraph binds its index.
mapped = run('./print-dump', '--math', out / 'map-walk-value.umd').decode()
assert 'def (mapWalk X (b0. Y b0)) = functionGraph (natSucc (walkLength X)) (b0. Y (graphApply X b0))' in mapped
assert '(Y ∈ (natSucc (walkLength X0)))' in mapped
assert '(X1 (graphApply X0 Y))' in mapped

# Coordinate embeddings use the generic vertex map, without preconditions on
# the input values; cpxPair performs its usual real normalization.
horizontal = run('./print-dump', '--math', out / 'horizontal-walk-valid.umd').decode()
vertical = run('./print-dump', '--math', out / 'vertical-walk-valid.umd').decode()
assert 'def (horizontalWalkC X Y) = mapWalk X (b0. cpxPair b0 Y)' in horizontal
assert 'def (verticalWalkC X Y) = mapWalk X (b0. cpxPair Y b0)' in vertical
assert '((natural (walkLength X)) => (rectilinearWalkC (horizontalWalkC X Y)))' in horizontal

# Whole embedded traces, including the zero-edge start point, stay in the
# coarse segment. The fixed coordinate is real, with no extra grid premise.
for axis in ['horizontal', 'vertical']:
    containment = run('./print-dump', '--math', out / (axis + '-coordinate-walk-containment.umd')).decode()
    assert ('def (challenge X Y) = (((coordinateWalkR X0 X1) && (real Y)) => '
            '((walkTraceC (' + axis + 'WalkC X0 Y)) ⊆ (curveImage (' + axis +
            'Segment ((walkStartC X0), (walkEndC X0)) Y))))') in containment

# Refinements retain the outer grid beneath both existential and edge binders.
for axis in ['horizontal', 'vertical']:
    refinement = run('./print-dump', '--math', out / ('finite-' + axis + '-grid-refinement.umd')).decode()
    grid = '(Y0, Y11)' if axis == 'horizontal' else '(Y11, Y0)'
    assert '(walkEdges b0 (b1. gridEdgeC b1 ' + grid + '))' in refinement
    assert '(existsAnd (b0. walkInC b0 (curveImage (' + axis + 'Segment (X0, X1) Y10)))' in refinement
    assert '((finite Y0) && ((Y0 ⊆ reals)' in refinement
    assert '((real Y10) && (Y10 ∈ Y11))' in refinement

# Index reversal retains the source graph and reflects only its finite index.
reverse = run('./print-dump', '--math', out / 'reverse-walk-value.umd').decode()
assert 'def (reverseWalk X) = functionGraph (natSucc (walkLength X)) (b0. graphApply X (intSub (walkLength X) b0))' in reverse
ends = run('./print-dump', '--math', out / 'reverse-walk-endpoints.umd').decode()
assert '((natural (walkLength X)) => (((walkStartC (reverseWalk X)) = (walkEndC X)) && ((walkEndC (reverseWalk X)) = (walkStartC X))))' in ends

reflection = run('./print-dump', '--math', out / 'reflected-index-bounds.umd').decode()
assert '(((natural X) && (Y ∈ (succ X))) => ((natural (intSub X Y)) && ((intSub X Y) ∈ (succ X))))' in reflection
involution = run('./print-dump', '--math', out / 'reflected-index-involution.umd').decode()
assert '((intSub X (intSub X Y)) = Y)' in involution

# Reversal swaps a bound endpoint pair, without capturing its index binder.
reverse_edges = run('./print-dump', '--math', out / 'reverse-walk-edges.umd').decode()
assert '(walkEdges X (b0. Y (b0_1, b0_0)))' in reverse_edges
assert '(walkEdges (reverseWalk X) (b0. Y b0))' in reverse_edges
reverse_range = run('./print-dump', '--math', out / 'reverse-walk-range.umd').decode()
assert '(allImpl (b0. b0 ∈ (succ (walkLength X))) (b0. (graphApply X b0) ∈ Y))' in reverse_range
adjacency = run('./print-dump', '--math', out / 'reflected-index-adjacency.umd').decode()
assert '((natural X) && (Y ∈ X))' in adjacency
assert '((intSub X (natSucc Y)) ∈ X)' in adjacency
assert '((natSucc (intSub X (natSucc Y))) = (intSub X Y))' in adjacency
reverse_valid = run('./print-dump', '--math', out / 'reverse-walk-valid.umd').decode()
assert '((rectilinearWalkC X) => (rectilinearWalkC (reverseWalk X)))' in reverse_valid

segment_reversal = run('./print-dump', '--math', out / 'segment-parameter-reversal.umd').decode()
assert '(segmentParameter X1 X0)' in segment_reversal
assert '(unitReverse Y)' in segment_reversal

axis_symmetry = run('./print-dump', '--math', out / 'axis-trace-symmetric.umd').decode()
assert '((axisAlignedC X Y) => ((axisTraceC X Y) = (axisTraceC Y X)))' in axis_symmetry
reverse_trace = run('./print-dump', '--math', out / 'reverse-walk-trace.umd').decode()
assert '((rectilinearWalkC X) => ((walkTraceC (reverseWalk X)) = (walkTraceC X)))' in reverse_trace

for direction in ['horizontal', 'vertical']:
    text = run('./print-dump', '--math', out / ('finite-' + direction + '-grid-refinement-any-order.umd')).decode()
    statement = text.splitlines()[-1]
    assert 'finite' in statement and 'walkEdges' in statement
    assert '((finite Y0) && ((Y0 ⊆ reals) && ((X0 ∈ Y0) && (X1 ∈ Y0))))' in statement
    assert '(realLe X0 X1)' not in statement
axis_refinement = run('./print-dump', '--math', out / 'finite-axis-grid-refinement.umd').decode().splitlines()[-1]
assert '(axisAlignedC X0 X1)' in axis_refinement
assert '(gridVertexC X0 Y)' in axis_refinement and '(gridVertexC X1 Y)' in axis_refinement
assert '(b1. gridEdgeC b1 Y)' in axis_refinement

concat = run('./print-dump', '--math', out / 'concat-walk-start.umd').decode()
assert '(walkStartC (concatWalk X Y))' in concat
assert '((walkEndC X) = (walkStartC Y))' in concat
assert 'intSub b0 (toNat (walkLength X))' in concat

range_statement = run('./print-dump', '--math', out / 'concat-walk-range.umd').decode().splitlines()[-1]
assert 'funImage' in range_statement and 'concatWalk' in range_statement

for name in ['concat-walk-edges', 'concat-walk-valid', 'concat-walk-in']:
    statement = run('./print-dump', '--math', out / (name + '.umd')).decode().splitlines()[-1]
    assert 'concatWalk' in statement and 'walkEndC' in statement and 'walkStartC' in statement
edge_statement = run('./print-dump', '--math', out / 'concat-walk-edges.umd').decode().splitlines()[-1]
assert 'walkEdges' in edge_statement and 'natural' in edge_statement

trace_statement = run('./print-dump', '--math', out / 'concat-walk-trace.umd').decode().splitlines()[-1]
assert 'walkTraceC (concatWalk X Y)' in trace_statement and ' ∪ ' in trace_statement
refinement = run('./print-dump', '--math', out / 'finite-walk-grid-refinement.umd').decode().splitlines()[-1]
assert '(rectilinearWalkC X)' in refinement and 'gridVertexC (graphApply X b0) Y' in refinement
assert '(b1. gridEdgeC b1 Y)' in refinement and '(walkTraceC X)' in refinement

coordinate_grid = run('./print-dump', '--math', out / 'coordinate-grid-member.umd').decode()
assert 'coordinateGridC' in coordinate_grid and 'realPart' in coordinate_grid and 'imagPart' in coordinate_grid
assert 'gridVertexC Y (coordinateGridC X)' in coordinate_grid.splitlines()[-1]

own_grid = run('./print-dump', '--math', out / 'walk-grid-refinement.umd').decode().splitlines()[-1]
assert '(rectilinearWalkC X)' in own_grid and '(coordinateGridC (funImage X))' in own_grid
assert '(walkTraceC X)' in own_grid and 'gridEdgeC b1' in own_grid

family_grid = run('./print-dump', '--math', out / 'walk-family-grid-refinement.umd').decode().splitlines()[-1]
assert '(finite X)' in family_grid and 'walkFamilyVertices X' in family_grid
assert 'rectilinearWalkC b0' in family_grid and 'gridEdgeC b2' in family_grid
assert 'walkTraceC b0' in family_grid and 'walkStartC b1' in family_grid

for name in ['slice-walk-value', 'slice-walk-endpoints']:
    statement = run('./print-dump', '--math', out / (name + '.umd')).decode().splitlines()[-1]
    assert 'sliceWalk' in statement and 'graphApply' in statement and 'toNat' in statement

for name in ['slice-walk-valid', 'slice-walk-trace-subset', 'slice-walk-in']:
    statement = run('./print-dump', '--math', out / (name + '.umd')).decode().splitlines()[-1]
    assert 'sliceWalk' in statement and '(succ ' in statement and 'toNat' in statement

erasure = run('./print-dump', '--math', out / 'erase-walk-loop.umd').decode().splitlines()[-1]
assert 'eraseWalkLoop X Y' in erasure and '(Y0 ∈ Y1)' in erasure
assert 'walkStartC' in erasure and 'walkEndC' in erasure and 'walkTraceC X' in erasure

simple = run('./print-dump', '--math', out / 'walk-simple-reduction.umd').decode()
assert 'vertexSimpleWalkC' in simple and 'ctxKeep' in simple and 'walkEdges' in simple
statement = simple.splitlines()[-1]
assert 'walkTraceC X' in statement and 'vertexSimpleWalkC b0' in statement
simple_grid = run('./print-dump', '--math', out / 'walk-simple-grid-refinement.umd').decode().splitlines()[-1]
assert 'gridEdgeC b1' in simple_grid and 'coordinateGridC' in simple_grid and 'vertexSimpleWalkC b0' in simple_grid

injective = run('./print-dump', '--math', out / 'vertex-simple-injective.umd').decode().splitlines()[-1]
assert 'vertexSimpleWalkC X' in injective and '(Y0 = Y1)' in injective
separated = run('./print-dump', '--math', out / 'simple-grid-disjoint-edges.umd').decode().splitlines()[-1]
assert 'vertexSimpleWalkC X0' in separated and 'gridEdgeC' in separated and 'disjoint' in separated and 'axisTraceC' in separated

shared = run('./print-dump', '--math', out / 'grid-edges-shared-endpoint.umd').decode().splitlines()[-1]
assert 'axisTraceC' in shared and 'singleton' in shared and 'gridEdgeC' in shared
adjacent = run('./print-dump', '--math', out / 'simple-grid-adjacent-edges.umd').decode().splitlines()[-1]
assert 'vertexSimpleWalkC X0' in adjacent and 'natSucc (natSucc Y)' in adjacent and 'singleton' in adjacent
nonadjacent = run('./print-dump', '--math', out / 'simple-grid-nonadjacent-edges.umd').decode().splitlines()[-1]
assert '((natSucc Y0) ∈ Y1)' in nonadjacent and 'disjoint' in nonadjacent

arc = run('./print-dump', '--math', out / 'arc-concat.umd').decode()
assert 'def (arcC X)' in arc and 'graphInjectiveOn X unitInterval' in arc
assert '(arcC (concatCurve X Y))' in arc.splitlines()[-1]
join = run('./print-dump', '--math', out / 'curve-join-parameters.umd').decode().splitlines()[-1]
assert 'X0' in join and 'X1' in join and 'Y0' in join and 'Y1' in join

for name in ('horizontal-segment-arc', 'vertical-segment-arc'):
    statement = run('./print-dump', '--math', out / (name + '.umd')).decode().splitlines()[-1]
    assert '(X0 < X1)' in statement and 'arcC' in statement
recovery = run('./print-dump', '--math', out / 'segment-parameter-recovery.umd').decode().splitlines()[-1]
assert 'segmentParameter' in recovery and 'realInv' in recovery

grid_arc = run('./print-dump', '--math', out / 'grid-edge-arc.umd').decode().splitlines()[-1]
assert 'gridEdgeC' in grid_arc and 'arcC (axisCurveC X0 X1)' in grid_arc
assert 'graphApply' in grid_arc and 'curveImage' in grid_arc and 'axisTraceC' in grid_arc

prefix_intersection = run('./print-dump', '--math', out / 'simple-grid-prefix-intersection.umd').decode().splitlines()[-1]
assert 'walkTraceC' in prefix_intersection and 'axisTraceC' in prefix_intersection
assert '⊆' in prefix_intersection and 'singleton' in prefix_intersection

arc_step = run('./print-dump', '--math', out / 'simple-grid-prefix-arc-step.umd').decode()
assert 'def (walkArcC X Y)' in arc_step
assert 'concatCurve' in arc_step.splitlines()[-1] and 'walkArcC' in arc_step.splitlines()[-1]
successor_trace = run('./print-dump', '--math', out / 'prefix-trace-successor.umd').decode().splitlines()[-1]
assert 'natSucc' in successor_trace and 'walkTraceC' in successor_trace and 'axisTraceC' in successor_trace

walk_arc = run('./print-dump', '--math', out / 'simple-grid-walk-arc.umd').decode().splitlines()[-1]
assert 'vertexSimpleWalkC' in walk_arc and 'walkArcC' in walk_arc and 'exists' in walk_arc

arc_joining = run('./print-dump', '--math', out / 'rectilinear-joined-arc.umd').decode()
assert 'def (arcJoinedC X Y)' in arc_joining
assert 'rectilinearJoinedC' in arc_joining.splitlines()[-1] and 'arcJoinedC' in arc_joining.splitlines()[-1]

open_arc = run('./print-dump', '--math', out / 'open-connected-arc-joined.umd').decode().splitlines()[-1]
assert 'openC' in open_arc and 'connectedC' in open_arc and 'arcJoinedC' in open_arc

cycle = run('./print-dump', '--math', out / 'arc-cycle.umd').decode().splitlines()[-1]
assert 'simpleClosedCurve' in cycle and 'concatCurve' in cycle and 'upair' in cycle
cycle_injective = run('./print-dump', '--math', out / 'concat-cycle-injective.umd').decode().splitlines()[-1]
assert 'halfUnitInterval' in cycle_injective and 'graphInjectiveOn' in cycle_injective

closing = run('./print-dump', '--math', out / 'simple-grid-closing-intersection.umd').decode().splitlines()[-1]
assert 'walkTraceC' in closing and 'walkStartC' in closing and 'upair' in closing and '⊆' in closing

polygon = run('./print-dump', '--math', out / 'grid-polygon-curve.umd').decode()
assert 'def (gridPolygonC X Y)' in polygon and 'polygonTraceC' in polygon
assert 'simpleClosedCurve' in polygon.splitlines()[-1] and 'curveImage' in polygon.splitlines()[-1]

cell = run('./print-dump', '--math', out / 'grid-cell-edge-disjoint.umd').decode()
assert 'def (gridCellC X Y)' in cell and 'def (openRectangleC X Y)' in cell
assert 'gridCellC' in cell.splitlines()[-1] and 'axisTraceC' in cell.splitlines()[-1]
lines = run('./print-dump', '--math', out / 'grid-edge-trace-lines.umd').decode().splitlines()[-1]
assert 'gridLinesC' in lines and '⊆' in lines

polygon_lines = run('./print-dump', '--math', out / 'grid-polygon-lines.umd').decode().splitlines()[-1]
assert 'gridPolygonC' in polygon_lines and 'gridLinesC' in polygon_lines and '⊆' in polygon_lines
cell_polygon = run('./print-dump', '--math', out / 'grid-cell-polygon-disjoint.umd').decode().splitlines()[-1]
assert 'gridCellC' in cell_polygon and 'polygonTraceC' in cell_polygon

rectangle_open = run('./print-dump', '--math', out / 'open-rectangle-open.umd').decode().splitlines()[-1]
assert 'openC' in rectangle_open and 'openRectangleC' in rectangle_open

rectangle_connected = run('./print-dump', '--math', out / 'rectangle-connected.umd').decode().splitlines()[-1]
assert 'connectedC' in rectangle_connected and 'openRectangleC' in rectangle_connected

cell_component = run('./print-dump', '--math', out / 'grid-cell-polygon-component.umd').decode().splitlines()[-1]
assert 'gridCellC' in cell_component and 'pathComponent' in cell_component and 'polygonTraceC' in cell_component

closure = run('./print-dump', '--math', out / 'closure-component.umd').decode()
assert 'def (closureC' in closure and 'closureC' in closure.splitlines()[-1] and 'pathComponent' in closure.splitlines()[-1]

rectangle_closure = run('./print-dump', '--math', out / 'rectangle-closure-point.umd').decode().splitlines()[-1]
assert 'closureC' in rectangle_closure and 'openRectangleC' in rectangle_closure and '<=' in rectangle_closure

common_boundary = run('./print-dump', '--math', out / 'grid-cells-common-boundary-component.umd').decode()
assert 'def (closedRectangleC' in common_boundary and 'pathComponentC' in common_boundary.splitlines()[-1] and 'closedRectangleC' in common_boundary.splitlines()[-1]

edge_interior = run('./print-dump', '--math', out / 'grid-edge-interior-disjoint.umd').decode()
assert 'def (edgeInteriorC' in edge_interior and 'def (sameEdgeC' in edge_interior
assert 'sameEdgeC' in edge_interior.splitlines()[-1] and 'edgeInteriorC' in edge_interior.splitlines()[-1]

omitted = run('./print-dump', '--math', out / 'grid-cells-unused-edge-component.umd').decode()
omission_def = next(line for line in omitted.splitlines() if line.startswith('def (polygonOmitsEdgeC'))
assert 'walkEdges' in omission_def and 'walkEndC' in omission_def and 'walkStartC' in omission_def and omission_def.count('sameEdgeC') == 2
assert 'polygonOmitsEdgeC' in omitted.splitlines()[-1] and 'pathComponentC' in omitted.splitlines()[-1]

for direction in ('horizontal', 'vertical'):
    side = run('./print-dump', '--math', out / (direction + '-edge-interior-point.umd')).decode().splitlines()[-1]
    assert 'edgeInteriorC' in side and 'real' in side and ' < ' in side

for direction in ('horizontal', 'vertical'):
    side = run('./print-dump', '--math', out / (direction + '-common-side-witness.umd')).decode().splitlines()[-1]
    assert 'exists' in side and 'edgeInteriorC' in side and side.count('closedRectangleC') == 2

for direction in ('horizontal', 'vertical'):
    crossing = run('./print-dump', '--math', out / (direction + '-grid-cell-crossing.umd')).decode().splitlines()[-1]
    assert crossing.count('nextCoordinateR') == 3 and 'polygonOmitsEdgeC' in crossing and 'exists' in crossing and 'pathComponentC' in crossing

common_point = run('./print-dump', '--math', out / 'path-component-common-point.umd').decode().splitlines()[-1]
assert '((Y1 ∈ (pathComponentC X0 Y0)) && (Y1 ∈ (pathComponentC X1 Y0)))' in common_point
assert '((pathComponentC X0 Y0) = (pathComponentC X1 Y0))' in common_point
common_subset = run('./print-dump', '--math', out / 'path-component-common-subset.umd').decode().splitlines()[-1]
assert '(not (Y1 = 0))' in common_subset
assert '((Y1 ⊆ (pathComponentC X0 Y0)) && (Y1 ⊆ (pathComponentC X1 Y0)))' in common_subset
assert '((pathComponentC X0 Y0) = (pathComponentC X1 Y0))' in common_subset

constant_sequence = run('./print-dump', '--math', out / 'finite-sequence-constant.umd').decode().splitlines()[-1]
assert '(natural X)' in constant_sequence
assert 'allImpl (b0. b0 ∈ X)' in constant_sequence
assert '(graphApply Y (natSucc b0))' in constant_sequence
assert '((graphApply Y 0) = (graphApply Y X))' in constant_sequence

component_chain = run('./print-dump', '--math', out / 'finite-path-component-chain.umd').decode().splitlines()[-1]
assert '(natural X0)' in component_chain
assert 'allImpl (b0. b0 ∈ X0)' in component_chain
assert 'pathJoinedC ((graphApply X1 b0), (graphApply X1 (natSucc b0))) Y' in component_chain
assert '((pathComponentC (graphApply X1 0) Y) = (pathComponentC (graphApply X1 X0) Y))' in component_chain

cell_point = run('./print-dump', '--math', out / 'grid-cell-point-member.umd').decode()
assert 'def (cellPointC X) = choice (b0. b0 ∈ (openRectangleC X0 X1))' in cell_point
assert '((gridCellC X Y) => ((cellPointC X) ∈ (openRectangleC X0 X1)))' in cell_point
component_members = run('./print-dump', '--math', out / 'path-component-members-joined.umd').decode().splitlines()[-1]
assert '(X0 ∈ (pathComponentC Y0 Y1))' in component_members
assert '(X1 ∈ (pathComponentC Y0 Y1))' in component_members
assert '(pathJoinedC X Y1)' in component_members
for direction in ('horizontal', 'vertical'):
    points = run('./print-dump', '--math', out / (direction + '-cell-points-joined.umd')).decode().splitlines()[-1]
    assert points.count('nextCoordinateR') == 3 and points.count('cellPointC') == 2
    assert 'polygonOmitsEdgeC' in points and 'pathJoinedC' in points
    assert 'cpxComplement (polygonTraceC Y1)' in points and 'exists' not in points

adjacent = run('./print-dump', '--math', out / 'adjacent-cell-points-joined.umd').decode()
adjacency_definition = next(line for line in adjacent.splitlines() if line.startswith('def (cellAdjacentC '))
assert adjacency_definition.count('exists ') == 2
assert adjacency_definition.count('nextCoordinateR') == 6
assert adjacency_definition.count('polygonOmitsEdgeC') == 2
assert adjacency_definition.count('sameEdgeC') == 2
assert '(cellAdjacentC X Y)' in adjacent.splitlines()[-1] and 'pathJoinedC' in adjacent.splitlines()[-1]
cell_chain = run('./print-dump', '--math', out / 'finite-cell-component-chain.umd').decode().splitlines()[-1]
assert '(natural X0)' in cell_chain and 'allImpl (b0. b0 ∈ X0)' in cell_chain
assert 'cellAdjacentC ((graphApply X1 b0), (graphApply X1 (natSucc b0))) Y' in cell_chain
assert 'pathComponentC (cellPointC (graphApply X1 0))' in cell_chain
assert 'pathComponentC (cellPointC (graphApply X1 X0))' in cell_chain

for direction, op, coord, reverse in (
        ('right', 'rightHalfPlaneC', 'realPart', False),
        ('left', 'leftHalfPlaneC', 'realPart', True),
        ('upper', 'upperHalfPlaneC', 'imagPart', False),
        ('lower', 'lowerHalfPlaneC', 'imagPart', True)):
    half = run('./print-dump', '--math', out / (direction + '-halfplane-path-joined.umd')).decode()
    definition = next(line for line in half.splitlines() if line.startswith('def (' + op + ' '))
    assert 'select complexes' in definition and ' < ' in definition
    assert (('(' + coord + ' b0) < X') if reverse else ('X < (' + coord + ' b0)')) in definition
    final = half.splitlines()[-1]
    assert '(X0 ∈ (' + op + ' Y))' in final and '(X1 ∈ (' + op + ' Y))' in final
    assert '(pathJoinedC X (' + op + ' Y))' in final
    connected = run('./print-dump', '--math', out / (direction + '-halfplane-path-connected.umd')).decode().splitlines()[-1]
    assert 'pathConnectedC (' + op + ' X)' in connected

exterior = run('./print-dump', '--math', out / 'rectangle-exterior-halfplanes.umd').decode()
assert 'def (rectangleExteriorC X Y) = cpxComplement (closedRectangleC X Y)' in exterior
last = exterior.splitlines()[-1]
for side in ('rightHalfPlaneC X1', 'upperHalfPlaneC Y1', 'leftHalfPlaneC X0', 'lowerHalfPlaneC Y0'):
    assert side in last
assert ' => ' not in last and last.count(' ∪ ') == 3
connected = run('./print-dump', '--math', out / 'rectangle-exterior-connected.umd').decode().splitlines()[-1]
assert 'connectedC (rectangleExteriorC X Y)' in connected and ' => ' not in connected
nonempty = run('./print-dump', '--math', out / 'rectangle-exterior-nonempty.umd').decode().splitlines()[-1]
assert 'not ((rectangleExteriorC X Y) = 0)' in nonempty

antitone = run('./print-dump', '--math', out / 'plane-complement-antitone.umd').decode().splitlines()[-1]
assert '(X ⊆ Y)' in antitone and '((cpxComplement Y) ⊆ (cpxComplement X))' in antitone
exterior_component = run('./print-dump', '--math', out / 'rectangle-exterior-component.umd').decode().splitlines()[-1]
assert 'openC (cpxComplement Y)' in exterior_component
assert '(Y ⊆ (closedRectangleC X0 X1))' in exterior_component
assert 'exists (b0. (b0 ∈ (cpxComplement Y))' in exterior_component
assert '((rectangleExteriorC X0 X1) ⊆ (pathComponentC b0 (cpxComplement Y)))' in exterior_component
other_components = run('./print-dump', '--math', out / 'rectangle-other-components-inside.umd').decode().splitlines()[-1]
assert 'not ((pathComponentC Y10 (cpxComplement Y0)) = (pathComponentC Y11 (cpxComplement Y0)))' in other_components
assert '((pathComponentC Y11 (cpxComplement Y0)) ⊆ (closedRectangleC X0 X1))' in other_components

rectangle_bounded = run('./print-dump', '--math', out / 'closed-rectangle-bounded.umd').decode().splitlines()[-1]
assert 'boundedC (closedRectangleC X Y)' in rectangle_bounded and ' => ' not in rectangle_bounded
exterior_unbounded = run('./print-dump', '--math', out / 'rectangle-exterior-unbounded.umd').decode().splitlines()[-1]
assert 'not (boundedC (rectangleExteriorC X Y))' in exterior_unbounded
unbounded_component = run('./print-dump', '--math', out / 'rectangle-unbounded-component.umd').decode().splitlines()[-1]
assert 'openC (cpxComplement Y)' in unbounded_component and '(Y ⊆ (closedRectangleC X0 X1))' in unbounded_component
assert 'exists (b0. (b0 ∈ (cpxComplement Y))' in unbounded_component
assert 'not (boundedC (pathComponentC b0 (cpxComplement Y)))' in unbounded_component
assert 'allImpl (b1. not (boundedC (pathComponentC b1 (cpxComplement Y))))' in unbounded_component
assert '(pathComponentC b0 (cpxComplement Y)) = (pathComponentC b1 (cpxComplement Y))' in unbounded_component

square = run('./print-dump', '--math', out / 'origin-ball-closed-square.umd').decode().splitlines()[-1]
assert '(cpxBall 0 X)' in square and '(closedRectangleC ((realNeg X), X) ((realNeg X), X))' in square
bound_enclosure = run('./print-dump', '--math', out / 'bounded-square-enclosure.umd').decode().splitlines()[-1]
assert '(boundedC X)' in bound_enclosure and 'exists (b0.' in bound_enclosure
assert '(0 < b0)' in bound_enclosure and '(X ⊆ (closedRectangleC' in bound_enclosure
for name, condition in [('bounded-unbounded-component', 'openC (cpxComplement X)'), ('compact-unbounded-component', 'compactC X'), ('grid-polygon-unbounded-component', 'gridPolygonC X Y')]:
    statement = run('./print-dump', '--math', out / (name + '.umd')).decode().splitlines()[-1]
    assert condition in statement, statement
    assert 'exists (b0.' in statement and 'allImpl (b1.' in statement
    assert 'not (boundedC (pathComponentC b0' in statement

boundary_joined = run('./print-dump', '--math', out / 'grid-cell-boundary-joined.umd').decode().splitlines()[-1]
assert '(Y1 ∈ (closedRectangleC X00 X01))' in boundary_joined
assert 'pathJoinedC (Y1, (cellPointC X0))' in boundary_joined
closed_cell = run('./print-dump', '--math', out / 'grid-closed-cell-component.umd').decode().splitlines()[-1]
assert 'closedRectangleC X00 X01' in closed_cell
assert 'pathComponentC (cellPointC X0) (cpxComplement (polygonTraceC X1))' in closed_cell
boundary_equal = run('./print-dump', '--math', out / 'grid-cells-common-boundary-equal.umd').decode().splitlines()[-1]
assert '(pathComponentC (cellPointC X00)' in boundary_equal and '(pathComponentC (cellPointC X01)' in boundary_equal

predicate_chain = run('./print-dump', '--math', out / 'finite-predicate-chain.umd').decode().splitlines()[-1]
assert '(natural X)' in predicate_chain and 'roundBool (graphApply Y 0)' in predicate_chain
assert '(allImpl (b0. b0 ∈ X)' in predicate_chain
assert '(roundBool (graphApply Y b0)) => (roundBool (graphApply Y (natSucc b0)))' in predicate_chain
predicate_crossing = run('./print-dump', '--math', out / 'finite-predicate-crossing.umd').decode().splitlines()[-1]
assert 'not (roundBool (graphApply Y X))' in predicate_crossing
assert 'existsAnd (b0. b0 ∈ X)' in predicate_crossing
assert '(roundBool (graphApply Y b0)) && (not (roundBool (graphApply Y (natSucc b0))))' in predicate_crossing

real_crossing = run('./print-dump', '--math', out / 'finite-real-crossing.umd').decode().splitlines()[-1]
assert '(natural X0)' in real_crossing and 'existsAnd (b0. b0 ∈ X0)' in real_crossing
assert '((graphApply X1 0) <= Y)' in real_crossing and '(Y < (graphApply X1 X0))' in real_crossing
walk_crossing = run('./print-dump', '--math', out / 'coordinate-walk-crossing.umd').decode().splitlines()[-1]
assert 'coordinateWalkR X0 X1' in walk_crossing
assert 'existsAnd (b0. nextCoordinateR b0 X1)' in walk_crossing
bracket = run('./print-dump', '--math', out / 'finite-grid-bracket.umd').decode().splitlines()[-1]
assert '(finite Y0)' in bracket and '(Y0 ⊆ reals)' in bracket
assert '(X0 <= Y1)' in bracket and '(Y1 < X1)' in bracket
assert 'existsAnd (b0. nextCoordinateR b0 Y0)' in bracket

cell_cover = run('./print-dump', '--math', out / 'finite-grid-cell-cover.umd').decode().splitlines()[-1]
assert '(finite Y00)' in cell_cover and '(finite Y01)' in cell_cover
assert '(Y00 ⊆ reals)' in cell_cover and '(Y01 ⊆ reals)' in cell_cover
assert '(Y1 ∈ (openRectangleC X0 X1))' in cell_cover
assert 'existsAnd (b0. gridCellC b0 Y0)' in cell_cover
assert 'Y1 ∈ (closedRectangleC b0_0 b0_1)' in cell_cover
component_cover = run('./print-dump', '--math', out / 'finite-grid-component-cover.umd').decode().splitlines()[-1]
assert '(gridPolygonC X1 Y0)' in component_cover
assert '(Y1 ∈ (cpxComplement (polygonTraceC X1)))' in component_cover
assert '(pathComponentC Y1 (cpxComplement (polygonTraceC X1))) = (pathComponentC (cellPointC b0)' in component_cover

grid_membership = run('./print-dump', '--math', out / 'grid-cells-membership.umd').decode().splitlines()
assert any('def (gridCellsC X) = select (cartProd (cartProd X0 X0) (cartProd X1 X1))' in line for line in grid_membership)
assert '((Y ∈ (gridCellsC X)) = ((Y ∈ (cartProd (cartProd X0 X0) (cartProd X1 X1))) && (gridCellC Y X)))' in grid_membership[-1]
grid_finite = run('./print-dump', '--math', out / 'grid-cells-finite.umd').decode().splitlines()[-1]
assert '((finite X0) && (finite X1))' in grid_finite and '(finite (gridCellsC X))' in grid_finite
grid_valid = run('./print-dump', '--math', out / 'grid-cells-valid.umd').decode().splitlines()[-1]
assert '((Y ∈ (gridCellsC X)) => (gridCellC Y X))' in grid_valid

record_geometry = run('./print-dump', '--math', out / 'grid-cell-record-geometry.umd').decode().splitlines()[-1]
assert '(closedRectangleC (p0 (cellRecordC X)) (p1 (cellRecordC X))) = (closedRectangleC X0 X1)' in record_geometry
assert '(cellPointC (cellRecordC X)) = (cellPointC X)' in record_geometry
record_validity = run('./print-dump', '--math', out / 'grid-cell-record-validity.umd').decode().splitlines()[-1]
assert '(gridCellC (cellRecordC X) Y) = (gridCellC X Y)' in record_validity
record_member = run('./print-dump', '--math', out / 'grid-cell-record-member.umd').decode().splitlines()[-1]
assert '(gridCellC X Y)' in record_member and '((cellRecordC X) ∈ (gridCellsC Y))' in record_member

for name in ['finite-grid-set-cover', 'finite-grid-set-component-cover']:
    statement = run('./print-dump', '--math', out / (name + '.umd')).decode().splitlines()[-1]
    assert 'existsAnd (b0. b0 ∈ (gridCellsC Y0))' in statement
canonical_cover = run('./print-dump', '--math', out / 'finite-grid-set-cover.umd').decode().splitlines()[-1]
assert 'Y1 ∈ (closedRectangleC b0_0 b0_1)' in canonical_cover
canonical_components = run('./print-dump', '--math', out / 'finite-grid-set-component-cover.umd').decode().splitlines()[-1]
assert '(pathComponentC Y1 (cpxComplement (polygonTraceC X1))) = (pathComponentC (cellPointC b0)' in canonical_components

union_adjacent = run('./print-dump', '--math', out / 'next-coordinate-union.umd').decode().splitlines()[-1]
assert '(nextCoordinateR X Y0)' in union_adjacent
assert 'allImpl (b0. b0 ∈ Y1)' in union_adjacent
assert 'nextCoordinateR X (Y0 ∪ Y1)' in union_adjacent
padding_adjacent = run('./print-dump', '--math', out / 'next-coordinate-padding.umd').decode().splitlines()[-1]
assert '(Y10 <= X0)' in padding_adjacent and '(X1 <= Y11)' in padding_adjacent
assert 'nextCoordinateR X (Y0 ∪ (upair Y10 Y11))' in padding_adjacent
padding_neighbor = run('./print-dump', '--math', out / 'grid-neighbor-padding.umd').decode().splitlines()[-1]
assert '(gridNeighborR X Y0)' in padding_neighbor
assert 'gridNeighborR X (Y0 ∪ (upair Y10 Y11))' in padding_neighbor
for comparison in ['Y10 <= X0', 'X0 <= Y11', 'Y10 <= X1', 'X1 <= Y11']:
    assert comparison in padding_neighbor

vertex_padding = run('./print-dump', '--math', out / 'grid-vertex-padding.umd').decode().splitlines()[-1]
assert '(gridVertexC X Y0)' in vertex_padding and '(gridVertexC X (paddedGridC Y0 Y1))' in vertex_padding
edge_padding = run('./print-dump', '--math', out / 'grid-edge-padding.umd').decode().splitlines()[-1]
assert '(gridEdgeC X Y0)' in edge_padding
assert '(X0 ∈ (closedRectangleC Y10 Y11))' in edge_padding and '(X1 ∈ (closedRectangleC Y10 Y11))' in edge_padding
assert '(gridEdgeC X (paddedGridC Y0 Y1))' in edge_padding

polygon_padding = run('./print-dump', '--math', out / 'grid-polygon-padding.umd').decode().splitlines()[-1]
assert '(gridPolygonC X Y0)' in polygon_padding
assert '((polygonTraceC X) ⊆ (closedRectangleC Y10 Y11))' in polygon_padding
assert '(gridPolygonC X (paddedGridC Y0 Y1))' in polygon_padding

frame = run('./print-dump', '--math', out / 'padded-grid-frame.umd').decode().splitlines()[-1]
for axis, bounds in [('p0', ['Y00', 'Y01']), ('p1', ['Y10', 'Y11'])]:
    assert f'(finite ({axis} (paddedGridC X Y)))' in frame
    assert f'(({axis} (paddedGridC X Y)) ⊆ reals)' in frame
    for bound in bounds:
        assert f'({bound} ∈ ({axis} (paddedGridC X Y)))' in frame

enclosure = run('./print-dump', '--math', out / 'grid-polygon-enclosure.umd').decode().splitlines()[-1]
assert '(gridPolygonC X Y)' in enclosure and '(0 < b0)' in enclosure
assert '(polygonTraceC X) ⊆ (openRectangleC ((realNeg b0), b0) ((realNeg b0), b0))' in enclosure
inclusion = run('./print-dump', '--math', out / 'rectangle-open-in-closed.umd').decode().splitlines()[-1]
assert '(openRectangleC X Y) ⊆ (closedRectangleC X Y)' in inclusion

for name, operator in [('next-coordinate-restrict', 'nextCoordinateR'), ('grid-neighbor-restrict', 'gridNeighborR')]:
    restricted = run('./print-dump', '--math', out / (name + '.umd')).decode().splitlines()[-1]
    assert f'({operator} X Y0)' in restricted and f'({operator} X Y1)' in restricted
    assert '(Y1 ⊆ Y0)' in restricted and '(X0 ∈ Y1)' in restricted and '(X1 ∈ Y1)' in restricted
restricted = run('./print-dump', '--math', out / 'grid-edge-restrict.umd').decode().splitlines()[-1]
assert '(gridEdgeC X Y0)' in restricted and '(gridEdgeC X Y1)' in restricted
assert '(Y10 ⊆ Y00)' in restricted and '(Y11 ⊆ Y01)' in restricted
assert '(gridVertexC X0 Y1)' in restricted and '(gridVertexC X1 Y1)' in restricted

contained = run('./print-dump', '--math', out / 'coordinate-grid-contained.umd').decode().splitlines()[-1]
assert '(allImpl (b0. b0 ∈ X) (b0. gridVertexC b0 Y))' in contained
assert '((p0 (coordinateGridC X)) ⊆ Y0)' in contained and '((p1 (coordinateGridC X)) ⊆ Y1)' in contained
vertices = run('./print-dump', '--math', out / 'grid-polygon-vertex-image.umd').decode().splitlines()[-1]
assert '(gridPolygonC X Y)' in vertices
assert '(allImpl (b0. b0 ∈ (funImage X)) (b0. gridVertexC b0 Y))' in vertices

finite_polygon = run('./print-dump', '--math', out / 'grid-polygon-finite-grid.umd').decode().splitlines()[-1]
assert '(gridPolygonC X (coordinateGridC (funImage X)))' in finite_polygon
for projection in ['p0', 'p1']:
    assert f'(finite ({projection} (coordinateGridC (funImage X))))' in finite_polygon
framed = run('./print-dump', '--math', out / 'grid-polygon-framed.umd').decode().splitlines()[-1]
assert '(exists (b0. ((real b0) && (0 < b0))' in framed
assert '(polygonTraceC X) ⊆ (openRectangleC ((realNeg b0), b0) ((realNeg b0), b0))' in framed
assert '(gridPolygonC X (paddedGridC (coordinateGridC (funImage X))' in framed
for projection in ['p0', 'p1']:
    coordinates = f'(({projection} (coordinateGridC (funImage X))) ∪ (upair (realNeg b0) b0))'
    for fact in [f'(finite {coordinates})', f'({coordinates} ⊆ reals)', f'((realNeg b0) ∈ {coordinates})', f'(b0 ∈ {coordinates})']:
        assert fact in framed, (fact, framed)

cover = run('./print-dump', '--math', out / 'plane-subset-complement-cover.umd').decode().splitlines()[-1]
assert cover == 'def (challenge X Y) = ((X ⊆ Y) => (complexes ⊆ (Y ∪ (cpxComplement X))))'
nested = run('./print-dump', '--math', out / 'bounded-nested-squares.umd').decode().splitlines()[-1]
assert nested.count('exists (') == 1
assert '(real b0_0)' in nested and '(real b0_1)' in nested
assert '(0 < b0_0)' in nested and '(0 < b0_1)' in nested
inner = '(closedRectangleC ((realNeg b0_0), b0_0) ((realNeg b0_0), b0_0))'
outer = '(openRectangleC ((realNeg b0_1), b0_1) ((realNeg b0_1), b0_1))'
assert f'(X ⊆ {inner})' in nested and f'({inner} ⊆ {outer})' in nested

frame = run('./print-dump', '--math', out / 'grid-polygon-frame.umd').decode().splitlines()[-1]
assert '(gridPolygonC X Y0)' in frame
assert '(polygonTraceC X) ⊆ (closedRectangleC Y10 Y11)' in frame
assert '(gridPolygonC X (paddedGridC (coordinateGridC (funImage X)) Y1))' in frame
for point in ['Y100', 'Y101', 'Y110', 'Y111']:
    assert f'({point} ∈ reals)' in frame

component_cover = run('./print-dump', '--math', out / 'component-enclosure-cover.umd').decode().splitlines()[-1]
assert '(Y0 ⊆ complexes)' in component_cover and '(X0 ⊆ X1)' in component_cover
assert '((cpxComplement X0) ⊆ (pathComponentC Y1 Y0))' in component_cover
assert '(allImpl (b0. b0 ∈ Y0) (b0. (b0 ∈ X1) || ((pathComponentC b0 Y0) = (pathComponentC Y1 Y0))))' in component_cover

framed_cover = run('./print-dump', '--math', out / 'framed-grid-component-cover.umd').decode().splitlines()[-1]
assert '(gridPolygonC X1 Y0)' in framed_cover
assert '((closedRectangleC Y10 Y11) ⊆ (openRectangleC X00 X01))' in framed_cover
assert '(existsAnd (b0. b0 ∈ (cpxComplement (polygonTraceC X1)))' in framed_cover
assert '(existsAnd (b2. b2 ∈ (gridCellsC Y0))' in framed_cover
assert '(pathComponentC b0 (cpxComplement (polygonTraceC X1)))' in framed_cover
assert '(pathComponentC b1 (cpxComplement (polygonTraceC X1)))' in framed_cover
assert '(pathComponentC (cellPointC b2) (cpxComplement (polygonTraceC X1)))' in framed_cover

polygon_cover = run('./print-dump', '--math', out / 'grid-polygon-component-cover.umd').decode().splitlines()[-1]
assert polygon_cover.startswith('def (challenge X Y) = ((gridPolygonC X Y) => (exists (b0.')
assert '(finite (gridCellsC b0_0))' in polygon_cover
assert '(b0_1 ∈ (cpxComplement (polygonTraceC X)))' in polygon_cover
assert '(allImpl (b1. b1 ∈ (cpxComplement (polygonTraceC X)))' in polygon_cover
assert '(pathComponentC (p1 b0) (cpxComplement (polygonTraceC X)))' in polygon_cover
assert '(existsAnd (b2. b2 ∈ (gridCellsC (p0 b0)))' in polygon_cover
assert '(pathComponentC (cellPointC b2) (cpxComplement (polygonTraceC X)))' in polygon_cover

ray = run('./print-dump', '--math', out / 'ray-crossing-symmetric.umd').decode().splitlines()
assert ray[-1] == 'def (challenge X Y) = ((rayCrossingC X Y) = (rayCrossingC (X1, X0) Y))'
ray_definition = next(line for line in ray if line.startswith('def (rayCrossingC X Y)'))
assert '((realPart Y) < (realPart X0))' in ray_definition
assert '((imagPart X0) <= (imagPart Y))' in ray_definition
assert '((imagPart Y) < (imagPart X1))' in ray_definition
assert '((imagPart X1) <= (imagPart Y))' in ray_definition
assert '((imagPart Y) < (imagPart X0))' in ray_definition
crossings = run('./print-dump', '--math', out / 'polygon-crossings-finite.umd').decode().splitlines()
assert crossings[-1] == 'def (challenge X Y) = finite (polygonCrossingsC X Y)'
edge_definition = next(line for line in crossings if line.startswith('def (polygonEdgeC X Y)'))
assert '(Y = (toNat (walkLength X)))' in edge_definition and '(walkStartC X)' in edge_definition
crossing_definition = next(line for line in crossings if line.startswith('def (polygonCrossingsC X Y)'))
assert '(natSucc (walkLength X))' in crossing_definition
assert '(b0. rayCrossingC (polygonEdgeC X b0) Y)' in crossing_definition
rounded_polygon = run('./print-dump', '--math', out / 'polygon-parity-rounded.umd').decode().splitlines()[-1]
assert rounded_polygon == 'def (challenge X Y) = ((roundBool (polygonParityC X Y)) = (polygonParityC X Y))'

indexed_step = run('./print-dump', '--math', out / 'polygon-edge-step.umd').decode().splitlines()[-1]
assert indexed_step == 'def (challenge X Y) = ((Y ∈ (toNat (walkLength X))) => ((polygonEdgeC X Y) = ((graphApply X Y), (graphApply X (natSucc Y)))))'
indexed_close = run('./print-dump', '--math', out / 'polygon-edge-close.umd').decode().splitlines()[-1]
assert indexed_close == 'def (challenge X Y) = ((polygonEdgeC X (toNat (walkLength X))) = ((walkEndC X), (walkStartC X)))'
indexed_edges = run('./print-dump', '--math', out / 'grid-polygon-indexed-edges.umd').decode().splitlines()[-1]
assert indexed_edges == 'def (challenge X Y) = ((gridPolygonC X Y) => (allImpl (b0. b0 ∈ (natSucc (walkLength X))) (b0. gridEdgeC (polygonEdgeC X b0) Y)))'

origin_invariance = run('./print-dump', '--math', out / 'ray-crossing-origin-invariant.umd').decode().splitlines()[-1]
assert origin_invariance == 'def (challenge X Y) = ((((imagPart Y0) = (imagPart Y1)) && (((realPart Y0) < (realPart X0)) = ((realPart Y1) < (realPart X0)))) => ((rayCrossingC X Y0) = (rayCrossingC X Y1)))'
crossing_membership = run('./print-dump', '--math', out / 'polygon-crossings-membership.umd').decode().splitlines()[-1]
assert crossing_membership == 'def (challenge X Y) = ((Y0 ∈ (polygonCrossingsC X Y1)) = ((Y0 ∈ (natSucc (walkLength X))) && (rayCrossingC (polygonEdgeC X Y0) Y1)))'

horizontal_exclusion = run('./print-dump', '--math', out / 'ray-crossing-horizontal-excluded.umd').decode().splitlines()[-1]
assert horizontal_exclusion == 'def (challenge X Y) = (((imagPart X0) = (imagPart X1)) => (not (rayCrossingC X Y)))'
right_exclusion = run('./print-dump', '--math', out / 'ray-crossing-right-excluded.umd').decode().splitlines()[-1]
assert right_exclusion == 'def (challenge X Y) = (((realPart X0) <= (realPart Y)) => (not (rayCrossingC X Y)))'

ray_rightward = run('./print-dump', '--math', out / 'ray-crossing-rightward.umd').decode().splitlines()[-1]
assert ray_rightward == 'def (challenge X Y) = ((((imagPart Y0) = (imagPart Y1)) && ((realPart Y0) <= (realPart Y1))) => ((rayCrossingC X Y1) => (rayCrossingC X Y0)))'
sets_rightward = run('./print-dump', '--math', out / 'polygon-crossings-rightward.umd').decode().splitlines()[-1]
assert sets_rightward == 'def (challenge X Y) = ((((imagPart Y0) = (imagPart Y1)) && ((realPart Y0) <= (realPart Y1))) => ((polygonCrossingsC X Y1) ⊆ (polygonCrossingsC X Y0)))'

lost_crossing = run('./print-dump', '--math', out / 'ray-crossing-lost.umd').decode().splitlines()[-1]
assert lost_crossing == 'def (challenge X Y) = (((imagPart Y0) = (imagPart Y1)) => (((rayCrossingC X Y0) && (not (rayCrossingC X Y1))) = ((rayCrossingC X Y0) && ((realPart X0) <= (realPart Y1)))))'

ray_trace = run('./print-dump', '--math', out / 'ray-crossing-trace.umd').decode().splitlines()[-1]
assert ray_trace == 'def (challenge X Y) = ((rayCrossingC X Y) => ((cpxPair (realPart X0) (imagPart Y)) ∈ (axisTraceC X0 X1)))'

lost_intersection = run('./print-dump', '--math', out / 'ray-crossing-lost-intersection.umd').decode().splitlines()[-1]
assert lost_intersection == 'def (challenge X Y) = ((((imagPart Y0) = (imagPart Y1)) && ((rayCrossingC X Y0) && (not (rayCrossingC X Y1)))) => (((cpxPair (realPart X0) (imagPart Y0)) ∈ (axisTraceC X0 X1)) && ((cpxPair (realPart X0) (imagPart Y0)) ∈ (axisTraceC Y0 Y1))))'

disjoint_move = run('./print-dump', '--math', out / 'ray-crossing-disjoint-move.umd').decode().splitlines()[-1]
assert disjoint_move == 'def (challenge X Y) = ((((imagPart Y0) = (imagPart Y1)) && (disjoint (axisTraceC X0 X1) (axisTraceC Y0 Y1))) => ((rayCrossingC X Y0) = (rayCrossingC X Y1)))'

indexed_trace = run('./print-dump', '--math', out / 'polygon-edge-trace-contained.umd').decode().splitlines()[-1]
assert indexed_trace == 'def (challenge X Y) = ((Y ∈ (natSucc (walkLength X))) => ((axisTraceC (p0 (polygonEdgeC X Y)) (p1 (polygonEdgeC X Y))) ⊆ (polygonTraceC X)))'

for name, symbol in [('polygon-crossings-disjoint-move', 'polygonCrossingsC'), ('polygon-parity-disjoint-move', 'polygonParityC')]:
    statement = run('./print-dump', '--math', out / (name + '.umd')).decode().splitlines()[-1]
    assert statement == f'def (challenge X Y) = ((((imagPart Y0) = (imagPart Y1)) && (disjoint (polygonTraceC X) (axisTraceC Y0 Y1))) => (({symbol} X Y0) = ({symbol} X Y1)))'

single_loss_statements = [run('./print-dump', '--math', out / (name + '.umd')).decode().splitlines()[-1] for name in ['polygon-crossings-single-loss', 'polygon-parity-single-loss']]
for statement in single_loss_statements:
    assert '(X1 ∈ (natSucc (walkLength X0)))' in statement
    assert '(not (rayCrossingC (polygonEdgeC X0 X1) Y1))' in statement
    assert '(allImpl (b0. b0 ∈ (natSucc (walkLength X0))) (b0. (not (b0 = X1)) => ((rayCrossingC (polygonEdgeC X0 b0) Y0) = (rayCrossingC (polygonEdgeC X0 b0) Y1))))' in statement
assert single_loss_statements[0].endswith('=> ((polygonCrossingsC X0 Y0) = ((polygonCrossingsC X0 Y1) ∪ (singleton X1))))')
assert single_loss_statements[1].endswith('=> ((polygonParityC X0 Y0) = (not (polygonParityC X0 Y1))))')

isolated_lines = run('./print-dump', '--math', out / 'polygon-parity-isolated-crossing.umd').decode().splitlines()
assert 'def (polygonEdgeTraceC X Y) = axisTraceC (p0 (polygonEdgeC X Y)) (p1 (polygonEdgeC X Y))' in isolated_lines
isolated = isolated_lines[-1]
assert '((imagPart Y0) = (imagPart Y1))' in isolated
assert '(X1 ∈ (natSucc (walkLength X0)))' in isolated
assert '(not (rayCrossingC (polygonEdgeC X0 X1) Y1))' in isolated
assert '(allImpl (b0. b0 ∈ (natSucc (walkLength X0))) (b0. (not (b0 = X1)) => (disjoint (polygonEdgeTraceC X0 b0) (axisTraceC Y0 Y1))))' in isolated
assert isolated.endswith('=> ((polygonParityC X0 Y0) = (not (polygonParityC X0 Y1))))')

vertical_step = run('./print-dump', '--math', out / 'vertical-ray-crossing-step.umd').decode().splitlines()[-1]
assert vertical_step == 'def (challenge X Y) = ((((X00 <= Y1) && (Y1 < X01)) && ((Y00 < X1) && (X1 <= Y01))) => ((rayCrossingC ((cpxPair X1 X00), (cpxPair X1 X01)) (cpxPair Y00 Y1)) && (not (rayCrossingC ((cpxPair X1 X00), (cpxPair X1 X01)) (cpxPair Y01 Y1)))))'

first_endpoint = run('./print-dump', '--math', out / 'polygon-edge-first.umd').decode().splitlines()[-1]
assert first_endpoint == 'def (challenge X Y) = ((p0 (polygonEdgeC X Y)) = (graphApply X Y))'
edge_injective = run('./print-dump', '--math', out / 'polygon-edge-injective.umd').decode().splitlines()[-1]
assert edge_injective == 'def (challenge X Y) = (((vertexSimpleWalkC X) && ((Y0 ∈ (succ (walkLength X))) && (Y1 ∈ (succ (walkLength X))))) => (((polygonEdgeC X Y0) = (polygonEdgeC X Y1)) => (Y0 = Y1)))'

no_reverse = run('./print-dump', '--math', out / 'simple-walk-no-reverse-edges.umd').decode().splitlines()[-1]
assert no_reverse == 'def (challenge X Y) = (((vertexSimpleWalkC X) && ((Y0 ∈ (walkLength X)) && (Y1 ∈ (walkLength X)))) => (not (((graphApply X Y0) = (graphApply X (natSucc Y1))) && ((graphApply X (natSucc Y0)) = (graphApply X Y1)))))'

closing_distinct = run('./print-dump', '--math', out / 'simple-walk-closing-distinct.umd').decode().splitlines()[-1]
assert closing_distinct == 'def (challenge X Y) = (((vertexSimpleWalkC X) && ((1 ∈ (walkLength X)) && (Y ∈ (walkLength X)))) => ((not (((graphApply X Y) = (graphApply X (walkLength X))) && ((graphApply X (natSucc Y)) = (graphApply X 0)))) && (not (((graphApply X Y) = (graphApply X 0)) && ((graphApply X (natSucc Y)) = (graphApply X (walkLength X)))))))'

# Include the closing edge, and exclude the degenerate two-way traversal.
unoriented = run('./print-dump', '--math', out / 'polygon-edge-unoriented-injective.umd').decode().splitlines()[-1]
assert unoriented == 'def (challenge X Y) = (((vertexSimpleWalkC X) && ((1 ∈ (walkLength X)) && ((Y0 ∈ (succ (walkLength X))) && (Y1 ∈ (succ (walkLength X)))))) => ((sameEdgeC (polygonEdgeC X Y0) (polygonEdgeC X Y1)) => (Y0 = Y1)))'

indexed_intersection = run('./print-dump', '--math', out / 'polygon-indexed-intersection.umd').decode().splitlines()[-1]
assert indexed_intersection == 'def (challenge X Y) = (((gridPolygonC X Y0) && (((Y10 ∈ (natSucc (walkLength X))) && (Y11 ∈ (natSucc (walkLength X)))) && (not (Y10 = Y11)))) => (((polygonEdgeTraceC X Y10) ∩ (polygonEdgeTraceC X Y11)) ⊆ (upair (p0 (polygonEdgeC X Y11)) (p1 (polygonEdgeC X Y11)))))'
indexed_interior = run('./print-dump', '--math', out / 'polygon-indexed-interior-disjoint.umd').decode().splitlines()[-1]
assert indexed_interior == 'def (challenge X Y) = (((gridPolygonC X Y0) && (((Y10 ∈ (natSucc (walkLength X))) && (Y11 ∈ (natSucc (walkLength X)))) && (not (Y10 = Y11)))) => (disjoint (polygonEdgeTraceC X Y10) (edgeInteriorC (polygonEdgeC X Y11))))'

other_edges = run('./print-dump', '--math', out / 'polygon-other-edges-finite.umd').decode().splitlines()
assert 'def (polygonOtherEdgesC X Y) = image (select (natSucc (walkLength X)) (b0. not (b0 = Y))) (b0. polygonEdgeTraceC X b0)' in other_edges
assert other_edges[-1] == 'def (challenge X Y) = finite (polygonOtherEdgesC X Y)'
compact_edge = run('./print-dump', '--math', out / 'polygon-edge-trace-compact.umd').decode().splitlines()[-1]
assert compact_edge == 'def (challenge X Y) = compactC (polygonEdgeTraceC X Y)'
local_isolation = run('./print-dump', '--math', out / 'polygon-edge-local-isolation.umd').decode().splitlines()
assert 'def (polygonOtherTraceC X Y) = bigunion (polygonOtherEdgesC X Y)' in local_isolation
assert local_isolation[-1] == 'def (challenge X Y) = (((gridPolygonC X Y0) && ((Y10 ∈ (natSucc (walkLength X))) && (Y11 ∈ (edgeInteriorC (polygonEdgeC X Y10))))) => (pointSeparatedC Y11 (polygonOtherTraceC X Y10)))'

other_inclusion = run('./print-dump', '--math', out / 'polygon-other-trace-inclusion.umd').decode().splitlines()[-1]
assert other_inclusion == 'def (challenge X Y) = (((Y0 ∈ (natSucc (walkLength X))) && (not (Y0 = Y1))) => ((polygonEdgeTraceC X Y0) ⊆ (polygonOtherTraceC X Y1)))'
other_crossing = run('./print-dump', '--math', out / 'polygon-parity-other-trace-crossing.umd').decode().splitlines()[-1]
assert other_crossing == 'def (challenge X Y) = ((((imagPart Y0) = (imagPart Y1)) && ((X1 ∈ (natSucc (walkLength X0))) && ((rayCrossingC (polygonEdgeC X0 X1) Y0) && ((not (rayCrossingC (polygonEdgeC X0 X1) Y1)) && (disjoint (polygonOtherTraceC X0 X1) (axisTraceC Y0 Y1)))))) => ((polygonParityC X0 Y0) = (not (polygonParityC X0 Y1))))'

separated_ball = run('./print-dump', '--math', out / 'point-separated-ball.umd').decode().splitlines()[-1]
assert separated_ball == 'def (challenge X Y) = ((pointSeparatedC X Y) => (existsAnd (b0. (real b0) && (0 < b0)) (b0. disjoint Y (cpxBall X b0))))'
isolating_ball = run('./print-dump', '--math', out / 'polygon-edge-isolating-ball.umd').decode().splitlines()[-1]
assert isolating_ball == 'def (challenge X Y) = (((gridPolygonC X Y0) && ((Y10 ∈ (natSucc (walkLength X))) && (Y11 ∈ (edgeInteriorC (polygonEdgeC X Y10))))) => (existsAnd (b0. (real b0) && (0 < b0)) (b0. disjoint (polygonOtherTraceC X Y10) (cpxBall Y11 b0))))'
segment_avoids = run('./print-dump', '--math', out / 'axis-trace-avoiding-ball.umd').decode().splitlines()[-1]
assert segment_avoids == 'def (challenge X Y) = (((disjoint Y0 (cpxBall Y10 Y11)) && ((axisAlignedC X0 X1) && ((X0 ∈ (cpxBall Y10 Y11)) && (X1 ∈ (cpxBall Y10 Y11))))) => (disjoint Y0 (axisTraceC X0 X1)))'

ball_straddle = run('./print-dump', '--math', out / 'horizontal-ball-straddle.umd').decode().splitlines()[-1]
assert ball_straddle == 'def (challenge X Y) = ((0 < Y) => (exists (b0. ((real b0_0) && (real b0_1)) && (((b0_0 < (realPart X)) && ((realPart X) < b0_1)) && (((cpxPair b0_0 (imagPart X)) ∈ (cpxBall X Y)) && ((cpxPair b0_1 (imagPart X)) ∈ (cpxBall X Y)))))))'
avoiding_straddle = run('./print-dump', '--math', out / 'horizontal-avoiding-straddle.umd').decode().splitlines()[-1]
assert avoiding_straddle == 'def (challenge X Y) = (((0 < Y0) && (disjoint Y1 (cpxBall X Y0))) => (exists (b0. ((real b0_0) && (real b0_1)) && (((b0_0 < (realPart X)) && ((realPart X) < b0_1)) && ((((cpxPair b0_0 (imagPart X)) ∈ (cpxBall X Y0)) && ((cpxPair b0_1 (imagPart X)) ∈ (cpxBall X Y0))) && (disjoint Y1 (axisTraceC (cpxPair b0_0 (imagPart X)) (cpxPair b0_1 (imagPart X)))))))))'

vertical_local = run('./print-dump', '--math', out / 'vertical-isolated-crossing.umd').decode().splitlines()[-1]
assert vertical_local == 'def (challenge X Y) = ((((X00 < Y0) && (Y0 < X01)) && (pointSeparatedC (cpxPair X1 Y0) Y1)) => (exists (b0. ((real b0_0) && (real b0_1)) && (((b0_0 < X1) && (X1 < b0_1)) && (((rayCrossingC ((cpxPair X1 X00), (cpxPair X1 X01)) (cpxPair b0_0 Y0)) && (not (rayCrossingC ((cpxPair X1 X00), (cpxPair X1 X01)) (cpxPair b0_1 Y0)))) && (disjoint Y1 (axisTraceC (cpxPair b0_0 Y0) (cpxPair b0_1 Y0))))))))'
polygon_vertical = run('./print-dump', '--math', out / 'polygon-vertical-local-parity.umd').decode().splitlines()[-1]
assert polygon_vertical == 'def (challenge X Y) = (((gridPolygonC X0 Y0) && ((X1 ∈ (natSucc (walkLength X0))) && ((((real Y100) && (real Y101)) && ((real Y110) && (real Y111))) && (((Y100 < Y111) && (Y111 < Y101)) && ((polygonEdgeC X0 X1) = ((cpxPair Y110 Y100), (cpxPair Y110 Y101))))))) => (exists (b0. ((real b0_0) && (real b0_1)) && (((b0_0 < Y110) && (Y110 < b0_1)) && ((disjoint (polygonOtherTraceC X0 X1) (axisTraceC (cpxPair b0_0 Y111) (cpxPair b0_1 Y111))) && ((polygonParityC X0 (cpxPair b0_0 Y111)) = (not (polygonParityC X0 (cpxPair b0_1 Y111)))))))))'

assert run('./print-dump', '--math', out / 'polygon-indexed-containment.umd').decode().splitlines()[-1] == 'def (challenge X Y) = (((gridPolygonC X Y0) && (allImpl (b0. b0 ∈ (natSucc (walkLength X))) (b0. (polygonEdgeTraceC X b0) ⊆ Y1))) => ((polygonTraceC X) ⊆ Y1))'

assert run('./print-dump', '--math', out / 'polygon-trace-split-cover.umd').decode().splitlines()[-1] == 'def (challenge X Y) = ((gridPolygonC X Y0) => ((polygonTraceC X) ⊆ ((polygonEdgeTraceC X Y1) ∪ (polygonOtherTraceC X Y1))))'

assert run('./print-dump', '--math', out / 'axis-trace-vertical-coordinate.umd').decode().splitlines()[-1] == 'def (challenge X Y) = ((((realPart X0) = (realPart X1)) && (Y ∈ (axisTraceC X0 X1))) => ((realPart Y) = (realPart X0)))'

assert run('./print-dump', '--math', out / 'polygon-vertical-complement-parity.umd').decode().splitlines()[-1] == 'def (challenge X Y) = (((gridPolygonC X0 Y0) && ((X1 ∈ (natSucc (walkLength X0))) && ((((real Y100) && (real Y101)) && ((real Y110) && (real Y111))) && (((Y100 < Y111) && (Y111 < Y101)) && ((polygonEdgeC X0 X1) = ((cpxPair Y110 Y100), (cpxPair Y110 Y101))))))) => (exists (b0. ((real b0_0) && (real b0_1)) && (((b0_0 < Y110) && (Y110 < b0_1)) && ((((cpxPair b0_0 Y111) ∈ (cpxComplement (polygonTraceC X0))) && ((cpxPair b0_1 Y111) ∈ (cpxComplement (polygonTraceC X0)))) && ((polygonParityC X0 (cpxPair b0_0 Y111)) = (not (polygonParityC X0 (cpxPair b0_1 Y111)))))))))'

assert run('./print-dump', '--math', out / 'ray-crossing-height-form.umd').decode().splitlines()[-1] == 'def (challenge X Y) = ((rayCrossingC X Y) = (((realPart X0) = (realPart X1)) && (((realPart Y) < (realPart X0)) && (((imagPart X0) <= (imagPart Y)) ^^ ((imagPart X1) <= (imagPart Y))))))'

assert run('./print-dump', '--math', out / 'ray-crossing-height-invariant.umd').decode().splitlines()[-1] == 'def (challenge X Y) = ((((realPart Y0) = (realPart Y1)) && ((((imagPart X0) <= (imagPart Y0)) = ((imagPart X0) <= (imagPart Y1))) && (((imagPart X1) <= (imagPart Y0)) = ((imagPart X1) <= (imagPart Y1))))) => ((rayCrossingC X Y0) = (rayCrossingC X Y1)))'

assert run('./print-dump', '--math', out / 'polygon-crossings-invariant.umd').decode().splitlines()[-1] == 'def (challenge X Y) = ((allImpl (b0. b0 ∈ (natSucc (walkLength X))) (b0. (rayCrossingC (polygonEdgeC X b0) Y0) = (rayCrossingC (polygonEdgeC X b0) Y1))) => ((polygonCrossingsC X Y0) = (polygonCrossingsC X Y1)))'

assert run('./print-dump', '--math', out / 'real-threshold-gap.umd').decode().splitlines()[-1] == 'def (challenge X Y) = (((X0 <= X1) && (not ((X0 < Y) && (Y <= X1)))) => ((Y <= X0) = (Y <= X1)))'

assert run('./print-dump', '--math', out / 'ray-crossing-vertical-gap.umd').decode().splitlines()[-1] == 'def (challenge X Y) = ((((realPart Y0) = (realPart Y1)) && (((imagPart Y0) <= (imagPart Y1)) && ((not (((imagPart Y0) < (imagPart X0)) && ((imagPart X0) <= (imagPart Y1)))) && (not (((imagPart Y0) < (imagPart X1)) && ((imagPart X1) <= (imagPart Y1))))))) => ((rayCrossingC X Y0) = (rayCrossingC X Y1)))'

assert run('./print-dump', '--math', out / 'polygon-crossings-vertical-gap.umd').decode().splitlines()[-1] == 'def (challenge X Y) = ((((realPart Y0) = (realPart Y1)) && (((imagPart Y0) <= (imagPart Y1)) && (allImpl (b0. b0 ∈ (natSucc (walkLength X))) (b0. (not (((imagPart Y0) < (imagPart (p0 (polygonEdgeC X b0)))) && ((imagPart (p0 (polygonEdgeC X b0))) <= (imagPart Y1)))) && (not (((imagPart Y0) < (imagPart (p1 (polygonEdgeC X b0)))) && ((imagPart (p1 (polygonEdgeC X b0))) <= (imagPart Y1)))))))) => ((polygonCrossingsC X Y0) = (polygonCrossingsC X Y1)))'

assert run('./print-dump', '--math', out / 'polygon-parity-vertical-gap.umd').decode().splitlines()[-1] == 'def (challenge X Y) = ((((realPart Y0) = (realPart Y1)) && (((imagPart Y0) <= (imagPart Y1)) && (allImpl (b0. b0 ∈ (natSucc (walkLength X))) (b0. (not (((imagPart Y0) < (imagPart (p0 (polygonEdgeC X b0)))) && ((imagPart (p0 (polygonEdgeC X b0))) <= (imagPart Y1)))) && (not (((imagPart Y0) < (imagPart (p1 (polygonEdgeC X b0)))) && ((imagPart (p1 (polygonEdgeC X b0))) <= (imagPart Y1)))))))) => ((polygonParityC X Y0) = (polygonParityC X Y1)))'

assert run('./print-dump', '--math', out / 'polygon-crossings-two-changes.umd').decode().splitlines()[-1] == 'def (challenge X Y) = ((((Y00 ∈ (natSucc (walkLength X))) && (Y01 ∈ (natSucc (walkLength X)))) && ((not (Y00 = Y01)) && (allImpl (b0. b0 ∈ (natSucc (walkLength X))) (b0. ((rayCrossingC (polygonEdgeC X b0) Y10) ^^ (rayCrossingC (polygonEdgeC X b0) Y11)) = (b0 ∈ (upair Y00 Y01)))))) => (((polygonCrossingsC X Y10) △ (polygonCrossingsC X Y11)) = (upair Y00 Y01)))'

assert run('./print-dump', '--math', out / 'polygon-parity-two-changes.umd').decode().splitlines()[-1] == 'def (challenge X Y) = ((((Y00 ∈ (natSucc (walkLength X))) && (Y01 ∈ (natSucc (walkLength X)))) && ((not (Y00 = Y01)) && (allImpl (b0. b0 ∈ (natSucc (walkLength X))) (b0. ((rayCrossingC (polygonEdgeC X b0) Y10) ^^ (rayCrossingC (polygonEdgeC X b0) Y11)) = (b0 ∈ (upair Y00 Y01)))))) => ((polygonParityC X Y10) = (polygonParityC X Y11)))'

assert run('./print-dump', '--math', out / 'real-threshold-change.umd').decode().splitlines()[-1] == 'def (challenge X Y) = ((X0 <= X1) => (((Y <= X0) ^^ (Y <= X1)) = ((X0 < Y) && (Y <= X1))))'

assert run('./print-dump', '--math', out / 'ray-crossing-vertical-change.umd').decode().splitlines()[-1] == 'def (challenge X Y) = ((((realPart Y0) = (realPart Y1)) && ((imagPart Y0) <= (imagPart Y1))) => (((rayCrossingC X Y0) ^^ (rayCrossingC X Y1)) = (((realPart X0) = (realPart X1)) && (((realPart Y0) < (realPart X0)) && ((((imagPart Y0) < (imagPart X0)) && ((imagPart X0) <= (imagPart Y1))) ^^ (((imagPart Y0) < (imagPart X1)) && ((imagPart X1) <= (imagPart Y1))))))))'

assert run('./print-dump', '--math', out / 'horizontal-edge-vertical-intersection.umd').decode().splitlines()[-1] == 'def (challenge X Y) = (((((imagPart X0) = (imagPart X1)) && ((realPart Y0) = (realPart Y1))) && ((((realPart X0) <= (realPart Y0)) && ((realPart Y0) < (realPart X1))) && (((imagPart Y0) < (imagPart X0)) && ((imagPart X0) <= (imagPart Y1))))) => (((cpxPair (realPart Y0) (imagPart X0)) ∈ (axisTraceC X0 X1)) && ((cpxPair (realPart Y0) (imagPart X0)) ∈ (axisTraceC Y0 Y1))))'

assert run('./print-dump', '--math', out / 'horizontal-edge-gap-sides.umd').decode().splitlines()[-1] == 'def (challenge X Y) = (((((imagPart X0) = (imagPart X1)) && ((realPart Y0) = (realPart Y1))) && ((disjoint (axisTraceC X0 X1) (axisTraceC Y0 Y1)) && (((imagPart Y0) < (imagPart X0)) && ((imagPart X0) <= (imagPart Y1))))) => (((realPart Y0) < (realPart X0)) = ((realPart Y0) < (realPart X1))))'

assert run('./print-dump', '--math', out / 'horizontal-edge-endpoint-change.umd').decode().splitlines()[-1] == 'def (challenge X Y) = (((((imagPart X0) = (imagPart X1)) && ((realPart Y0) = (realPart Y1))) && (disjoint (axisTraceC X0 X1) (axisTraceC Y0 Y1))) => ((rayEndpointChangeC X0 Y) = (rayEndpointChangeC X1 Y)))'

assert run('./print-dump', '--math', out / 'ray-crossing-endpoint-change.umd').decode().splitlines()[-1] == 'def (challenge X Y) = (((axisAlignedC X0 X1) && ((((realPart Y0) = (realPart Y1)) && ((imagPart Y0) <= (imagPart Y1))) && (disjoint (axisTraceC X0 X1) (axisTraceC Y0 Y1)))) => (((rayCrossingC X Y0) ^^ (rayCrossingC X Y1)) = ((rayEndpointChangeC X0 Y) ^^ (rayEndpointChangeC X1 Y))))'

# The final motion theorem allows either direction, but requires the entire
# closed segment to miss the polygon; the crossing-set bridge is upward-only.
vertical = run('./print-dump', '--math', out / 'polygon-parity-vertical-move.umd').decode()
assert vertical.splitlines()[-1] == 'def (challenge X Y) = (((gridPolygonC X Y0) && (((realPart Y10) = (realPart Y11)) && (disjoint (polygonTraceC X) (axisTraceC Y10 Y11)))) => ((polygonParityC X Y10) = (polygonParityC X Y11)))'
cycle = run('./print-dump', '--math', out / 'polygon-crossings-cycle.umd').decode()
assert cycle.splitlines()[-1] == 'def (challenge X Y) = (((gridPolygonC X Y0) && ((((realPart Y10) = (realPart Y11)) && ((imagPart Y10) <= (imagPart Y11))) && (disjoint (polygonTraceC X) (axisTraceC Y10 Y11)))) => (((polygonCrossingsC X Y10) △ (polygonCrossingsC X Y11)) = (cycleChanges (walkLength X) (polygonEndpointValuesC X Y1))))'
values = run('./print-dump', '--math', out / 'polygon-endpoint-value.umd').decode()
assert 'def (polygonEndpointValuesC X Y) = functionGraph (natSucc (walkLength X)) (b0. rayEndpointChangeC (graphApply X b0) Y)' in values

# Segment, finite-walk and component interfaces keep the full avoidance
# premise and impose no positive-length or endpoint-order restriction.
parity_transport = {
    'polygon-parity-aligned-move': 'def (challenge X Y) = (((gridPolygonC X Y0) && ((axisAlignedC Y10 Y11) && (disjoint (polygonTraceC X) (axisTraceC Y10 Y11)))) => ((polygonParityC X Y10) = (polygonParityC X Y11)))',
    'polygon-parity-walk': 'def (challenge X Y) = (((gridPolygonC X0 X1) && (walkInC Y (cpxComplement (polygonTraceC X0)))) => ((polygonParityC X0 (walkStartC Y)) = (polygonParityC X0 (walkEndC Y))))',
    'polygon-parity-rectilinear-joined': 'def (challenge X Y) = (((gridPolygonC X0 X1) && (rectilinearJoinedC Y (cpxComplement (polygonTraceC X0)))) => ((polygonParityC X0 Y0) = (polygonParityC X0 Y1)))',
    'polygon-parity-path-joined': 'def (challenge X Y) = (((gridPolygonC X0 X1) && (pathJoinedC Y (cpxComplement (polygonTraceC X0)))) => ((polygonParityC X0 Y0) = (polygonParityC X0 Y1)))',
    'polygon-parity-component': 'def (challenge X Y) = (((gridPolygonC X0 X1) && (Y1 ∈ (pathComponentC Y0 (cpxComplement (polygonTraceC X0))))) => ((polygonParityC X0 Y0) = (polygonParityC X0 Y1)))',
}
for name, statement in parity_transport.items():
    assert run('./print-dump', '--math', out / (name + '.umd')).decode().splitlines()[-1] == statement


# Local separation must keep every selected-edge premise from the witness
# theorem. Neither distinct components nor disconnection asserts a two-set cover.
local_parity = run('./print-dump', '--math', out / 'polygon-vertical-complement-parity.umd').decode().splitlines()[-1]
local_distinct = run('./print-dump', '--math', out / 'polygon-vertical-distinct-components.umd').decode().splitlines()[-1]
local_disconnected = run('./print-dump', '--math', out / 'polygon-vertical-complement-disconnected.umd').decode().splitlines()[-1]
assert local_parity.split(' => ', 1)[0] == local_distinct.split(' => ', 1)[0] == local_disconnected.split(' => ', 1)[0]
assert local_disconnected.split(' => ', 1)[1] == '(not (connectedC (cpxComplement (polygonTraceC X0)))))'
assert '(exists (b0.' in local_distinct
assert '(not (pathJoinedC (b0_0, b0_1)' in local_distinct
assert '(not ((pathComponentC b0_0' in local_distinct
assert 'twoComponentsC' not in local_distinct and 'twoPathComponentsC' not in local_distinct
assert run('./print-dump', '--math', out / 'polygon-opposite-parity-separated.umd').decode().splitlines()[-1] == 'def (challenge X Y) = (((gridPolygonC X0 X1) && ((polygonParityC X0 Y0) = (not (polygonParityC X0 Y1)))) => (not (pathJoinedC Y (cpxComplement (polygonTraceC X0)))))'
assert run('./print-dump', '--math', out / 'open-separated-disconnected.umd').decode().splitlines()[-1] == 'def (challenge X Y) = (((openC X) && (((Y0 ∈ X) && (Y1 ∈ X)) && (not (pathJoinedC (Y0, Y1) X)))) => (not (connectedC X)))'
properties = run('./print-dump', '--math', out / 'open-separated-components.umd').decode().splitlines()[-1]
for point in ['Y0', 'Y1']:
    assert f'(openC (pathComponentC {point} X))' in properties
    assert f'(connectedC (pathComponentC {point} X))' in properties
    assert f'(not ((pathComponentC {point} X) = 0))' in properties
assert '(disjoint (pathComponentC Y0 X) (pathComponentC Y1 X))' in properties
assert '(not ((pathComponentC Y0 X) = (pathComponentC Y1 X)))' in properties

# Global separation has only gridPolygon as premise: witness selection is proved.
global_disconnected = run('./print-dump', '--math', out / 'grid-polygon-complement-disconnected.umd').decode().splitlines()[-1]
assert global_disconnected == 'def (challenge X Y) = ((gridPolygonC X Y) => (not (connectedC (cpxComplement (polygonTraceC X)))))'
global_distinct = run('./print-dump', '--math', out / 'grid-polygon-distinct-components.umd').decode().splitlines()[-1]
assert global_distinct.startswith('def (challenge X Y) = ((gridPolygonC X Y) => (exists (b0.')
assert 'twoComponentsC' not in global_distinct and 'twoPathComponentsC' not in global_distinct
for name in ['finite-sequence-antitone', 'finite-cycle-nonincreasing-constant', 'finite-sequence-minimum']:
    statement = run('./print-dump', '--math', out / (name + '.umd')).decode().splitlines()[-1]
    assert 'function ' not in statement and 'gridPolygonC' not in statement
    assert 'natural ' in statement

# The grid target must demand the entire complement, not just disconnection.
grid_jordan = run('./print-dump', '--math', out / 'grid-polygon-jordan.umd').decode().splitlines()[-1]
assert grid_jordan == 'def (challenge X Y) = ((gridPolygonC X Y) => (exists (b0. twoComponentsC (cpxComplement (polygonTraceC X)) b0)))'
incidence = run('./print-dump', '--math', out / 'polygon-vertex-incidence.umd').decode().splitlines()[-1]
assert 'vertexSimpleWalkC' in incidence and '||' in incidence and 'polygonEdgeC' in incidence
degree = run('./print-dump', '--math', out / 'grid-polygon-vertex-degree-two.umd').decode().splitlines()[-1]
assert '(not (b0 = Y1))' in degree and 'existsAnd' in degree and 'allImpl' in degree
for name in ['south-north','east-west','south-east','east-north','north-west','west-south']:
    line = run('./print-dump', '--math', out / ('grid-vertex-'+name+'-components.umd')).decode().splitlines()[-1]
    assert line.count('polygonOmitsEdgeC')==2 and line.count('pathComponentC')==4, line

# Exterior coverage and the distinguished representative must share a binder.
strong_cover = run('./print-dump', '--math', out / 'framed-grid-exterior-component-cover.umd').decode().splitlines()[-1]
assert '(rectangleExteriorC Y10 Y11)' in strong_cover, strong_cover
assert '⊆ (pathComponentC b0 (cpxComplement (polygonTraceC X1)))' in strong_cover
assert '(pathComponentC b1 (cpxComplement (polygonTraceC X1)))' in strong_cover
for name in ['vertical-edge-cell-classification', 'horizontal-edge-cell-classification']:
    statement = run('./print-dump', '--math', out / (name + '.umd')).decode().splitlines()[-1]
    assert '(gridCellC Y1 Y0)' in statement and '(real X11)' in statement, statement
    assert statement.count('(cellRecordC Y1)') == 2 and '||' in statement, statement
    assert 'closedRectangleC Y10 Y11' in statement, statement
star = run('./print-dump', '--math', out / 'framed-grid-vertex-neighborhood.umd').decode().splitlines()[-1]
assert '(gridVertexC X1 Y)' in star and 'openRectangleC X00 X01' in star
assert star.count('nextCoordinateR') == 4 and 'exists' in star

labels = run('./print-dump', '--math', out / 'framed-grid-common-boundary-pair.umd').decode()
assert 'def (gridPointComponentsC X Y) = image (select (gridCellsC Y0)' in labels
assert 'def (edgeMidpointC X)' in labels and 'realInv' in labels
assert 'def (gridEdgeComponentsC X Y) = gridPointComponentsC (edgeMidpointC X) Y' in labels
contract = labels.splitlines()[-1]
assert '(gridPolygonC X Y0)' in contract and '(polygonTraceC X) ⊆ (openRectangleC Y10 Y11)' in contract
assert 'exists (b0. allImpl (b1. b1 ∈ (succ (walkLength X)))' in contract
assert '(gridEdgeComponentsC (polygonEdgeC X b1)' in contract and '(upair b0_0 b0_1)' in contract

# Row reachability retains both the old cover and the SAME exterior witness.
route = run('./print-dump', '--math', out / 'framed-grid-boundary-or-exterior.umd').decode().splitlines()[-1]
assert route.split(' => ')[0] == strong_cover.split(' => ')[0]
assert '(rectangleExteriorC Y10 Y11) ⊆ (pathComponentC b0 (cpxComplement (polygonTraceC X1)))' in route
assert route.count('(pathComponentC b0 (cpxComplement (polygonTraceC X1)))') == 3
assert '(existsAnd (b2. b2 ∈ (gridCellsC Y0))' in route
assert '(existsAnd (b2. b2 ∈ (succ (walkLength X1)))' in route  # Includes closing edge.
assert '(pathComponentC b1 (cpxComplement (polygonTraceC X1))) ∈ (gridEdgeComponentsC (polygonEdgeC X1 b2)' in route
row = run('./print-dump', '--math', out / 'grid-row-boundary-or-exterior.umd').decode().splitlines()[-1]
assert 'coordinateWalkR Y0 X100' in row and 'gridRowSideC' in row
assert '(pathComponentC Y1 (cpxComplement (polygonTraceC X0)))' in row
assert '(succ (walkLength X0))' in row

# Full reachability keeps the original premise, witness and cell cover, but its
# final universal statement has no exceptional exterior-component alternative.
reach = run('./print-dump', '--math', out / 'framed-grid-boundary-reachability.umd').decode().splitlines()[-1]
assert reach.split(' => ')[0] == strong_cover.split(' => ')[0]
assert '(rectangleExteriorC Y10 Y11) ⊆ (pathComponentC b0 (cpxComplement (polygonTraceC X1)))' in reach
assert '(existsAnd (b2. b2 ∈ (gridCellsC Y0))' in reach
assert '(existsAnd (b1. b1 ∈ (succ (walkLength X1))) (b1. (pathComponentC b0' in reach
last_all = reach.rsplit('(allImpl ', 1)[1]
assert '||' not in last_all and ' = ' not in last_all
assert 'existsAnd (b2. b2 ∈ (succ (walkLength X1)))' in last_all
assert '(pathComponentC b1 (cpxComplement (polygonTraceC X1))) ∈ (gridEdgeComponentsC (polygonEdgeC X1 b2)' in last_all
exterior_label = run('./print-dump', '--math', out / 'framed-grid-exterior-boundary-label.umd').decode().splitlines()[-1]
assert '(rectangleExteriorC Y100 Y101) ⊆ (pathComponentC Y11' in exterior_label
assert '(existsAnd (b0. b0 ∈ (succ (walkLength X1))) (b0. (pathComponentC Y11' in exterior_label
row_hit = run('./print-dump', '--math', out / 'grid-row-boundary-label.umd').decode().splitlines()[-1]
assert 'not (polygonOmitsEdgeC X0 (gridRowSideC (Y0, X11) (walkLength Y0)))' in row_hit
assert '||' not in row_hit and 'Y1' not in row_hit

pair_bound = run('./print-dump', '--math', out / 'component-pair-upper-bound.umd').decode().splitlines()[-1]
assert '(X ⊆ complexes)' in pair_bound
assert 'allImpl (b0. b0 ∈ X)' in pair_bound
assert '(pathComponentC b0 X) ∈ (upair Y0 Y1)' in pair_bound
assert pair_bound.endswith('=> (atMostTwoPathComponentsC X))')
assert 'not' not in pair_bound  # No distinctness/nonemptiness hypothesis for U,V.

# Proper crosscuts: four distinct cyclic attachments and a side of the ORIGINAL
# polygon. In particular endpoint separation by an auxiliary polygon is NOT a
# premise of the target (it remains the missing geometric proof).
crossing = run('./print-dump', '--math', out / 'polygon-crossing-obstruction.umd').decode()
line = crossing.splitlines()[-1]
assert 'def (gridCrosscutC X Y)' in crossing and 'def (walkInteriorC X)' in crossing
assert '(Y1000 ∈ Y1001)' in line and '(Y1001 ∈ Y1010)' in line
assert '(Y1010 ∈ Y1011)' in line and '(Y1011 ∈ (succ (walkLength X)))' in line
for text in ['walkStartC Y110) = (graphApply X Y1000', 'walkEndC Y110) = (graphApply X Y1010',
             'walkStartC Y111) = (graphApply X Y1001', 'walkEndC Y111) = (graphApply X Y1011']:
    assert text in line,line
assert '((walkInteriorC Y110) ∪ (walkInteriorC Y111)) ⊆ (pathComponentC b0 (cpxComplement (polygonTraceC X)))' in line
assert 'not (disjoint (walkTraceC Y110) (walkTraceC Y111))' in line
assert 'pathJoinedC' not in line


# The structural converse must construct its traversal, not hide one in the
# cycle predicate. Degree witnesses are a pair of distinct GEOMETRIC edges.
structural = run('./print-dump', '--math', out / 'grid-edge-cycle-traversal.umd').decode()
cycle = next(line for line in structural.splitlines() if line.startswith('def (gridEdgeCycleC '))
for part in ('finite X', 'not (X = 0)', 'gridEdgeFamilyC X Y',
             'edgeFamilyConnectedC X', 'gridEdgeDegreeTwoC X Y'):
    assert part in cycle, cycle
assert 'exists' not in cycle and 'walk' not in cycle and 'polygon' not in cycle
assert structural.splitlines()[-1] == 'def (challenge X Y) = ((gridEdgeCycleC X Y) => (existsAnd (b0. gridPolygonC b0 Y) (b0. X = (polygonEdgeSetC b0))))'
forward = run('./print-dump', '--math', out / 'polygon-edge-cycle.umd').decode().splitlines()[-1]
assert forward == 'def (challenge X Y) = ((gridPolygonC X Y) => (gridEdgeCycleC (polygonEdgeSetC X) Y))'

access = run('./print-dump', '--math', out / 'jordan-curve-access.umd').decode().splitlines()[-1]
assert '(not (arcJoinedC (Y1, b0) (cpxComplement (curveImage X0))))' in access
assert '(((curveImage b0) ∩ (curveImage X0)) ⊆ (curveImage X1))' in access
assert '(b1_0 <= b1_1)' in access
assert '(not ((graphApply b0 b1_1) ∈ (curveImage X0)))' in access
assert '(b1. not ((graphApply b0 b1_0) ∈ (curveImage X0)))' in access

# Ear extraction may return a single edge. The general theta statement must
# require only nonempty arms, while retaining all geometric premises.
nonempty_theta = run('./print-dump', '--math', out / 'nonempty-three-arcs-grid-separation.umd').decode().splitlines()[-1]
for length in ('(walkLength X0)', '(walkLength X10)', '(walkLength X11)'):
    assert '(not (' + length + ' = 0))' in nonempty_theta
    assert '(1 ∈ ' + length + ')' not in nonempty_theta
assert nonempty_theta.count('vertexSimpleWalkC') == 3
assert nonempty_theta.count('walkEdges') == 3
assert nonempty_theta.count('polygonEdgeSetC') == 3
# First-contact extrema must not assume that the compact contact set is finite.
minimum = run('./print-dump', '--math', out / 'compact-interval-minimum.umd').decode().splitlines()[-1]
assert 'compactC X' in minimum and 'X ⊆ (realInterval Y0 Y1)' in minimum
assert 'not (X = 0)' in minimum and 'leastReal (realSetMinimum X) X' in minimum
assert 'finite' not in minimum

# Cycle cuts retain wraparound and single-edge cases: i may be zero, j may
# be the final stored vertex, and the forward arm only requires i < j.
cuts = run('./print-dump', '--math', out / 'grid-polygon-cut-arms.umd').decode().splitlines()[-1]
premise = cuts.split(' => ', 1)[0]
assert '(Y10 ∈ Y11)' in premise and '(Y11 ∈ (succ (walkLength X)))' in premise
assert '(0 ∈ Y10)' not in premise and '(Y11 ∈ X0)' not in premise
assert '(edgeWalkC (walkEndC X) (walkStartC X))' in cuts
assert ') = (polygonTraceC X))' in cuts and ') = (polygonEdgeSetC X))' in cuts
assert ') = (upair (graphApply X Y10) (graphApply X Y11)))' in cuts
cut_vertices = run('./print-dump', '--math', out / 'grid-polygon-cut-vertices.umd').decode().splitlines()[-1]
assert 'exists (b0.' in cut_vertices and '(not (Y10 = Y11))' in cut_vertices
assert '((walkStartC b0_0) = Y10)' in cut_vertices
assert '((walkStartC b0_1) = Y11)' in cut_vertices
assert '((walkEdgeSetC b0_0) ∪ (walkEdgeSetC b0_1)) = (polygonEdgeSetC X)' in cut_vertices
# The joining endpoints may coincide. The forbidden point need not be a
# polygon vertex, grid vertex, or complex number.
avoid = run('./print-dump', '--math', out / 'grid-polygon-avoiding-vertex.umd').decode().splitlines()[-1]
assert '(not (Y100 = Y11))' in avoid and '(not (Y101 = Y11))' in avoid
assert '(not (Y100 = Y101))' not in avoid
assert 'gridFamilyVertexC Y11 ' not in avoid and 'gridVertexC Y11 ' not in avoid
assert 'Y11 ∈ complexes' not in avoid
assert 'gridAvoidingJoinedC (Y100, Y101) ((polygonEdgeSetC X), (Y0, Y11))' in avoid

# Cut labelling and shortest-bridge minimization observe the actual list's
# derived edge count; an existential walk is not a (count,graph) record.
cut_parity = run('./print-dump', '--math', out / 'polygon-cut-parity.umd').decode()
assert 'select (natSucc (walkLength X))' in cut_parity
assert '(natural (walkLength X)) => ((setParity (polygonCutIndices X Y)) = 0)' in cut_parity
shortest = run('./print-dump', '--math', out / 'grid-component-shortest-bridge.umd').decode().splitlines()[-1]
assert '(b1 ∈ (walkLength b0))' in shortest
assert '(graphApply b0 b1)' in shortest
assert 'b0_0' not in shortest and 'b0_1' not in shortest

# Ear extraction supplies its witness, rather than assuming a crosscut or
# prescribing two-edge arms. Its edge predicate excludes H even in the
# single-extra-edge case, and the geometric contact is an exact equality.
ear = run('./print-dump', '--math', out / 'grid-two-connected-ear.umd').decode().splitlines()[-1]
premise, conclusion = ear.split(' => ', 1)
assert '(gridTwoConnectedC X0 Y)' in premise and '(gridTwoConnectedC X1 Y)' in premise
assert '(X1 ⊆ X0)' in premise and '(not (X0 = X1))' in premise
assert 'exists (b0.' in conclusion and 'vertexSimpleWalkC b0' in conclusion
assert '(not ((walkLength b0) = 0))' in conclusion and '(1 ∈ (walkLength b0))' not in conclusion
assert '((walkTraceC b0) ∩ (bigunion X1)) = (upair (walkStartC b0) (walkEndC b0))' in conclusion
assert '(walkEdgeSetC b0) ⊆ X0' in conclusion
assert 'disjoint (walkEdgeSetC b0) X1' in conclusion
assert '(not ((axisTraceC b1_0 b1_1) ∈ X1))' in conclusion
contact = run('./print-dump', '--math', out / 'grid-walk-first-contact.umd').decode().splitlines()[-1]
assert '(not ((walkStartC X) ∈ (bigunion Y0)))' in contact
assert '((walkEndC X) ∈ (bigunion Y0))' in contact
assert '((walkStartC b0) = (walkStartC X))' in contact
assert '(not ((walkEndC b0) = Y111))' in contact
assert '((walkTraceC b0) ∩ (bigunion Y0)) = (singleton (walkEndC b0))' in contact
first_hit = run('./print-dump', '--math', out / 'walk-first-hit-index.umd').decode().splitlines()[-1]
assert 'b0 ∈ (succ (walkLength X))' in first_hit and 'b1 ∈ b0' in first_hit
assert 'not ((graphApply X b1) ∈ Y)' in first_hit

# Pruning tests the OPEN edge interior, while its theorem preserves all trapped
# points. The statement must not acquire an assumed rerouting/side witness.
pruning = run('./print-dump', '--math', out / 'grid-interior-pruning.umd').decode()
assert 'def (trappedPointsC X) = select (cpxComplement X) (b0. boundedC (pathComponentC b0 (cpxComplement X)))' in pruning
assert 'def (gridInteriorPruneC X Y) = select X (b0. not ((edgeInteriorC (gridEdgeEndpointsC b0 Y1)) ⊆ (trappedPointsC (polygonTraceC Y0))))' in pruning
assert 'def (challenge X Y) = (((gridTwoConnectedC X0 Y) && ((gridPolygonC X1 Y) && ((polygonEdgeSetC X1) ⊆ X0))) => (((gridInteriorPruneC X0 (X1, Y)) ⊆ X0) && (((polygonEdgeSetC X1) ⊆ (gridInteriorPruneC X0 (X1, Y))) && ((gridTwoConnectedC (gridInteriorPruneC X0 (X1, Y)) Y) && ((trappedPointsC (bigunion X0)) ⊆ (trappedPointsC (bigunion (gridInteriorPruneC X0 (X1, Y)))))))))' in pruning

# Surrounding preserves ALL trapped points, with no supplied cycle, selected
# point, extra arm-length condition, or minimality premise.
surrounding = run('./print-dump', '--math', out / 'grid-two-connected-surrounding.umd').decode().splitlines()[-1]
assert surrounding == 'def (challenge X Y) = ((gridTwoConnectedC X Y) => (exists (b0. (gridPolygonC b0 Y) && (((polygonEdgeSetC b0) ⊆ X) && (allImpl (b1. (b1 ∈ (cpxComplement (bigunion X))) && (boundedC (pathComponentC b1 (cpxComplement (bigunion X))))) (b1. (b1 ∈ (cpxComplement (polygonTraceC b0))) && (boundedC (pathComponentC b1 (cpxComplement (polygonTraceC b0))))))))))'
theta = run('./print-dump', '--math', out / 'grid-theta-trapped-cycle.umd').decode().splitlines()[-1]
for length in ('(walkLength X0)', '(walkLength X10)', '(walkLength X11)'):
    assert f'(not ({length} = 0))' in theta
    assert f'(1 ∈ {length})' not in theta
assert '(b0_1 ∈ (trappedPointsC (polygonTraceC b0_0)))' in theta

# Marked-edge surgery assumes component separation, not a crosscut witness.
# Both marked edges may share a vertex; joining includes a zero-edge path so
# that deleting adjacent edges does not discard the isolated component.
marked = run('./print-dump', '--math', out / 'grid-marked-edge-crosscut.umd').decode()
statement = marked.splitlines()[-1]
premise, conclusion = statement.split(' => ', 1)
assert '(not (Y10 = Y11))' in premise
assert 'gridFamilyJoinedC ((walkStartC X1), (walkEndC X1))' in premise
assert '(select (polygonEdgeSetC X0) (b0. not (b0 ∈ (upair Y10 Y11))))' in premise
assert '(disjoint Y10 Y11)' not in premise
assert 'gridCrosscutC' not in premise and 'exists' not in premise
assert '(gridCrosscutC b0_0 (X0, Y0))' in conclusion
assert '((walkEdgeSetC b0_0) ⊆ (walkEdgeSetC X1))' in conclusion
assert '((polygonEdgeSetC X0) = (b0_100 ∪ b0_101))' in conclusion
assert '((polygonEdgeSetC b0_110) = (b0_100 ∪ (walkEdgeSetC b0_0)))' in conclusion
assert '((polygonEdgeSetC b0_111) = (b0_101 ∪ (walkEdgeSetC b0_0)))' in conclusion
assert '(disjoint b0_100 b0_101)' in conclusion
assert '(disjoint b0_100 (walkEdgeSetC b0_0))' in conclusion
assert '(disjoint b0_101 (walkEdgeSetC b0_0))' in conclusion
for edge_id, cycle_id in [('Y10','b0_110'), ('Y11','b0_111'),
                          ('Y11','b0_110'), ('Y10','b0_111')]:
    assert f'(not ({edge_id} ∈ (polygonEdgeSetC {cycle_id})))' in conclusion
reflexive = run('./print-dump', '--math', out / 'grid-family-joined-reflexive.umd').decode().splitlines()[-1]
assert reflexive == 'def (challenge X Y) = ((X ∈ complexes) => (gridFamilyJoinedC (X, X) Y))'

# The chain contract includes the one-family base case and closed-support
# separation, without assuming a cycle, crosscut, or a decreasing replacement.
chain = run('./print-dump', '--math', out / 'grid-chain-nontrapping.umd').decode().splitlines()[-1]
premise, conclusion = chain.rsplit(' => ', 1)
assert '(natural X0)' in premise
assert '((X0 = 0) =>' in premise
assert '(b0_0 ∈ (succ X0))' in premise and '(b0_1 ∈ (succ X0))' in premise
assert '((natSucc b0_0) ∈ b0_1)' in premise
assert 'disjoint (bigunion (graphApply X1 b0_0)) (bigunion (graphApply X1 b0_1))' in premise
assert '((graphApply X1 b0) ∩ (graphApply X1 (natSucc b0)))' in premise
assert 'exists' not in premise and 'gridCrosscut' not in premise and 'gridTrapping' not in premise
assert '(iunion (succ X0) (b0. graphApply X1 b0))' in conclusion
assert 'not (boundedC' in conclusion
minimum = run('./print-dump', '--math', out / 'grid-trapping-cycle-minimum.umd').decode().splitlines()[-1]
assert '(exists (b0.' in minimum
assert 'gridTrappingCycleC b0 (X, (Y0, Y10))' in minimum
assert '(card (select (polygonEdgeSetC b1) (b2. not (b2 ∈ Y11))))' in minimum
assert '(card (select (polygonEdgeSetC b0) (b2. not (b2 ∈ Y11))))' in minimum
replacement = run('./print-dump', '--math', out / 'grid-cycle-bridge-decrease.umd').decode().splitlines()[-1]
assert '(not (Y100 ∈ Y110))' in replacement and '(not (Y101 ∈ Y110))' in replacement
assert '(Y111 ∈ (trappedPointsC (polygonTraceC X0)))' in replacement
assert '(Y111 ∈ (trappedPointsC (polygonTraceC b0)))' in replacement
assert '(card (select (polygonEdgeSetC b0) (b1. not (b1 ∈ Y110))))' in replacement
assert '(card (select (polygonEdgeSetC X0) (b1. not (b1 ∈ Y110))))' in replacement

# The thick-block consumer chooses its own brackets. Its only premise is the
# ordinary sample/mesh admissibility; coverage is of the filling, while overlap
# is an actual common edge of the two families.
sample = run('./print-dump', '--math', out / 'sample-grid-block.umd').decode()
assert 'def (sampleGridAdmissibleC X Y) = ((real Y1) && ((0 < Y1) && (X ∈ (closedRectangleC Y00 Y01))))' in sample
assert sample.splitlines()[-1].startswith('def (challenge X Y) = ((sampleGridAdmissibleC X Y) => ')
assert '((cpxBall X Y1) ⊆ (sampleGridFilledC X Y))' in sample.splitlines()[-1]
assert '(allImpl (b0. b0 ∈ (bigunion (sampleGridBlockC X Y))) (b0. (cpxMaxDist b0 X) <= (Y1 + Y1)))' in sample.splitlines()[-1]
overlap = run('./print-dump', '--math', out / 'sample-grid-overlap.umd').decode().splitlines()[-1]
assert '((cpxMaxDist X0 X1) < Y1)' in overlap
assert '(not (((sampleGridBlockC X0 Y) ∩ (sampleGridBlockC X1 Y)) = 0))' in overlap
assert 'exists' not in overlap and 'sampleGridFilled' not in overlap

# Neighborhood existence assumes only the arc and the two exterior points.
# Coverage excludes the exterior; it does not put the curve in edge support.
neighborhood = run('./print-dump', '--math', out / 'arc-neighborhood-chain.umd').decode()
assert neighborhood.splitlines()[-1] == ('def (challenge X Y) = (((arcC X) && '
    '((Y0 ∈ (cpxComplement (curveImage X))) && (Y1 ∈ (cpxComplement (curveImage X))))) '
    '=> (exists (b0. arcNeighborhoodChainC ((curveImage X), Y) b0)))')
contract = next(line for line in neighborhood.splitlines()
                if line.startswith('def (arcNeighborhoodChainC '))
assert '(natural Y00)' in contract
assert 'gridTwoConnectedC (graphApply Y01 b0) Y1' in contract
assert 'disjoint (bigunion (graphApply Y01 b0_0)) (bigunion (graphApply Y01 b0_1))' in contract
assert '(b0_1 ∈ (upair X10 X11))' in contract
assert '(allImpl (b0. b0 ∈ X0) (b0. existsAnd' in contract
assert '(b1. not ((b0 ∈ (cpxComplement (bigunion (graphApply Y01 b1))))' in contract

# The local fan consumes arbitrary labelled contacts, not pre-ordered ones.
fan = run('./print-dump', '--math', out / 'square-three-arm-fan.umd').decode()
statement = fan.splitlines()[-1]
assert 'existsAnd (b0. squareFanC X b0)' in statement
assert 'annulusConnectorC X b0_0) 1) = Y0' in statement
assert 'annulusConnectorC X b0_10) 1) = Y10' in statement
assert 'annulusConnectorC X b0_11) 1) = Y11' in statement
assert statement.count(' ∈ (squareBoundaryC X0 X1)') == 3
assert '(Y0 < Y10)' not in statement and '(Y10 < Y11)' not in statement
arm = next(line for line in fan.splitlines() if line.startswith('def (squareFanArmC '))
assert 'axisTraceC X0 (graphApply (squareSpokeC X Y0) 1)' in arm
assert 'arcC (annulusConnectorC X Y)' in arm
assert '(b0 ∈ (closedSquareC X0 X1))' in arm
assert '(b0 ∈ (squareBoundaryC X0 X1)) => (b0 = (graphApply (annulusConnectorC X Y) 1))' in arm
separation = next(line for line in fan.splitlines() if line.startswith('def (squareFanSeparatedC '))
assert 'squareFanTraceC X Y0' in separation and 'squareFanTraceC X Y1' in separation
assert separation.endswith('(b0. b0 = X0)')

# The straight-ended network has one simultaneous witness and all finite
# incidence obligations; no extra separation premise is assumed.
network = run('./print-dump', '--math', out / 'k33-straight-ended-network.umd').decode()
assert network.splitlines()[-1] == ('def (challenge X Y) = ((k33EmbeddingC X Y) => '
    '(exists (b0. k33StraightNetworkC X (Y, b0))))')
contract = next(line for line in network.splitlines()
                if line.startswith('def (k33StraightNetworkC '))
assert contract.count('(compactC ') == 9
assert contract.count('(connectedC ') == 9
assert contract.count('(rectilinearWalkC ') == 18
assert contract.count('(disjoint ') == 315
assert 'k33FanAssignmentC X Y' in contract
assert '(function (k33NetworkMiddlesC X Y))' in contract
assert 'functionGraph' in network and 'edgeWalk' in contract

# Corridors retain the whole network, use one common positive radius, and
# exclude only other edges' spokes (own endpoint contacts remain allowed).
corridors = run('./print-dump', '--math', out / 'k33-disjoint-corridors.umd').decode()
assert corridors.splitlines()[-1] == ('def (challenge X Y) = ((k33EmbeddingC X Y) => '
    '(exists (b0. k33CorridorsC X ((Y, b0_0), b0_1))))')
contract = next(line for line in corridors.splitlines()
                if line.startswith('def (k33CorridorsC '))
assert 'k33StraightNetworkC X Y0' in contract
assert '((real Y1) && (0 < Y1))' in contract
assert '(function (k33CorridorFamilyC X Y))' in contract
assert contract.count('(openC ') == 9
assert contract.count('(disjoint ') == 180
assert 'metricTubeC' in contract
finite = run('./print-dump', '--math', out / 'finite-compact-corridors.umd').decode().splitlines()[-1]
assert '(finite X)' in finite and 'b0. compactDisjointPairC b0' in finite
assert 'metricCorridorPairC b1 b0' in finite
assert 'not (X = 0)' not in finite

# Last-contact tails keep original parameters and exact private contacts.
tails = run('./print-dump', '--math', out / 'access-private-terminal-tails.umd').decode()
assert 'def (lastContactArc X Y) = subarcC X ((lastContactParameter X Y), 1)' in tails
assert '((lastContactParameter X Y) < 1)' in tails
assert '(((curveImage (lastContactArc X Y)) ∩ Y) = (singleton (graphApply X (lastContactParameter X Y))))' in tails
assert 'def (privateTerminalTailC X Y) = ((terminalContactC X0 X1) && ((graphApply X0 (lastContactParameter X0 X1)) ∈ (cpxComplement Y)))' in tails
record = next(line for line in tails.splitlines()
              if line.startswith('def (accessPrivateTerminalTailsC '))
assert record.count('(privateTerminalTailC ') == 9
assert 'def (challenge X Y) = ((threeComponentAccessC X Y) => (accessPrivateTerminalTailsC X Y))' in tails

# The access splitting consumer is exactly the existing six-star contract.
split = run('./print-dump', '--math', out / 'private-access-split.umd').decode()
assert '(privateTerminalTailC X Y)' in split
assert '(privateAccessSplitC (X0, b0) (X1, Y))' in split
assert '(disjoint (curveImage ' in split
six = run('./print-dump', '--math', out / 'three-component-six-stars.umd').decode()
assert 'def (challenge X Y) = ((threeComponentAccessC X Y) => (exists (b0. sixArcStarsC b0_0 b0_1)))' in six

# The continuous upper bound retains only the simple closed curve premise.
upper = run('./print-dump', '--math', out / 'jordan-at-most-two-components.umd').decode()
assert 'def (challenge X Y) = ((simpleClosedCurve X) => (atMostTwoPathComponentsC (cpxComplement (curveImage X))))' in upper
