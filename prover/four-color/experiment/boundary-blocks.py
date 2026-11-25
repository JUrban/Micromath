"""Minimize offline boundary blocks against ALL surviving boundary colorings.

This is finite theory data processing, not a Micromath proof. A cube may combine
different previously justified repairs. No contraction constraints enter its
validity test; they are used only to choose which valid cubes to emit.
"""
import itertools
import time
from collections import Counter


def palette_closure(words):
    return sorted({tuple(p[c] for c in word)
                   for word in words for p in itertools.permutations(range(4))})


def index_words(words, width):
    """Position/color -> packed membership bitmap (bit operations run in C)."""
    storage=[[bytearray((len(words)+7)//8) for _ in range(4)] for _ in range(width)]
    for ident,word in enumerate(words):
        assert len(word)==width and all(0<=c<4 for c in word)
        for i,c in enumerate(word):storage[i][c][ident//8]|=1<<(ident%8)
    return [[int.from_bytes(bits,'little') for bits in row] for row in storage]


def matching(index, universe, cube):
    for position,color in cube:
        universe &= index[position][color]
        if not universe:break
    return universe


def audit_sets(survivors, targets, cubes):
    """Separate explicit-set audit of validity, irredundancy, and coverage.

    Uses set intersections rather than the producer's packed bit operations.
    Only validity is needed for soundness; irredundancy checks the minimizer.
    """
    start=time.perf_counter();width=len(targets[0]);bad=[[set() for _ in range(4)] for _ in range(width)]
    for ident,word in enumerate(survivors):
        for i,c in enumerate(word):bad[i][c].add(ident)
    good=[[set() for _ in range(4)] for _ in range(width)]
    for ident,word in enumerate(targets):
        for i,c in enumerate(word):good[i][c].add(ident)
    def intersect(index, size, cube):
        lists=sorted((index[i][c] for i,c in cube),key=len)
        if not lists:return set(range(size))
        out=lists[0].copy()
        for other in lists[1:]:
            out.intersection_update(other)
            if not out:break
        return out
    covered=set()
    for cube in cubes:
        assert len({i for i,_ in cube})==len(cube)
        assert all(0<=i<width and 0<=c<4 for i,c in cube)
        # Prefix/suffix intersections check every possible literal deletion
        # without copying a large color class once for each deletion. This is
        # still an explicit-set audit, independent of the producer's bitmaps.
        parts=[bad[i][c] for i,c in cube];prefix=[None]
        for part in parts:prefix.append(part if prefix[-1] is None else prefix[-1]&part)
        suffix=[None]*(len(cube)+1)
        for k in range(len(cube)-1,-1,-1):suffix[k]=parts[k] if suffix[k+1] is None else parts[k]&suffix[k+1]
        assert not (survivors if prefix[-1] is None else prefix[-1]),'block excludes a surviving coloring'
        for k in range(len(cube)):
            left,right=prefix[k],suffix[k+1]
            if left is None:witness=bool(survivors if right is None else right)
            elif right is None:witness=bool(left)
            else:witness=not left.isdisjoint(right)
            assert witness,'redundant color condition'
        covered.update(intersect(good,len(targets),cube))
    assert len(covered)==len(targets),'uncovered contraction coloring'
    return {'blocks':len(cubes),'covered_targets':len(covered),
            'seconds':time.perf_counter()-start,'method':'explicit prefix/suffix set intersections'}


def audit(survivors, targets, cubes):
    """Independent bit-parallel violation-count audit.

    Index construction deliberately differs from index_words: binary strings
    give reversed row numbering. The validator counts zero/at-most-one failed
    conditions, rather than repeating the producer's deletion queries.
    audit_sets remains an independent explicit-set regression oracle.
    """
    start=time.perf_counter();width=len(targets[0])
    def columns(words):
        result=[]
        for i in range(width):
            col=[word[i] for word in words]
            result.append([int(''.join('1' if c==wanted else '0' for c in col) or '0',2)
                           for wanted in range(4)])
        return result
    bad=columns(survivors);good=columns(targets)
    all_bad=(1<<len(survivors))-1;all_good=(1<<len(targets))-1;covered=0
    for cube in cubes:
        assert len({i for i,_ in cube})==len(cube)
        assert all(0<=i<width and 0<=c<4 for i,c in cube)
        zero=one=all_bad
        for i,c in cube:
            # At most one failure: either the new condition holds and the old
            # count was <=1, or there were previously zero failures.
            one=(one&bad[i][c])|zero
            zero&=bad[i][c]
        assert not zero,'block excludes a surviving coloring'
        # With zero failures excluded, these rows have exactly one failure.
        # A row failing literal k witnesses why that literal cannot be removed.
        for i,c in cube:assert one&(all_bad^bad[i][c]),'redundant color condition'
        part=all_good
        for i,c in cube:part&=good[i][c]
        covered|=part
    assert covered==all_good,'uncovered contraction coloring'
    return {'blocks':len(cubes),'covered_targets':covered.bit_count(),
            'seconds':time.perf_counter()-start,'method':'independent bit-parallel violation counts'}


def minimize(remaining, targets, prepared=None):
    start=time.perf_counter();targets=sorted(set(targets));assert targets
    width=len(targets[0]);survivors=palette_closure(remaining)
    bad=index_words(survivors,width);good=index_words(targets,width)
    all_bad=(1<<len(survivors))-1;uncovered=(1<<len(targets))-1
    cubes=[];trials=0
    while uncovered:
        ident=(uncovered&-uncovered).bit_length()-1
        cube=list(enumerate(targets[ident]))
        assert not matching(bad,all_bad,cube),'uncertified source coloring'
        # Once deletion fails, later deletions only enlarge the matching set,
        # so the retained literal cannot become redundant during this pass.
        for position in range(width):
            shorter=[literal for literal in cube if literal[0]!=position];trials+=1
            if not matching(bad,all_bad,shorter):cube=shorter
        cubes.append(cube)
        covered=matching(good,(1<<len(targets))-1,cube)
        assert covered>>ident&1
        uncovered &= ~covered
    report={'seconds':time.perf_counter()-start,'survivor_colorings':len(survivors),
            'target_colorings':len(targets),'blocks':len(cubes),'deletion_trials':trials,
            'literal_count':sum(map(len,cubes)),
            'widths':dict(sorted(Counter(map(len,cubes)).items()))}
    if prepared is not None:prepared(report)
    report['audit']=audit(survivors,targets,cubes)
    return cubes,report
