#!/usr/bin/env python3
"""Untrusted reuse census for grouping predecessor-goodness premises.

Counts exact balanced subtrees and unordered co-occurring predecessor pairs.
This is a cost investigation, not a mathematical certificate or a proof bound.
"""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path


def analyze(path):
    ordered, groups, unordered, candidates = (Counter() for _ in range(4))
    derivations = []
    seen = set()
    with path.open() as stream:
        magic, width, count = stream.readline().split()
        if magic != 'UMFLIP1':
            raise ValueError('expected UMFLIP1 witness')
        for _ in range(int(count)):
            word, rank, target, delta, segments, moves = stream.readline().split()
            predecessors = []
            for _ in range(int(moves)):
                mask, palette, predecessor = stream.readline().split()
                if predecessor not in seen:
                    raise ValueError('predecessor must occur earlier')
                predecessors.append(predecessor)
            seen.add(word)
            if not predecessors:
                continue
            leaves = [None, *predecessors]  # Count predicate is the first leaf.

            def visit(lo, hi):
                if hi - lo < 2:
                    return
                mid = (lo + hi) // 2
                visit(lo, mid)
                visit(mid, hi)
                if lo:
                    group = tuple(leaves[lo:hi])
                    groups[group] += 1
                    if len(group) == 2:
                        ordered[group] += 1
                        unordered[tuple(sorted(group))] += 1

            visit(0, len(leaves))
            distinct = set(predecessors)
            derivations.append(distinct)
            candidates.update(combinations(sorted(distinct), 2))
        if stream.read().strip():
            raise ValueError('unexpected trailing witness data')

    # Optimistic alternative: regroup disjoint pairs in each rule by total
    # co-occurrence. This does NOT pay for Boolean reassociation or permutation.
    selected = Counter()
    for predecessors in derivations:
        left = set(predecessors)
        while len(left) > 1:
            uses, a, b = max((candidates[a, b], a, b)
                             for a, b in combinations(sorted(left), 2))
            if uses < 4:
                break
            selected[a, b] += 1
            left.difference_update((a, b))

    def summary(counts):
        return dict(uses=sum(counts.values()), distinct=len(counts),
                    repeated_uses=sum(v - 1 for v in counts.values()),
                    maximum=max(counts.values(), default=0))

    return dict(scope='Untrusted premise-reuse census; no kernel proof or universal optimization bound',
                boundaries=int(count), width=int(width), derived=len(derivations),
                balanced_subgroups=summary(groups), ordered_pairs=summary(ordered),
                unordered_pairs=summary(unordered), all_cooccurring_pairs=summary(candidates),
                candidates_used_over_three_times=sum(v > 3 for v in candidates.values()),
                greedy_groups_used_at_least_four_times=sum(v >= 4 for v in selected.values()),
                greedy_uses_of_these_groups=sum(v for v in selected.values() if v >= 4))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('witness', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = json.dumps(analyze(args.witness), indent=2) + '\n'
    if args.output:
        args.output.write_text(result)
    else:
        print(result, end='')
