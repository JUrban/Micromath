#!/usr/bin/env python3
"""Independent vertex-region oracle for the costed matching closure.

Unlike the C++ extractor, this enumerates subsets of regions and explicitly
recolors vertex words. It also checks the region/component interface on small
triangulated exterior disks. No kernel proof is claimed.
"""
import csv
from collections import deque
import copy
import functools
import importlib.util
import itertools
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'build/four-color'
INF = 60000


def canonical(word):
    names = {}
    return tuple(names.setdefault(c, len(names)) for c in word)


def boundaries(n):
    def go(word):
        if len(word) == n:
            if word[-1] != word[0]:
                yield word
            return
        for c in range(min(4, max(word) + 2)):
            if c != word[-1]:
                yield from go(word + (c,))
    return list(go((0,)))


@functools.lru_cache(None)
def matchings(positions):
    if not positions:
        return ((),)
    return tuple(((positions[0], positions[i]),) + left + right
                 for i in range(1, len(positions), 2)
                 for left in matchings(positions[1:i])
                 for right in matchings(positions[i + 1:]))


def regions(word, delta):
    n = len(word)
    active = tuple(i for i in range(n)
                   if word[i] ^ word[(i + 1) % n] != delta)
    for matching in matchings(active):
        groups = {}
        for v in range(n):
            signature = tuple(a < v <= b for a, b in matching)
            groups.setdefault(signature, set()).add(v)
        result = list(groups.values())
        assert len(result) == len(matching) + 1
        for group in result:
            representative = word[min(group)]
            assert all(word[v] in (representative, representative ^ delta)
                       for v in group)
        yield result


def transitions(words):
    result = {}
    for word in words:
        directions = []
        for delta in (1, 2, 3):
            cases = []
            for groups in regions(word, delta):
                outcomes = {}
                for chosen in itertools.product((False, True), repeat=len(groups)):
                    cost = sum(chosen)
                    after = list(word)
                    for group, selected in zip(groups, chosen):
                        if selected:
                            for v in group:
                                after[v] ^= delta
                    target = canonical(after)
                    if target != word:
                        outcomes[target] = min(outcomes.get(target, INF), cost)
                cases.append(outcomes)
            directions.append(cases)
        result[word] = directions
    return result


def solve(words, seeds, moves, component=False):
    costs = {w: 0 if w in seeds else INF for w in words}
    while True:
        next_costs = costs.copy()
        for word in words:
            if word in seeds:
                continue
            best = min(max(min((costs[t] + (k if component else 1)
                                for t, k in case.items()), default=INF)
                           for case in direction)
                       for direction in moves[word])
            next_costs[word] = min(costs[word], best)
        if next_costs == costs:
            return costs
        costs = next_costs


def solve_single(words, seeds, moves):
    # Deliberately slow independent oracle: vertex-subset recoloring determines
    # dirty sources; no ternary trace arithmetic or Gray-code updates are used.
    n = len(words[0])
    result = {w: (0, 0, 0, 0, 0) for w in seeds}
    work = [deque() for _ in range(n // 2 + 1)]
    queued = set()
    for w in words:
        if w in seeds:
            continue
        for d in (1, 2, 3):
            k = sum(w[i] ^ w[(i+1) % n] != d for i in range(n)) // 2
            if k and (k, w) not in queued:
                queued.add((k, w)); work[k].append(w)
    sequence = cap = 0
    while queued:
        k = next(k for k in range(1, len(work)) if work[k])
        w = work[k].popleft(); queued.remove((k, w))
        if w in result:
            continue
        options = []
        for d, cases in enumerate(moves[w], 1):
            arity = sum(w[i] ^ w[(i+1) % n] != d for i in range(n)) // 2
            if arity != k:
                continue
            depth = max(min((result[t][1] + 1 for t in case if t in result),
                            default=INF) for case in cases)
            if depth < INF:
                options.append((depth, d))
        if not options:
            continue
        depth, d = min(options); sequence += 1; cap = max(cap, k)
        result[w] = sequence, depth, k, d, cap
        dirty = set()
        for delta in (1, 2, 3):
            arity = sum(w[i] ^ w[(i+1) % n] != delta for i in range(n)) // 2
            for mask in range(1 << n):
                raw = tuple(c ^ delta if mask >> i & 1 else c for i, c in enumerate(w))
                if any(raw[i] == raw[(i+1) % n] for i in range(n)):
                    continue
                source = canonical(raw)
                if source not in result and (arity, source) not in queued:
                    dirty.add((arity, source))
        for arity, source in sorted(dirty):
            assert arity
            queued.add((arity, source)); work[arity].append(source)
    return result


def solve_segments(words, seeds, moves, single=False):
    if single:
        return solve_single(words, seeds, moves)
    # Independent vertex-subset oracle: saturate the smallest available
    # branching arity, regardless of the resulting dependency depth.
    result = {w: (0, 0, 0, 0, 0) for w in seeds}
    cap = 0
    batch = 0
    while True:
        pending = {}
        for k in range(1, len(words[0]) // 2 + 1):
            for w in words:
                if w in result:
                    continue
                options = []
                for d, cases in enumerate(moves[w], 1):
                    arity = sum(w[i] ^ w[(i + 1) % len(w)] != d
                                for i in range(len(w))) // 2
                    if arity != k:
                        continue
                    depth = max(min((result[t][1] + 1 for t in case if t in result),
                                    default=INF) for case in cases)
                    if depth < INF:
                        options.append((depth, d))
                if options:
                    depth, d = min(options)
                    pending[w] = (batch + 1, depth, k, d, max(cap, k))
            if pending:
                break
        if not pending:
            return result
        batch += 1
        cap = max(cap, k)
        result.update(pending)


def expected_cover(word, delta, predecessors):
    coverage = {}
    for case_id, (groups, target) in enumerate(zip(regions(word, delta), predecessors)):
        for bits in itertools.product((False, True), repeat=len(groups)):
            changed = {v for group, bit in zip(groups, bits) if bit for v in group}
            after = tuple(c ^ delta if v in changed else c for v, c in enumerate(word))
            if canonical(after) != target:
                continue
            mask = sum(1 << v for v in range(len(word))
                       if (v in changed) != ((v + 1) % len(word) in changed))
            assert mask
            coverage.setdefault(mask, set()).add(case_id)
    uncovered = set(range(len(predecessors)))
    selected = []
    while uncovered:
        mask = min(coverage, key=lambda m: (-len(coverage[m] & uncovered), m))
        assert coverage[mask] & uncovered
        selected.append(mask)
        uncovered -= coverage[mask]
    for mask in reversed(selected.copy()):
        if len(set().union(*(coverage[m] for m in selected if m != mask))) == len(predecessors):
            selected.remove(mask)
    return len(selected)


def check_case_report(prefix, rows, moves, covers=False):
    costs = {tuple(map(int, r['boundary'])): int(r['guaranteed_swaps']) for r in rows}
    ranks = {tuple(map(int, r['boundary'])): int(r['rank']) for r in rows}
    deps = {}
    arities = {}
    cover_histogram = {}
    for r in rows:
        w = tuple(map(int, r['boundary']))
        if costs[w] <= 0:
            continue
        choices = []
        for d, cases in enumerate(moves[w], 1):
            if 'direction' in r and d != int(r['direction']):
                continue
            predecessors = []
            for case in cases:
                options = [t for t in case if 0 <= ranks[t] < ranks[w]
                           and 0 <= costs[t] < costs[w]]
                if not options:
                    break
                predecessors.append(min(options, key=lambda t: (costs[t], t)))
            else:
                k = sum(w[i] ^ w[(i + 1) % len(w)] != d for i in range(len(w))) // 2
                choices.append((k, d, predecessors))
        k, d, deps[w] = min(choices)
        arities[w] = k
        if covers:
            n = expected_cover(w, d, deps[w])
            h = cover_histogram.setdefault(str(k), {})
            h[str(n)] = h.get(str(n), 0) + 1
    report = json.loads(prefix.with_suffix('.cases.json').read_text())
    # With every boundary requested, the shared closure contains every derived
    # word. Verify both case counts and deduplication of identical predecessors.
    expected_cases = sum(len(v) for v in deps.values())
    for key in ('all_prepared', 'all_targets_shared'):
        actual = report[key]
        assert actual['derived_nodes'] == len(deps)
        assert actual['matching_cases'] == expected_cases
        assert actual['extra_branches'] == expected_cases - len(deps)
        assert actual['distinct_predecessor_edges'] == sum(len(set(v)) for v in deps.values())
        if covers:
            assert actual['cover_histogram_by_segments'] == cover_histogram
            assert actual['cover_choices'] == sum(int(n) * count for h in cover_histogram.values() for n, count in h.items())


def component_partition(word, edges, delta):
    unseen = set(range(len(word)))
    groups = set()
    while unseen:
        start = min(unseen)
        allowed = (word[start], word[start] ^ delta)
        reached = {start}
        todo = [start]
        for v in todo:
            for a, b in edges:
                u = b if a == v else a if b == v else None
                if u is not None and word[u] in allowed and u not in reached:
                    reached.add(u)
                    todo.append(u)
        unseen -= reached
        groups.add(frozenset(reached))
    return groups


def check_regions():
    # Several different actual exterior graphs, all fans triangulating a disk.
    for n in range(4, 8):
        for root in range(n):
            edges = {(i, (i + 1) % n) for i in range(n)}
            edges |= {(root, i) for i in range(n) if i != root}
            for word in boundaries(n):
                if any(word[a] == word[b] for a, b in edges):
                    continue
                for delta in (1, 2, 3):
                    actual = component_partition(word, edges, delta)
                    assert any({frozenset(g) for g in groups} == actual
                               for groups in regions(word, delta))


check_regions()
with tempfile.TemporaryDirectory(prefix='swap-cost-test-', dir=BASE) as temp:
    directory = Path(temp)
    examples = [('wheel4', 4, {w for w in boundaries(4) if max(w) < 3})]
    examples.append(('synthetic8', 8, {w for w in boundaries(8)
                     if sum((i + 1) * c for i, c in enumerate(w)) % 11 == 0}))
    for name in ('cf001', 'cf002'):
        config = (ROOT / f'prover/four-color/data/{name}.config').read_text().split()
        program = config[3 + int(config[2]):-1]
        n = 2 + program.count('Y')
        prefix = directory / name
        subprocess.run([BASE / 'bulk', '--initial', '--dump', prefix],
                       input=name + ' ' + ' '.join(program) + '\n',
                       text=True, capture_output=True, check=True)
        seeds = set()
        for code in map(int, prefix.with_suffix('.initial').read_text().split()):
            word = [0]
            for i in range(n - 1):
                word.append(word[-1] ^ ((code >> (2 * i)) & 3))
            seeds.add(canonical(word))
        examples.append((name, n, seeds))
    for name, n, seeds in examples:
        words = boundaries(n)
        moves = transitions(words)
        ranks = solve(words, seeds, moves)
        resolved = [w for w in words if ranks[w] < INF]
        rank_file = directory / 'ranks'
        target_file = directory / 'targets'
        rank_file.write_text(''.join(f'{ranks[w]} ' + ''.join(map(str, w)) + '\n'
                                    for w in resolved))
        target_file.write_text(''.join(''.join(map(str, w)) + '\n' for w in resolved))
        for mode in ('family', 'components'):
            expected = solve(words, seeds, moves, mode == 'components')
            prefix = directory / f'{name}-{mode}'
            subprocess.run([BASE / 'swap-cost', rank_file, target_file, prefix,
                            '15', '100', mode], capture_output=True, text=True, check=True)
            report = json.loads(prefix.with_suffix('.json').read_text())
            assert report['stable'] and not report['timed_out']
            rows = list(csv.DictReader(prefix.with_suffix('.tsv').open(), delimiter='\t'))
            assert len(rows) == len(resolved)
            for row in rows:
                word = tuple(map(int, row['boundary']))
                assert int(row['guaranteed_swaps']) == expected[word], (name, mode, row)
        # Fresh breadth-first search over the WHOLE boundary universe. Its only
        # mathematical inputs are the direct-extension seeds; no ranks supplied.
        seed_file = directory / 'seeds'
        target_file.write_text(''.join(''.join(map(str, w)) + '\n' for w in words))
        tables = []
        for reverse in (False, True):
            seed_file.write_text(''.join(''.join(map(str, w)) + '\n'
                                        for w in sorted(seeds, reverse=reverse)))
            prefix = directory / f'{name}-layered-{reverse}'
            subprocess.run([BASE / 'swap-cost', '--layers', seed_file, target_file,
                            prefix, '15'], capture_output=True, text=True, check=True)
            report = json.loads(prefix.with_suffix('.json').read_text())
            assert not report['timed_out'] and report['states'] == len(words)
            assert report['resolved'] == len(resolved)
            assert report['unresolved_targets'] == len(words) - len(resolved)
            assert report['complete'] == (len(words) == len(resolved))
            assert report['complete'] or report['fixed_point']
            rows = list(csv.DictReader(prefix.with_suffix('.tsv').open(), delimiter='\t'))
            assert len(rows) == len(words)
            for row in rows:
                word = tuple(map(int, row['boundary']))
                expected = -1 if ranks[word] == INF else ranks[word]
                assert int(row['guaranteed_swaps']) == expected, (name, row, expected)
            check_case_report(prefix, rows, moves)
            tables.append(prefix.with_suffix('.tsv').read_bytes())
        assert tables[0] == tables[1], 'seed order changes layered costs'
        for single in (False, True):
            expected = solve_segments(words, seeds, moves, single=single)
            prefix = directory / f'{name}-segments-{single}'
            subprocess.run([BASE / 'swap-cost', '--segments-single' if single else '--segments', seed_file, target_file,
                            prefix, '15'], capture_output=True, text=True, check=True)
            rows = list(csv.DictReader(prefix.with_suffix('.tsv').open(), delimiter='\t'))
            for row in rows:
                word = tuple(map(int, row['boundary']))
                actual = tuple(int(row[k]) for k in ('rank', 'guaranteed_swaps', 'segments', 'direction', 'maximum_segments'))
                assert actual == expected.get(word, (-1, -1, 0, 0, 0)), (name, word, actual, expected.get(word))
            check_case_report(prefix, rows, moves)
            subprocess.run([BASE / 'swap-cost', '--case-report', prefix.with_suffix('.tsv'), prefix],
                           capture_output=True, text=True, check=True)
            check_case_report(prefix, rows, moves, covers=True)
    assert ranks  # All examples completed.
# The four-neighbor example really needs different predecessors for the two
# complementary-color connectivity cases. Extract and audit its complete cover.
spec = importlib.util.spec_from_file_location('samples', ROOT / 'prover/four-color/experiment/sample-derivations.py')
samples = importlib.util.module_from_spec(spec)
spec.loader.exec_module(samples)
wheel_costs = {''.join(map(str, w)): int(max(w) == 3) for w in boundaries(4)}
witness = samples.cover(samples.inspect('0123', 2, wheel_costs))
assert witness['cost'] == 1 and len(witness['cases']) == len(witness['moves']) == 2
samples.verify(witness, wheel_costs)
for mutation in ('missing_case', 'partial_chord', 'wrong_cost'):
    bad = copy.deepcopy(witness)
    if mutation == 'missing_case':
        bad['cases'].pop()
    elif mutation == 'partial_chord':
        bad['moves'][bad['cases'][0]['move']]['edges'] = (0,)
    else:
        bad['moves'][bad['cases'][0]['move']]['cost'] = 1
    try:
        samples.verify(bad, wheel_costs)
    except AssertionError:
        pass
    else:
        raise AssertionError('accepted corrupt matching cover: ' + mutation)
print('Costed, layered and segments-first closures plus shared case counts match independent vertex recoloring oracle; unreachable states, seed-order invariance, exterior regions and extracted matching-cover rejection checks pass.')
