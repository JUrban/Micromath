#!/usr/bin/env python3
"""Extract small, complete matching-coverage derivations from measured layers.

Each exterior-matching case uses a cheapest resolved successor. Equal moves are
shared, and a deterministic greedy cover avoids printing every matching. This
is a host-checked witness extraction, not a Micromath proof.
"""
import argparse
import csv
import functools
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
BASE = ROOT / 'build/four-color'


def canonical(word):
    names = {}
    return ''.join(str(names.setdefault(c, len(names))) for c in word)


@functools.lru_cache(None)
def matchings(positions):
    if not positions:
        return ((),)
    return tuple(((positions[0], positions[i]),) + left + right
                 for i in range(1, len(positions), 2)
                 for left in matchings(positions[1:i])
                 for right in matchings(positions[i+1:]))


def alternatives(word, delta, matching):
    values = tuple(map(int, word))
    n = len(word)
    for selection in range(1, 1 << len(matching)):
        changed_edges = set()
        changed_vertices = set()
        for i, (a, b) in enumerate(matching):
            if selection >> i & 1:
                changed_edges.update((a, b))
                changed_vertices.symmetric_difference_update(range(a + 1, b + 1))
        raw = ''.join(str(c ^ delta if i in changed_vertices else c)
                      for i, c in enumerate(values))
        assert all(raw[i] != raw[(i+1) % n] for i in range(n))
        yield (tuple(sorted(changed_edges)), tuple(sorted(changed_vertices)),
               raw, canonical(raw))


def inspect(word, delta, costs):
    n = len(word)
    active = tuple(i for i in range(n)
                   if int(word[i]) ^ int(word[(i+1) % n]) != delta)
    patterns = matchings(active)
    moves = {}
    cases = []
    for case_id, matching in enumerate(patterns):
        options = []
        for edges, vertices, raw, target in alternatives(word, delta, matching):
            if target not in costs:
                continue
            move = moves.setdefault(edges, {'edges': edges, 'vertices': vertices,
                                           'raw_target': raw, 'target': target,
                                           'cost': costs[target], 'cases': set()})
            assert move['raw_target'] == raw and move['vertices'] == vertices
            options.append(move)
        if not options:
            return None
        minimum = min(move['cost'] for move in options)
        for move in options:
            if move['cost'] == minimum:
                move['cases'].add(case_id)
        cases.append({'matching': matching, 'minimum_destination_cost': minimum})
    return {'word': word, 'delta': delta, 'active_edges': active,
            'cost': 1 + max(case['minimum_destination_cost'] for case in cases),
            'cases': cases, 'moves': moves}


def select(depth, targets, costs):
    candidates = [word for word in targets if costs[word] == depth]
    if not candidates:
        raise ValueError(f'no target at depth {depth}')
    def complexity(word, delta):
        active = tuple(i for i in range(len(word))
                       if int(word[i]) ^ int(word[(i+1) % len(word)]) != delta)
        return len(matchings(active))
    # Pick a compact complete case analysis at the requested depth, explicitly
    # not a random sample or a claim about average proof sizes.
    choices = sorted((complexity(word, delta), word, delta)
                     for word in candidates for delta in (1, 2, 3))
    for _, word, delta in choices:
        result = inspect(word, delta, costs)
        if result is not None and result['cost'] == depth:
            return result
    raise AssertionError('no winning direction at the recorded layer')


def cover(result):
    uncovered = set(range(len(result['cases'])))
    selected = []
    while uncovered:
        move = min(result['moves'].values(),
                   key=lambda move: (-len(move['cases'] & uncovered), move['cost'],
                                     len(move['edges']), move['edges']))
        assert move['cases'] & uncovered
        selected.append(move)
        uncovered -= move['cases']
    # Drop any wholly redundant choice while preserving minimum-cost coverage.
    for i in range(len(selected)-1, -1, -1):
        covered = set().union(*(m['cases'] for j, m in enumerate(selected) if j != i))
        if len(covered) == len(result['cases']):
            selected.pop(i)
    for case_id, case in enumerate(result['cases']):
        case['move'] = next(i for i, move in enumerate(selected) if case_id in move['cases'])
    result['moves'] = [dict(move, cases=sorted(move['cases'])) for move in selected]
    return result


def verify(result, costs):
    word, delta = result['word'], result['delta']
    assert delta in (1, 2, 3) and result['cost'] == costs[word]
    assert all(word[i] != word[(i+1) % len(word)] for i in range(len(word)))
    assert tuple(result['active_edges']) == tuple(i for i in range(len(word))
        if int(word[i]) ^ int(word[(i+1) % len(word)]) != delta)
    patterns = matchings(tuple(result['active_edges']))
    assert len(patterns) == len(result['cases'])
    worst = 0
    for case_id, (matching, case) in enumerate(zip(patterns, result['cases'])):
        assert tuple(map(tuple, case['matching'])) == matching
        move = result['moves'][case['move']]
        chosen_edges = set(move['edges'])
        assert chosen_edges and chosen_edges <= set(result['active_edges'])
        # Independent of the producer's subset loop: this is the actual
        # structural condition that permits the move in this matching.
        assert all((a in chosen_edges) == (b in chosen_edges) for a, b in matching)
        assert case_id in move['cases']
        changed = False
        vertices = []
        raw = []
        for i, c in enumerate(map(int, word)):
            if i and i-1 in chosen_edges:
                changed = not changed
            if changed:
                vertices.append(i)
            raw.append(str(c ^ delta if changed else c))
        raw = ''.join(raw)
        assert raw == move['raw_target'] and vertices == list(move['vertices'])
        assert canonical(raw) == move['target']
        assert costs[move['target']] == move['cost'] == case['minimum_destination_cost']
        assert move['cost'] < result['cost']
        # Verify minimality separately by recoloring all vertex regions, rather
        # than selecting matched chords as in the producer.
        groups = {}
        for v in range(len(word)):
            groups.setdefault(tuple(a < v <= b for a, b in matching), []).append(v)
        best = costs.get(word, 60000)
        for selection in range(1 << len(groups)):
            after = list(map(int, word))
            for j, group in enumerate(groups.values()):
                if selection >> j & 1:
                    for v in group:
                        after[v] ^= delta
            best = min(best, costs.get(canonical(after), 60000))
        assert best == case['minimum_destination_cost']
        worst = max(worst, best)
    assert result['cost'] == worst + 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--table', type=Path, default=BASE / 'cf219-layered-cost/cost.tsv')
    parser.add_argument('--depths', type=int, nargs='+', default=[1, 18, 36])
    parser.add_argument('--graph', type=Path, default=ROOT / 'prover/four-color/figures/cf219-exterior-argument.json',
                        help='JSON containing the cf219 graph (used only to check direct fillings)')
    parser.add_argument('--output', type=Path, default=BASE / 'cf219-derivation-samples.json')
    args = parser.parse_args()
    with args.table.open() as stream:
        rows = list(csv.DictReader(stream, delimiter='\t'))
    costs = {row['boundary']: int(row['guaranteed_swaps']) for row in rows
             if int(row['guaranteed_swaps']) >= 0}
    targets = [row['boundary'] for row in rows if row['target'] == '1']
    graph = json.loads(args.graph.read_text())['graph']
    spec = importlib.util.spec_from_file_location('extension', Path(__file__).with_name('exterior-argument.py'))
    extension = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(extension)
    result = {'scope': 'Three compact local derivations at selected depths, with all matching cases covered and cheapest successors. Earlier-layer facts are premises, not recursively expanded here. Host-checked, not kernel proofs.',
              'edge_convention': 'e_i joins boundary positions i and (i+1) modulo 14; color names 0..3',
              'selection': 'fewest matching cases among winning directions at each requested target depth, then lexicographic word/direction',
              'samples': []}
    for depth in args.depths:
        sample = cover(select(depth, targets, costs))
        verify(sample, costs)
        assert extension.extension(graph, tuple(map(int, sample['word'])), True), 'source has no contracted filling'
        for move in sample['moves']:
            if move['cost'] == 0:
                filling = extension.extension(graph, tuple(map(int, move['raw_target'])))
                assert filling, 'claimed depth-zero outcome has no interior filling'
                move['interior_filling'] = {v: c for v, c in filling.items() if v not in graph['ring']}
        result['samples'].append(sample)
        print(f"depth {depth}: {sample['word']}, delta {sample['delta']}, "
              f"{len(sample['cases'])} matching cases, {len(sample['moves'])} shared moves")
        for i, move in enumerate(sample['moves']):
            print(f"  {i+1}: edges {move['edges']}, vertices {move['vertices']}, "
                  f"-> {move['raw_target']} (canonical {move['target']}, cost {move['cost']}), "
                  f"covers {len(move['cases'])} minimum-cost cases")
    args.output.write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
