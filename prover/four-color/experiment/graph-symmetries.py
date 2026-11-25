#!/usr/bin/env python3
"""Host-only full configuration automorphism census (requires networkx).

Preserve the boundary set, not individual labels. Enumerate complete vertex
permutations, then filter by cyclic boundary order and the unordered set of
contraction edges. These measurements are not Micromath proof evidence.
"""
import argparse
from collections import Counter
import hashlib
import importlib.util
import json
from pathlib import Path
import time

import networkx as nx

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def module(name):
    spec = importlib.util.spec_from_file_location(name, HERE / (name + '.py'))
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def census(graph, verify=False):
    n, ring = graph['vertices'], graph['ring']
    boundary = set(ring)
    edges = {tuple(sorted(e)) for e in graph['edges']}
    contract = {tuple(sorted(e)) for e in graph['contract']}
    g = nx.Graph()
    g.add_nodes_from((v, {'boundary': v in boundary}) for v in range(n))
    g.add_edges_from(edges)
    matcher = nx.algorithms.isomorphism.GraphMatcher(
        g, g, node_match=lambda a, b: a['boundary'] == b['boundary'])
    permutations, marked, cyclic = [], [], []
    actions = set()
    for p in matcher.isomorphisms_iter():
        # Verify the full witness independently of the search implementation.
        assert set(p) == set(range(n)) == set(p.values())
        assert {tuple(sorted((p[a], p[b]))) for a, b in edges} == edges
        assert {p[v] for v in ring} == boundary
        permutation = [p[v] for v in range(n)]
        permutations.append(permutation)
        image = tuple(p[v] for v in ring)
        actions.add(image)
        is_cyclic = any(all(p[ring[i]] == ring[(offset + sign*i) % len(ring)]
                           for i in range(len(ring)))
                        for offset in range(len(ring)) for sign in (-1, 1))
        if is_cyclic:
            cyclic.append(permutation)
        if {tuple(sorted((p[a], p[b]))) for a, b in contract} == contract:
            marked.append(permutation)
    if verify:
        # A different search algorithm checks completeness, not just witnesses.
        other = {tuple(p[v] for v in range(n)) for p in
                 nx.vf2pp_all_isomorphisms(g, g, node_label='boundary')}
        assert other == {tuple(p) for p in permutations}
    return dict(vertices=n, boundary=len(ring), interior=n-len(ring),
                edges=len(edges), contract_edges=len(contract),
                automorphisms=len(permutations), boundary_actions=len(actions),
                cyclic_automorphisms=len(cyclic),
                contract_automorphisms=len(marked),
                cyclic_contract_automorphisms=sum(p in cyclic for p in marked),
                permutations=sorted(permutations),
                contract_permutations=sorted(marked))


def self_test():
    wheel = dict(vertices=6, ring=list(range(5)),
                 edges=[(i, (i+1) % 5) for i in range(5)] + [(i, 5) for i in range(5)],
                 contract=[(0, 5)])
    result = census(wheel)
    assert result['automorphisms'] == 10
    assert result['contract_automorphisms'] == 2
    # Interior twins: do not assume the boundary action determines the map.
    twins = dict(vertices=5, ring=[0, 1, 2],
                 edges=[(0, 1), (1, 2), (2, 0)] +
                       [(i, j) for i in range(3) for j in (3, 4)], contract=[])
    result = census(twins)
    assert result['automorphisms'] == 12 and result['boundary_actions'] == 6


def histogram(rows, field):
    return dict(sorted(Counter(row[field] for row in rows).items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--catalog', type=Path,
                        default=ROOT/'build/four-color/reference/configurations.v')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--verify', action='store_true',
                        help='cross-check all permutations using VF2++')
    args = parser.parse_args()
    self_test()
    start = time.monotonic()
    rows = []
    drawing, source = module('draw-configuration'), module('bulk-input')
    for name, program, indices in source.read_catalog(args.catalog):
        row = census(drawing.configuration(program, indices), args.verify)
        row['configuration'] = name
        rows.append(row)
    summary = dict(configurations=len(rows),
                   automorphisms=histogram(rows, 'automorphisms'),
                   contract_automorphisms=histogram(rows, 'contract_automorphisms'),
                   by_boundary={r: dict(count=len(group),
                       automorphisms=histogram(group, 'automorphisms'),
                       contract_automorphisms=histogram(group, 'contract_automorphisms'))
                       for r in sorted({row['boundary'] for row in rows})
                       for group in [[row for row in rows if row['boundary'] == r]]})
    report = dict(scope=__doc__, networkx_version=nx.__version__,
                  cross_checked_vf2pp=args.verify,
                  catalog_sha256=hashlib.sha256(args.catalog.read_bytes()).hexdigest(),
                  seconds=time.monotonic()-start, summary=summary, results=rows)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(summary, indent=2))
    print(f"Report: {args.output}; elapsed {report['seconds']:.2f}s")


if __name__ == '__main__':
    main()
