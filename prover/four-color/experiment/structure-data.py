#!/usr/bin/env python3
"""Untrusted structural witness preparation, never a Micromath proof.

Check the dart-map/contract contracts used by coloring.v, and retain small
witnesses for the future structural certificate generator. No coloring search.
"""
import argparse
from collections import Counter
import hashlib
import importlib.util
import json
from pathlib import Path
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def module(name):
    spec = importlib.util.spec_from_file_location(name, HERE / (name + '.py'))
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


maps = module('draw-configuration')
inputs = module('bulk-input')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def audit(m):
    edge, node, face = (m[k] for k in ('edge', 'node', 'face'))
    n = len(edge)
    require(n > 0 and all(sorted(p) == list(range(n)) for p in (edge, node, face)),
            'three permutations of the same nonempty carrier')
    require(all(node[face[edge[x]]] == x for x in range(n)), 'map identity')
    require(all(edge[x] != x and edge[edge[x]] == x for x in range(n)), 'plain map')
    fid, nf = maps.cycles(face)
    nid, nn = maps.cycles(node)
    require(all(fid[x] != fid[edge[x]] for x in range(n)), 'bridgeless map')
    seen, todo = {0}, [0]
    while todo:
        x = todo.pop()
        for y in (edge[x], node[x], face[x]):
            if y not in seen:
                seen.add(y)
                todo.append(y)
    require(len(seen) == n and nn + nf == n // 2 + 2, 'connected planar map')
    ring, contract = m['ring'], m['contract']
    require(len(ring) >= 3 and all(0 <= x < n for x in ring + contract), 'ring/contract carrier')
    require(len({fid[x] for x in ring}) == len(ring), 'face-simple ring')
    require(all(node[x] == y for x, y in zip(ring, ring[1:] + ring[:1])), 'node cycle')
    require(all(x in ring or nid.count(nid[x]) == 3 for x in range(n)), 'quasicubic map')
    require(all(3 <= fid.count(fid[x]) <= 6 for x in ring), 'ring face arity')
    band = {fid[x] for x in ring}
    kernel = set(range(nf)) - band
    adjacency = [set() for _ in range(nf)]
    for x in range(n):
        adjacency[fid[x]].add(fid[edge[x]])
    centers = [x for x in sorted(kernel)
               if all(adjacency[x] & adjacency[y] & kernel for y in kernel)]
    require(centers, 'radius two kernel')
    ends = [y for x in contract for y in (x, edge[x])]
    require(not set(ring) & set(ends), 'off-ring contract')
    require(len({nid[x] for x in ends}) == len(ends), 'node-simple contract endpoints')
    require(1 <= len(contract) <= 4, 'contract size 1..4')
    endpoint_faces = {fid[x] for x in ends}
    triads = []
    for f in sorted(kernel):
        incidences = [x for x in range(n) if fid[x] == f and fid[edge[x]] in endpoint_faces]
        # Keep a witness dart, the actual incidences, and a nonadjacent endpoint.
        missing = [x for x in ends if fid[x] not in adjacency[f]]
        if len(incidences) > 2 and missing:
            triads.append({'dart': fid.index(f), 'incidences': incidences,
                           'nonadjacent_endpoint': missing[0]})
    require(len(contract) != 4 or triads, 'four-edge contract requires a kernel triad')
    return {'darts': n, 'ring': len(ring), 'contract_size': len(contract),
            'radius2_center': fid.index(centers[0]),
            'triad': triads[0] if len(contract) == 4 else None}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--catalog', type=Path, default=ROOT/'build/four-color/reference/configurations.v')
    p.add_argument('--output', required=True, type=Path)
    args = p.parse_args()
    start = time.monotonic()
    cases = []
    for name, program, indices in inputs.read_catalog(args.catalog):
        try:
            data = maps.configuration(program, indices, with_map=True)
            cases.append({'name': name, **audit(data['dart_map'])})
        except (ValueError, AssertionError) as e:
            raise ValueError(f'{name}: {e}') from e
    result = {'scope': 'untrusted structural witnesses; no kernel certificates',
              'catalog_sha256': hashlib.sha256(args.catalog.read_bytes()).hexdigest(),
              'seconds': time.monotonic() - start,
              'contract_sizes': dict(sorted(Counter(c['contract_size'] for c in cases).items())),
              'cases': cases}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(f'{len(cases)} shapes checked; contract sizes {result["contract_sizes"]}; '
          f'{result["seconds"]:.3f}s; report {args.output.stat().st_size} bytes')


if __name__ == '__main__':
    main()
