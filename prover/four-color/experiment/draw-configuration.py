#!/usr/bin/env python3
"""Draw the triangulated disk dual to a reference H/Y/R configuration.

Requires numpy and matplotlib. This is a visualization, not a proof certificate.
H/Y/R constructors adapted from cfmap.v (Microsoft/Inria, 2006–2018, CeCILL-B);
see ../data/NOTICE.md and ../data/LICENSE.fourcolor.
"""
import argparse
import importlib.util
import json
from pathlib import Path

_host_spec=importlib.util.spec_from_file_location('configuration_host',Path(__file__).with_name('host-preparation.py'))
_host=importlib.util.module_from_spec(_host_spec);_host_spec.loader.exec_module(_host)
_native=_host.load()

def cycles(p):
    ids = [-1] * len(p)
    count = 0
    for start in range(len(p)):
        if ids[start] >= 0:
            continue
        j = start
        while ids[j] < 0:
            ids[j] = count
            j = p[j]
        assert j == start
        count += 1
    return ids, count


def _configuration_map(program):
    edge, node, face, root, refs = [1, 0], [1, 0], [0, 1], 1, []

    def extend(u):
        nonlocal edge, node, face, root
        e, n, f, x = edge[:], node[:], face[:], root
        a = len(e)
        b = a + 1
        edge = e + [b, a]
        root = a
        if u:
            node = [a if i == n[x] else n[i] for i in range(a)] + [b, n[n[x]]]
            face = [b if f[i] == n[x] else f[i] for i in range(a)] + [a, n[x]]
        else:
            long_ring = f[e[x]] != n[x]
            node = [b if i == x else a if n[n[i]] == x else n[i] for i in range(a)]
            node += [n[x] if long_ring else a, f[e[x]]]
            face = [b if i == e[f[e[x]]] else a if i == e[n[x]] else f[i] for i in range(a)]
            face += [x, f[e[f[e[x]]]] if long_ring else a]
        assert all(node[face[edge[i]]] == i for i in range(len(edge)))
        assert cycles(node)[1] - len(edge) // 2 + cycles(face)[1] == 2

    for i in range(len(program) - 1, -1, -1):
        op = program[i]
        x, nx = root, node[root]
        if op not in ('H', 'Y'):
            degree, j = 1, nx
            while j != x:
                degree += 1
                j = node[j]
            for _ in range(int(op), degree):
                root = node[root]
            continue
        extend(True)
        extend(False)
        if op == 'H':
            extend(False)
            refs = [face[root], nx, x] + refs
        elif i != len(program) - 1:
            refs = [nx] + refs
    return edge,node,face,root,refs


def configuration(program, indices, *, with_map=False):
    edge,node,face,root,refs=(_native.configuration_map(program) if _native is not None
                              else _configuration_map(program))
    fid, nv = cycles(face)
    start = node[node[root]]
    ring_darts = [start]
    ring, j = [fid[start]], node[start]
    while j != start:
        ring.append(fid[j])
        ring_darts.append(j)
        j = node[j]
    assert len(set(ring)) == len(ring)
    edges = sorted({tuple(sorted((fid[i], fid[edge[i]]))) for i in range(len(edge))})
    contract = [tuple(sorted((fid[refs[k]], fid[edge[refs[k]]]))) for k in indices]
    assert all(a != b for a, b in edges)
    assert len(edges) == len(edge) // 2
    assert len(edges) == 3 * nv - 3 - len(ring)
    assert all(tuple(sorted((a, b))) in edges for a, b in zip(ring, ring[1:] + ring[:1]))
    result = {'vertices': nv, 'edges': edges, 'ring': ring, 'contract': contract,
              'contract_indices': indices, 'program': program}
    if with_map:
        result['dart_map'] = {'edge': edge, 'node': node, 'face': face,
                              'ring': ring_darts, 'contract': [refs[k] for k in indices]}
    return result


def layout(g):
    import numpy as np
    n, ring = g['vertices'], g['ring']
    xy = np.zeros((n, 2))
    for i, v in enumerate(ring):
        angle = np.pi / 2 - 2 * np.pi * i / len(ring)
        xy[v] = [np.cos(angle), np.sin(angle)]
    inside = [v for v in range(n) if v not in ring]
    lap = np.zeros((n, n))
    for a, b in g['edges']:
        lap[a, a] += 1
        lap[b, b] += 1
        lap[a, b] -= 1
        lap[b, a] -= 1
    xy[inside] = np.linalg.solve(lap[np.ix_(inside, inside)], -lap[np.ix_(inside, ring)] @ xy[ring])
    # Verify that the resulting straight-line embedding really has no crossings,
    # coincident vertices, or vertices lying in unrelated edges.
    def cross(a, b):
        return a[0] * b[1] - a[1] * b[0]
    for i in range(n):
        for j in range(i):
            assert np.linalg.norm(xy[i] - xy[j]) > 1e-7
    for i, (a, b) in enumerate(g['edges']):
        for v in range(n):
            if v not in (a, b):
                assert abs(cross(xy[b]-xy[a], xy[v]-xy[a])) > 1e-9 or np.dot(xy[v]-xy[a], xy[v]-xy[b]) > 0
        for c, d in g['edges'][:i]:
            if len({a, b, c, d}) < 4:
                continue
            p = cross(xy[b]-xy[a], xy[c]-xy[a]) * cross(xy[b]-xy[a], xy[d]-xy[a])
            q = cross(xy[d]-xy[c], xy[a]-xy[c]) * cross(xy[d]-xy[c], xy[b]-xy[c])
            assert not (p < -1e-12 and q < -1e-12)
    return xy


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('catalog', type=Path)
    parser.add_argument('name')
    parser.add_argument('output', type=Path, help='output prefix for .svg, .pdf and graph .json')
    args = parser.parse_args()
    spec = importlib.util.spec_from_file_location('bulk_input', Path(__file__).with_name('bulk-input.py'))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    entry = next((x for x in module.read_catalog(args.catalog) if x[0] == args.name), None)
    if entry is None:
        parser.error('configuration not found')
    _, program, indices = entry
    g = configuration(program, indices)
    xy = layout(g)
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    matplotlib.rcParams['svg.fonttype'] = 'none'
    fig, ax = plt.subplots(figsize=(10, 10))
    ring = g['ring']
    boundary = {tuple(sorted((a, b))) for a, b in zip(ring, ring[1:] + ring[:1])}
    for a, b in g['edges']:
        marked = (a, b) in g['contract']
        ax.plot(xy[[a,b],0], xy[[a,b],1], color='#c0392b' if marked else '#6794ad' if (a,b) in boundary else '#7b8790',
                linewidth=3.8 if marked else 2 if (a,b) in boundary else 1.5, zorder=1)
    for v in range(g['vertices']):
        label = f'b{ring.index(v)}' if v in ring else f'v{v}'
        ax.text(*xy[v], label, ha='center', va='center', fontsize=10,
                bbox=dict(boxstyle='circle,pad=.30', fc='#e8f3fa' if v in ring else 'white', ec='#345366'), zorder=2)
    ax.set_title(f'{args.name}: triangulated configuration with its boundary ring\n'
                 f'{g["vertices"]} vertices, {len(g["edges"])} edges; {len(ring)} boundary vertices', fontsize=15, pad=20)
    ax.text(.5, -.045, 'Blue vertices: boundary, whose exterior is unspecified.\n'
            'Red edge: identify its endpoints in the separate contraction calculation.',
            transform=ax.transAxes, ha='center', fontsize=11)
    ax.set_aspect('equal')
    ax.set_xlim(-1.18, 1.18)
    ax.set_ylim(-1.18, 1.18)
    ax.axis('off')
    args.output.parent.mkdir(parents=True, exist_ok=True)
    for suffix in ('.svg', '.pdf'):
        fig.savefig(str(args.output) + suffix, bbox_inches='tight')
    g['positions'] = xy.tolist()
    Path(str(args.output) + '.json').write_text(json.dumps(g, indent=2)+'\n')
    print(f'{args.name}: {g["vertices"]} vertices, {len(g["edges"])} edges, ring {len(ring)}, contract {g["contract"]}; embedding checked')

if __name__ == '__main__':
    main()
