#!/usr/bin/env python3
"""Bounded host audit of local construction against the independent producer.

Does NOT establish a structural theorem or measure a kernel certificate.
"""
import importlib.util
import json
from pathlib import Path
import random
import resource
import sys
from collections import Counter

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT/'prover/four-color/experiment'


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, HERE/file)
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    spec.loader.exec_module(m)
    return m


trace = load('construction_trace', 'construction-trace.py')
maps = load('construction_reference', 'draw-configuration.py')
inputs = load('construction_inputs', 'bulk-input.py')


def invariants(t):
    e, n, f = t.edge, t.node, t.face
    domain = list(range(len(e)))
    assert sorted(e) == sorted(n) == sorted(f) == domain
    assert all(e[e[i]] == i and e[i] != i and n[f[e[i]]] == i for i in domain)
    assert maps.cycles(n)[1] + maps.cycles(f)[1] == len(e)//2 + 2


def old_extension(t, up):
    # Standalone old array formulas, compared before every elementary step.
    e, n, f, x = t.edge[:], t.node[:], t.face[:], t.root
    a, b = len(e), len(e)+1
    if up:
        nn = [a if i == n[x] else n[i] for i in range(a)] + [b, n[n[x]]]
        ff = [b if f[i] == n[x] else f[i] for i in range(a)] + [a, n[x]]
    else:
        long = f[e[x]] != n[x]
        nn = [b if i == x else a if n[n[i]] == x else n[i] for i in range(a)]
        nn += [n[x] if long else a, f[e[x]]]
        ff = [b if i == e[f[e[x]]] else a if i == e[n[x]] else f[i] for i in range(a)]
        ff += [x, f[e[f[e[x]]]] if long else a]
    t.extend(up)
    assert t.edge == e+[b, a] and t.node == nn and t.face == ff
    invariants(t)


def main():
    resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (20, 20))
    # Includes short-ring aliases and rotations exceeding the root degree.
    rng = random.Random(4701)
    for _ in range(24):
        t = trace.Trace()
        for _ in range(12):
            # The elementary formulas are valid for up/down on these maps,
            # including cases not occurring at H/Y operation boundaries.
            old_extension(t, bool(rng.randrange(2)))
            old = t.root
            degree, at = 1, t.node[old]
            while at != old:
                degree += 1
                at = t.node[at]
            k = rng.randrange(degree+4)
            expected = old
            for _ in range(k, degree):
                expected = t.node[expected]
            t.rotate(k)
            assert t.root == expected
    rows = []
    shared_states = {}
    shared_extensions = {}
    patch_shapes = Counter()
    last = [None]
    def observe(t):
        invariants(t)
        state = (tuple(t.edge), tuple(t.node), tuple(t.face), t.root)
        shared_states.setdefault(state, len(shared_states))
        # run() calls the observer both after an extension and at an H/Y
        # boundary. Count a transition only once per actual trace record.
        step = (id(t), len(t.steps))
        if last[0] != step and t.steps[-1]['kind'] != 'rotate':
            shared_extensions.setdefault(state, t.steps[-1]['kind'])
            record=t.steps[-1];n=record['size'];depth=t.capacities.bit_length()-1
            for changes in ({},record['node_updates'],record['face_updates']):
                # Preserve instruction writes even when their value is already
                # present. No host no-op elimination is a proof of listSet.
                indices=tuple(sorted(set(changes)|{n,n+1}))
                patch_shapes[depth,indices]+=1
        last[0] = step
    for name, program, indices in inputs.read_catalog(ROOT/'build/four-color/reference/configurations.v'):
        t = trace.Trace().run(program, observe)
        expected = maps.configuration(program, indices, with_map=True)['dart_map']
        assert t.map(indices) == expected, name
        rows.append(dict(name=name, **t.cost()))
    assert len(rows) == 633
    fields = ('darts', 'extensions', 'rotations', 'table_reads',
              'changed_or_appended_cells', 'batched_pair_path_nodes')
    report = dict(scope='host-only all-633 correspondence audit; no kernel theorem or step estimate',
                  total={k: sum(r[k] for r in rows) for k in fields},
                  distinct_rooted_states=len(shared_states),
                  distinct_extension_outputs=len(shared_extensions),
                  numeric_patch_shapes=dict(occurrences=sum(patch_shapes.values()),
                      distinct=len(patch_shapes),
                      distinct_by_depth=dict(sorted(Counter(d for d,_ in patch_shapes).items())),
                      once_only=sum(n==1 for n in patch_shapes.values())),
                  samples=[r for r in rows if r['name'] in ('cf001','cf110','cf219','cf328')])
    out = ROOT/'build/four-color/construction-trace-audit.json'
    out.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
