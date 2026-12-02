#!/usr/bin/env python3
"""Bounded host census for sharing root geometry by individual rule-table site.

This is NOT a kernel cost measurement or proof. It compares complete-model
reuse with site reuse and counts tree operations for two proposed layouts.
Order/multiplicity transport and all proof preparation must still be charged.
"""
import argparse
from collections import Counter
import gzip
import importlib.util
import json
from pathlib import Path
import resource

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('charge', HERE/'analyze-charge-cancellation.py')
charge = importlib.util.module_from_spec(spec)
spec.loader.exec_module(charge)
lb = charge.lb


def apart(a, b):
    return bool((a[1] and a[1] <= a[0]) or (b[1] and b[1] <= b[0]) or
                (a[1] and a[1] <= b[0]) or (b[1] and b[1] <= a[0]))


def histogram(counter):
    return dict(occurrences=sum(counter.values()), distinct=len(counter),
                uses=dict(sorted(Counter(counter.values()).items())))


class Table:
    def __init__(self, rows, spatial):
        self.rows = rows
        self.width = len(rows[0]) if rows else 0
        self.nodes = []
        self.events = Counter()
        self.facts = Counter()
        self.queries = Counter()
        self.root = self.build(tuple(range(len(rows))), spatial) if rows else None

    def build(self, ids, spatial):
        hull = tuple((min(self.rows[i][j][0] for i in ids),
                      0 if any(not self.rows[i][j][1] for i in ids) else
                      max(self.rows[i][j][1] for i in ids)) for j in range(self.width))
        ordered = ids
        if spatial and len(ids) > 1:
            # Fixed per-table layout, not a new partition for each root.
            axis = max(range(self.width), key=lambda j: len({self.rows[i][j] for i in ids}))
            ordered = tuple(sorted(ids, key=lambda i: self.rows[i][axis]))
        children = ()
        if len(ids) > 1:
            mid = len(ordered)//2
            children = (self.build(ordered[:mid], spatial), self.build(ordered[mid:], spatial))
        node = len(self.nodes)
        self.nodes.append((ids, hull, children))
        return node

    def query(self, root):
        # Keep occurrence IDs even if two rows are equal.
        removed = frozenset(i for i, row in enumerate(self.rows)
                            if any(apart(a, b) for a, b in zip(root, row)))
        self.queries[root] += 1
        self.events['removed_occurrences'] += len(removed)
        def visit(node):
            ids, hull, children = self.nodes[node]
            if not removed.intersection(ids):
                self.events['identity'] += 1
                return
            for j, (a, b) in enumerate(zip(root, hull)):
                if apart(a, b):
                    self.events['band_zero'] += 1
                    # Minimal proposed separator data: no complete-root key.
                    self.facts[(node, j, a)] += 1
                    return
            assert children, ('unseparated removed leaf', node)
            self.events['join'] += 1
            for child in children:
                visit(child)
        if self.root is not None:
            visit(self.root)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--caps', type=int, default=8)
    args = parser.parse_args()
    if not 1 <= args.caps <= 16:
        parser.error('--caps must be between 1 and 16')
    resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (20, 20))
    rules, names = lb.d.load_catalog(charge.gb.ROOT/'definitions/four-color/discharge-catalog.c')
    full = lb.d.symmetrize([rules[n] for n in names])
    models, sites = Counter(), Counter()
    layouts = {name: {} for name in ('ordered', 'spatial')}
    bounds = 0
    with gzip.open(args.archive, 'rt') as stream:
        reader = charge.ArchiveReader(stream, 64*1024**2)
        reader.expect('UM4CT-SCOPED-PRESENTATION-1')
        reader.expect('1')
        for _ in range(3):
            reader.expect('p')
            reader.value(False)
        reader.expect('p')
        reader.expect('l')
        cap_count = int(reader.token())
        for _ in range(min(args.caps, cap_count)):
            cap = reader.value()
            for data, _ in cap[1][1]:
                hub, part, positions, _, _, _ = charge.gb.qm.fields(data)
                root = tuple(lb.box(part))
                models[(hub, tuple(positions))] += 1
                bounds += 1
                for site in positions:
                    key = hub, site
                    sites[key] += 1
                    for name, tables in layouts.items():
                        if key not in tables:
                            rows = [tuple(row) for row in lb.aligned(lb.d.target(full, hub), hub, [site])]
                            tables[key] = Table(rows, name == 'spatial')
                        tables[key].query(root)
    report = dict(scope=__doc__, caps=min(args.caps, cap_count), bounds=bounds,
                  complete_models=histogram(models), individual_sites=histogram(sites), layouts={})
    for name, tables in layouts.items():
        totals = Counter()
        for table in tables.values():
            totals.update(table.events)
        report['layouts'][name] = dict(events=dict(totals),
            once_per_site_tree_nodes=sum(len(t.nodes) for t in tables.values()),
            separator_occurrences=sum(sum(t.facts.values()) for t in tables.values()),
            distinct_separators=sum(len(t.facts) for t in tables.values()),
            distinct_site_roots=sum(len(t.queries) for t in tables.values()),
            table_sizes={str(k): len(t.rows) for k, t in tables.items()})
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
