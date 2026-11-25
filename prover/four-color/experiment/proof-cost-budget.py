#!/usr/bin/env python3
"""Audit a checked shared-batch cost report; does not generate/check proofs.

The non-coloring budget is one tenth of coloring-side recorded kernel calls.
Do not sum overlapping degree reports: their coloring prerequisites overlap.
For raw exports the same partition also counts exported instructions. Pruned
exports need separate dependency attribution and are not partitioned here.
"""
import argparse
import json
from pathlib import Path


def audit(report):
    shared = report['shared']
    for checker in ('kernel-check', 'independent-check'):
        if shared['checks'][checker]['exit'] != 0:
            raise ValueError('requires a successfully checked complete batch')

    def count(value):
        if type(value) is not int or value < 0:
            raise ValueError('expected nonnegative integer kernel-call count')
        return value

    total = count(shared['generated'])
    graphs = shared['per_graph']
    graph_total = sum(count(g['generated']) for g in graphs)
    structure = sum(count(g['structural_calls']) for g in graphs)
    if any(g['structural_calls'] > g['generated'] for g in graphs):
        raise ValueError('structural calls exceed enclosing graph cost')
    coloring = graph_total - structure
    assembly = shared['assembly']
    parts = {name: count(assembly[name + '_calls']) for name in
             ('presentation', 'uniform', 'reflection', 'final')}
    outside = total - graph_total - sum(parts.values())
    if outside < 0:
        raise ValueError('component costs overlap or exceed recorded total')
    non_coloring = total - coloring
    return dict(scope=report['scope'], graphs=len(graphs), total=total,
                coloring_with_preparation_and_transport=coloring,
                structure=structure, **parts, outside=outside,
                non_coloring=non_coloring,
                budget=coloring // 10,
                meets_budget=10 * non_coloring <= coloring,
                required_reduction=(10 * non_coloring / coloring if coloring else None),
                exported_partition=(report.get('raw') is True and
                                    shared.get('exported') == total),
                certificate_bytes=shared['certificate_bytes'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('report', type=Path)
    parser.add_argument('--require-budget', action='store_true',
                        help='exit unsuccessfully when the one-tenth target is exceeded')
    args = parser.parse_args()
    result = audit(json.loads(args.report.read_text()))
    print(json.dumps(result, indent=2))
    return int(args.require_budget and not result['meets_budget'])


if __name__ == '__main__':
    raise SystemExit(main())
