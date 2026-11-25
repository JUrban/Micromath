#!/usr/bin/env python3
"""Propose the configuration matches actually needed by a charge proof.

No theorems are produced. This bounded diagnostic follows archive split hints,
but closes a branch as soon as elementary signed counting suffices. Match
dependencies are attached to the particular exclusions used for that count.
"""
import argparse
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('analysis', HERE/'analyze-charge-cancellation.py')
a = importlib.util.module_from_spec(spec)
spec.loader.exec_module(a)
lb, gb = a.lb, a.gb


def support(case):
    data, matches = case
    hub, part, sites, positive, negative, nodes = gb.qm.fields(data)
    rules, names = lb.d.load_catalog(gb.ROOT/'definitions/four-color/discharge-catalog.c')
    full = lb.d.symmetrize([rules[n] for n in names])
    targets = lb.aligned(lb.d.target(full, hub), hub, sites)
    sources = lb.aligned(lb.d.source(full, hub), hub, sites)
    boxes = [gb.qm.fields(m)[2] for m in matches]
    selected = set()
    visits = 0

    def visit(i, box, excluded):
        nonlocal visits
        visits += 1
        if visits > 10000:
            raise ValueError('diagnostic visit budget exceeded')
        if any(hi and lo >= hi for lo, hi in box):
            return
        credit = sum(lb.subset(box, s) for s in sources)
        allowance = positive-negative+credit
        active = {j for j, t in enumerate(targets)
                  if j not in excluded and not lb.disjoint(box, t)}
        if len(active) <= allowance:
            return
        covered = {k: {j for j in active if lb.subset(lb.p.intersection(box, targets[j]), b)}
                   for k, b in enumerate(boxes)}
        if len(active-set().union(*covered.values())) <= allowance:
            while len(active) > allowance:
                k = max(covered, key=lambda k: (len(covered[k] & active), k in selected, -k))
                if not covered[k] & active:
                    raise ValueError('insufficient match support')
                selected.add(k)
                active -= covered[k]
            return
        # A containing excluded box proves impossibility even when the bound
        # has a negative allowance and counting alone cannot close it.
        for k, b in enumerate(boxes):
            if lb.subset(box, b):
                selected.add(k)
                return
        _, _, kind, pivot, yes, no = gb.qm.fields(nodes[i])
        if kind == 2:
            if pivot in excluded or lb.disjoint(box, targets[pivot]):
                visit(no, box, excluded)
            elif lb.subset(box, targets[pivot]):
                visit(yes, box, excluded)
            else:
                visit(yes, lb.p.intersection(box, targets[pivot]), excluded)
                visit(no, box, excluded | {pivot})
        elif kind == 4:
            j, cut = pivot
            lo, hi = box[j]
            left, right = list(box), list(box)
            left[j] = (lo, min(hi or cut+1, cut+1))
            right[j] = (max(lo, cut+1), hi)
            visit(yes, left, excluded)
            visit(no, right, excluded)
        else:
            raise ValueError(f'cannot close archived kind {kind} at node {i}')

    visit(len(nodes)-1, lb.box(part), set())
    def source(m):
        return repr(gb.qm.fields(gb.qm.fields(m)[0])[0])
    return dict(matches=len(matches), selected=sorted(selected), visits=visits,
                sources=len({source(m) for m in matches}),
                selected_sources=len({source(matches[k]) for k in selected}))


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('archive', type=Path)
    p.add_argument('--case', action='append', required=True, metavar='CAP:BOUND')
    args = p.parse_args()
    reports = []
    for case in args.case:
        cap, bound = map(int, case.split(':'))
        reports.append(dict(cap=cap, bound=bound,
                            **support(a.archive_bounds(args.archive, cap)[bound])))
    print(json.dumps(dict(scope='host proposals only; no checked proof or cost claim', cases=reports), indent=2))
