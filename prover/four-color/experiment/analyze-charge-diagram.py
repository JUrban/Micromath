#!/usr/bin/env python3
"""Bounded, UNTRUSTED pilot for a shared integer-valued discharge circuit.

No kernel theorem or certificate is produced. Leaves are net target-minus-source
charges, not independently counted positive/negative indicators. Nodes split a
single natural coordinate into consecutive intervals. Edges carry integer
offsets, so subfunctions differing only by a constant share one node.
"""
import argparse
from collections import Counter
import importlib.util
import json
from pathlib import Path
import random
import time

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('charge', HERE/'analyze-charge-cancellation.py')
charge = importlib.util.module_from_spec(spec)
spec.loader.exec_module(charge)
lb = charge.lb


class BudgetExceeded(RuntimeError):
    pass


class Diagram:
    def __init__(self, max_states=20000, seconds=5, factored=False):
        self.limit, self.deadline = max_states, time.monotonic()+seconds
        self.cubes, self.cube_ids = [()], {(): 0}
        self.nodes, self.node_ids = [None], {}
        self.memo = {}
        self.active = 0
        self.visits = 0
        self.factored = factored

    def plus(self, a, b):
        if not a[1]:
            return a[0]+b[0], b[1]
        if not b[1]:
            return a[0]+b[0], a[1]
        left, right = sorted((a[1], b[1]))
        shape = -1, ((0, 0, left), (1, 0, right))
        if shape not in self.node_ids:
            self.node_ids[shape] = len(self.nodes)
            self.nodes.append(shape)
        return a[0]+b[0], self.node_ids[shape]

    def budget(self):
        self.visits += 1
        if self.visits > self.limit or time.monotonic() > self.deadline:
            raise BudgetExceeded('diagram state/time budget')

    def cube(self, constraints):
        key = tuple(constraints)
        if key not in self.cube_ids:
            self.cube_ids[key] = len(self.cubes)
            self.cubes.append(key)
        return self.cube_ids[key]

    def box(self, box):
        if any(hi and hi <= lo for lo, hi in box):
            return None
        return self.cube((i, lo, hi) for i, (lo, hi) in enumerate(box) if lo or hi)

    def build(self, terms):
        merged = Counter()
        for cube, coefficient in terms:
            if cube is not None:
                merged[cube] += coefficient
        offset = merged.pop(0, 0)
        key = tuple(sorted((c, n) for c, n in merged.items() if n))
        if not key:
            return offset, 0
        if key in self.memo:
            c, node = self.memo[key]
            return offset+c, node
        self.budget()
        # A deterministic global variable order makes restriction and circuit
        # composition straightforward. Do not choose a different order in each
        # branch merely to make a small pilot look cheaper.
        coordinate = min(self.cubes[c][0][0] for c, _ in key)
        active = key
        independent = (0, 0)
        if self.factored:
            # Do not distribute independent sums through a decision: that
            # creates the Cartesian product of their leaves for no benefit.
            independent = self.build((c, n) for c, n in key if self.cubes[c][0][0] != coordinate)
            active = tuple((c, n) for c, n in key if self.cubes[c][0][0] == coordinate)
        cuts = {0}
        for c, _ in active:
            for i, lo, hi in self.cubes[c]:
                if i == coordinate:
                    cuts.add(lo)
                    if hi:
                        cuts.add(hi)
                    break
        branches = []
        for lower in sorted(cuts):
            child = []
            for cube, weight in active:
                cs = self.cubes[cube]
                if cs[0][0] != coordinate:
                    child.append((cube, weight))
                elif lower >= cs[0][1] and (not cs[0][2] or lower < cs[0][2]):
                    child.append((self.cube(cs[1:]), weight))
            value = self.build(child)
            if not branches or branches[-1][1:] != value:
                branches.append((lower, *value))
        if len(branches) == 1:
            result = branches[0][1:]
        else:
            shift = min(c for _, c, _ in branches)
            shape = coordinate, tuple((lo, c-shift, node) for lo, c, node in branches)
            if shape not in self.node_ids:
                self.node_ids[shape] = len(self.nodes)
                self.nodes.append(shape)
            result = shift, self.node_ids[shape]
        result = self.plus(independent, result)
        self.memo[key] = result
        return offset+result[0], result[1]

    def evaluate(self, root, values):
        memo = {0: 0}

        def visit(node):
            if node in memo:
                return memo[node]
            coordinate, branches = self.nodes[node]
            if coordinate == -1:
                memo[node] = sum(c+visit(child) for _, c, child in branches)
                return memo[node]
            chosen = branches[0]
            for b in branches[1:]:
                if values[coordinate] < b[0]:
                    break
                chosen = b
            _, c, child = chosen
            memo[node] = c+visit(child)
            return memo[node]

        return root[0]+visit(root[1])

    def reachable(self, root):
        seen, stack = set(), [root[1]]
        while stack:
            node = stack.pop()
            if not node or node in seen:
                continue
            seen.add(node)
            stack.extend(b[2] for b in self.nodes[node][1])
        return seen

    def upper(self, root, box):
        """Upper bound on a rectangle; exact for an unfactored diagram."""
        memo = {}

        def visit(node):
            if not node:
                return 0
            if node in memo:
                return memo[node]
            self.budget()
            coordinate, branches = self.nodes[node]
            if coordinate == -1:
                memo[node] = sum(c+visit(child) for _, c, child in branches)
                return memo[node]
            lo, hi = box[coordinate]
            values = []
            for k, (a, c, child) in enumerate(branches):
                b = branches[k+1][0] if k+1 < len(branches) else 0
                if (not hi or a < hi) and (not b or lo < b):
                    values.append(c+visit(child))
            if not values:
                raise ValueError('empty query region')
            memo[node] = max(values)
            return memo[node]

        return root[0]+visit(root[1]), len(memo)

    def refute_excess(self, root, box, excluded, limit):
        """Untrusted branch-and-bound on the SAME compiled charge function.

        Rectangles partition at existing integer endpoints. Exclusions only
        close a rectangle when that entire rectangle lies in one excluded box.
        Every reported counterexample is checked against the original cubes by
        the caller. Counts here are circuit operations, NEVER kernel steps.
        """
        supports = {0: ()}
        query_cache, rectangles = {}, {}
        stats = Counter()

        def support(node):
            if node not in supports:
                axis, children = self.nodes[node]
                s = set() if axis == -1 else {axis}
                for _, _, child in children:
                    s.update(support(child))
                supports[node] = tuple(sorted(s))
            return supports[node]

        def upper(node, region):
            if not node:
                return 0, frozenset()
            key = node, tuple(region[i] for i in support(node))
            if key in query_cache:
                stats['query_hits'] += 1
                return query_cache[key]
            self.budget()
            axis, branches = self.nodes[node]
            cuts, values = set(), []
            if axis == -1:
                for _, c, child in branches:
                    v, more = upper(child, region)
                    values.append(c+v)
                    cuts.update(more)
                result = sum(values)
            else:
                lo, hi = region[axis]
                for k, (a, c, child) in enumerate(branches):
                    b = branches[k+1][0] if k+1 < len(branches) else 0
                    if (not hi or a < hi) and (not b or lo < b):
                        v, more = upper(child, region)
                        values.append(c+v)
                        cuts.update(more)
                        if a > lo:
                            cuts.add((axis, a))
                result = max(values)
            query_cache[key] = result, frozenset(cuts)
            return query_cache[key]

        def inside(region, forbidden):
            return all(lo >= a and (not b or hi and hi <= b)
                       for (lo, hi), (a, b) in zip(region, forbidden))

        def visit(region):
            if region in rectangles:
                stats['region_hits'] += 1
                return rectangles[region]
            self.budget()
            stats['regions'] += 1
            for forbidden in excluded:
                stats['exclusion_tests'] += 1
                if inside(region, forbidden):
                    stats['excluded_leaves'] += 1
                    rectangles[region] = None
                    return None
            maximum, cuts = upper(root[1], region)
            if root[0]+maximum <= limit:
                stats['bounded_leaves'] += 1
                rectangles[region] = None
                return None
            cuts = set(cuts)
            for forbidden in excluded:
                for i, (a, b) in enumerate(forbidden):
                    lo, hi = region[i]
                    for cut in (a, b):
                        if lo < cut and (not hi or cut < hi):
                            cuts.add((i, cut))
            if not cuts:
                values = [lo for lo, _ in region]
                if self.evaluate(root, values) <= limit:
                    raise AssertionError('constant region bound disagrees with circuit')
                return values
            # Fixed order, splitting all bins of one coordinate together.
            # This is the simple reference search, not a SAT solver.
            axis = min(i for i, _ in cuts)
            lo, hi = region[axis]
            points = [lo]+sorted(c for i, c in cuts if i == axis)+[hi]
            stats['split_regions'] += 1
            for a, b in zip(points, points[1:]):
                child = list(region)
                child[axis] = a, b
                counterexample = visit(tuple(child))
                if counterexample is not None:
                    return counterexample
            rectangles[region] = None
            return None

        bad = visit(tuple(box))
        return dict(stats, query_facts=len(query_cache), closed=bad is None,
                    counterexample=bad)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('archive', type=Path)
    p.add_argument('--cap', type=int, default=6)
    p.add_argument('--bound', type=int, default=4)
    p.add_argument('--max-states', type=int, default=20000)
    p.add_argument('--seconds', type=float, default=5)
    p.add_argument('--samples', type=int, default=200)
    p.add_argument('--factored', action='store_true', help='preserve sums independent of a decision')
    p.add_argument('--search', action='store_true', help='also check the bound with its supplied exclusion boxes')
    a = p.parse_args()
    if not 1 <= a.max_states <= 100000 or not 0 < a.seconds <= 15 or not 1 <= a.samples <= 10000:
        p.error('limits: 1..100000 states, at most 15 seconds, 1..10000 samples')
    data, matches = charge.archive_bounds(a.archive, a.cap)[a.bound]
    hub, part, sites, positive, negative, _ = charge.gb.qm.fields(data)
    rules, names = lb.d.load_catalog(charge.gb.ROOT/'definitions/four-color/discharge-catalog.c')
    full = lb.d.symmetrize([rules[n] for n in names])
    targets = lb.aligned(lb.d.target(full, hub), hub, sites)
    sources = lb.aligned(lb.d.source(full, hub), hub, sites)
    d = Diagram(a.max_states, a.seconds, a.factored)
    terms = [(d.box(b), 1) for b in targets]+[(d.box(b), -1) for b in sources]
    report = dict(scope='untrusted host pilot, no kernel proof or kernel-cost estimate',
                  cap=a.cap, bound=a.bound, hub=hub, sites=sites,
                  targets=len(targets), sources=len(sources), exclusions=len(matches), factored=a.factored)
    start = time.monotonic()
    try:
        root = d.build(terms)
        nodes = d.reachable(root)
        report.update(status='compiled', states=len(d.memo), nodes=len(nodes),
                      sum_nodes=sum(d.nodes[n][0] == -1 for n in nodes),
                      edges=sum(len(d.nodes[n][1]) for n in nodes), offset=root[0])
        rng = random.Random(0)
        for _ in range(a.samples):
            values = [rng.randrange(0, 15) for _ in range(5*hub)]
            fits = lambda b: all(v >= lo and (not hi or v < hi) for v, (lo, hi) in zip(values, b))
            expected = sum(map(fits, targets))-sum(map(fits, sources))
            if d.evaluate(root, values) != expected:
                raise AssertionError('diagram disagrees with original signed multiset')
        maximum, visited = d.upper(root, lb.box(part))
        report.update(samples_checked=a.samples, root_upper_without_exclusions=maximum,
                      required_max=positive-negative, query_nodes=visited,
                      closes_without_exclusions=maximum <= positive-negative)
        if a.search:
            excluded = [charge.gb.qm.fields(m)[2] for m in matches]
            report['search'] = d.refute_excess(root, lb.box(part), excluded, positive-negative)
            bad = report['search']['counterexample']
            if bad is not None:
                fits = lambda b: all(v >= lo and (not hi or v < hi) for v, (lo, hi) in zip(bad, b))
                assert fits(lb.box(part)) and not any(map(fits, excluded))
                assert sum(map(fits, targets))-sum(map(fits, sources)) > positive-negative
    except BudgetExceeded as exc:
        report.update(status='budget', reason=str(exc), states=len(d.memo), nodes=len(d.nodes)-1)
    report.update(visits=d.visits, cubes=len(d.cubes), seconds=time.monotonic()-start)
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
