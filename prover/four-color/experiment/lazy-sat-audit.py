#!/usr/bin/env python3
"""Independent dual-Horn propagation and dependency slicing for lazy-sat CNF.
This checks the propositional consequence, not the Kempe meaning of its clauses.
"""
from collections import deque
import json
from pathlib import Path
import sys


def audit(path):
    clauses = []
    targets = []
    heads = []
    remaining = []
    uses = {}
    queue = deque()
    reason = {}
    goal = None
    with Path(path).open() as f:
        for line in f:
            xs = list(map(int, line.split()))
            assert xs and xs[-1] == 0 and all(xs[:-1])
            xs.pop()
            negative = [-x for x in xs if x < 0]
            positive = [x for x in xs if x > 0]
            assert len(negative) <= 1 and len(set(xs)) == len(xs)
            i = len(clauses)
            clauses.append(xs)
            targets.append(positive)
            heads.append(negative[0] if negative else None)
            remaining.append(len(positive))
            for v in positive:
                uses.setdefault(v, []).append(i)
            if not negative:
                assert goal is None
                goal = i
            elif not positive and negative[0] not in reason:
                reason[negative[0]] = i
                queue.append(negative[0])
    assert goal is not None
    while queue:
        v = queue.popleft()
        for i in uses.get(v, ()):
            remaining[i] -= 1
            if remaining[i] == 0 and heads[i] is not None and heads[i] not in reason:
                reason[heads[i]] = i
                queue.append(heads[i])
    result = {'result': 'UNSAT' if remaining[goal] == 0 else 'SAT',
              'clauses': len(clauses), 'states_forced_false': len(reason)}
    if result['result'] == 'UNSAT':
        needed = {goal}
        pending = list(targets[goal])
        while pending:
            v = pending.pop()
            i = reason[v]
            if i not in needed:
                needed.add(i)
                pending.extend(targets[i])
        result.update(needed_clauses=len(needed),
                      needed_cuts=sum(heads[i] is not None and bool(targets[i]) for i in needed),
                      needed_literals=sum(len(clauses[i]) for i in needed))
        # The generated base units precede the sole all-positive goal clause.
        # Every subsequent line is one semantic Kempe cut/witness record.
        result['needed_witness_lines'] = sorted(i-goal for i in needed if i > goal)
    return result

if __name__ == '__main__':
    result = audit(sys.argv[1])
    if len(sys.argv) > 2:
        Path(sys.argv[2]).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k != 'needed_witness_lines'}))
