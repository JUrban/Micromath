"""Ground EUF consistency, independently for each conflict; no Micromath code."""
from collections import deque
from dataclasses import dataclass
from primo import Error


@dataclass
class Result:
    contradiction: bool
    terms: int = 0
    assumption_merges: int = 0
    congruence_merges: int = 0
    witness: object = None


def check(problem, conflict):
    positive, negative, needed = [], [], set()
    for index, literal in enumerate(conflict.literals):
        if literal.atom is None:
            if not literal.positive:
                return Result(True, witness=literal)
        else:
            if literal.positive:
                positive.append((index, literal))
            else:
                negative.append(literal)
            needed.update(literal.atom)
    todo = list(needed)
    while todo:
        for arg in problem.terms[todo.pop()].arguments:
            if arg not in needed:
                needed.add(arg)
                todo.append(arg)
    ordered = sorted(needed)
    parent = {t: t for t in ordered}
    size = dict.fromkeys(ordered, 1)
    uses = {t: set() for t in ordered}
    signatures, table = {}, {}

    def find(t):
        while parent[t] != t:
            parent[t] = parent[parent[t]]
            t = parent[t]
        return t

    def signature(t):
        term = problem.terms[t]
        return term.function, tuple(find(arg) for arg in term.arguments)

    for t in ordered:
        for arg in problem.terms[t].arguments:
            uses[arg].add(t)
        signatures[t] = key = signature(t)
        table[key] = t  # structurally identical terms have already been interned
    pending = deque((a, b, index) for index, literal in positive for a, b in [literal.atom])
    result = Result(False, len(needed))
    while pending:
        original_a, original_b, assumption = pending.popleft()
        a, b = find(original_a), find(original_b)
        if a == b:
            continue
        if size[a] < size[b]:
            a, b = b, a
        # Only parents mentioning the smaller class need new signatures.
        affected = sorted(uses[b])
        for t in affected:
            key = signatures[t]
            if table.get(key) == t:
                del table[key]
        parent[b] = a
        size[a] += size.pop(b)
        uses[a].update(uses.pop(b))
        if assumption is None:
            result.congruence_merges += 1
        else:
            result.assumption_merges += 1
        for t in affected:
            signatures[t] = key = signature(t)
            other = table.setdefault(key, t)
            if other != t:
                pending.append((t, other, None))
    for literal in negative:
        a, b = literal.atom
        if find(a) == find(b):
            result.contradiction = True
            result.witness = literal
            break
    return result


def verify(problem):
    results = []
    for index, conflict in enumerate(problem.conflicts, 1):
        result = check(problem, conflict)
        if not result.contradiction:
            raise Error(f'{problem.path}:{conflict.line}: conflict {index} is consistent under congruence closure')
        results.append(result)
    return results
