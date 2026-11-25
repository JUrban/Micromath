#!/usr/bin/env python3
"""Finite checks for the planned seed/lex/SAT interface, not semantic proofs."""
import importlib.util
import itertools
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('assembly', ROOT / 'prover/four-color/experiment/assembly-survey.py')
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)


def rejects(thunk):
    try:
        thunk()
    except AssertionError:
        return
    raise AssertionError('accepted an invalid seed witness')


# First-occurrence clauses characterize lex minimality under all color renamings.
for length in range(6):
    for word in itertools.product(range(4), repeat=length):
        clauses = all(c == 0 or c - 1 in word[:i] for i, c in enumerate(word))
        lex = word == min(tuple(p[c] for c in word) for p in m.PALETTES)
        assert clauses == lex == (word == m.canonical(word))

graph = {'vertices': 6, 'ring': [0, 1, 2, 3],
         'edges': [(0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (0, 4), (1, 4), (2, 5), (3, 5)]}
inside, families, assignments = m.seed_families(graph)
assert assignments == 12 and inside == [4, 5]
seeds, _ = m.audit_seeds(graph, inside, families)
formula = m.old.full.check.CNF()
selectors = [[formula.var() for _ in range(4)] for _ in graph['ring']]
m.family_clauses(formula, selectors, families)
direct = set()
for word in itertools.product(range(4), repeat=4):
    if any(word[a] == word[b] for a, b in graph['edges'] if a < 4 and b < 4):
        continue
    extends = any(all((word + interior)[a] != (word + interior)[b] for a, b in graph['edges'])
                  for interior in itertools.product(range(4), repeat=2))
    atoms = {selectors[i][c]: word[i] == c for i in range(4) for c in range(4)}
    excluded = any(not any(atoms[lit] for lit in clause) for clause in formula.cs)
    assert extends == excluded
    if extends:
        direct.add(m.canonical(word))
assert direct == seeds

masks, witness = next(iter(families.items()))
rejects(lambda: m.audit_seeds(graph, inside, {masks: (witness[0], witness[0])}))
bad_masks = (masks[0] | (1 << witness[0]), *masks[1:])
rejects(lambda: m.audit_seeds(graph, inside, {bad_masks: witness}))
print('Seed families match exhaustive extension; corrupt witnesses rejected; family clauses and lex clauses agree with finite semantics.')
