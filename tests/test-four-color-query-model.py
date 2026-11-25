"""Finite-model checks of the admitted query contract; NOT kernel proof evidence.

Check all strict partial orders on three values and all leaf-validity masks.
Invalid leaf endpoints are deliberately arbitrary. Include counterexamples
showing why each semantic requirement must remain in the contract.
"""
from itertools import product

U = range(3)
PAIRS = tuple(product(U, repeat=2))
LISTS = [()] + [xs for n in range(1, 4) for xs in product(U, repeat=n)]
SHORT = [xs for xs in LISTS if len(xs) <= 2]
PARTS = [xs for xs in LISTS if len(xs) <= 1]


def properties(relation, leaves):
    return (all(not flag or (lo == x and hi == x) for x, (flag, lo, hi) in enumerate(leaves)),
            all((x, x) not in relation for x in U),
            all((x, z) in relation for x, y, z in product(U, repeat=3)
                if (x, y) in relation and (y, z) in relation))


def summary(xs, relation, leaves):
    if not xs:
        return False, 0, 0
    good, lo, hi = leaves[xs[0]]
    for x in xs[1:]:
        valid, first, last = leaves[x]
        good = good and valid and (hi, first) in relation
        hi = last
    return good, lo, hi


def intersection(a, b):
    return sum(x in b for x in a)  # multiplicities on the LEFT only


models = checks = 0
for bits in range(1 << len(PAIRS)):
    relation = {p for i, p in enumerate(PAIRS) if bits & (1 << i)}
    for mask in range(8):
        leaves = [(True, x, x) if mask & (1 << x) else (False, (x+1) % 3, (x+2) % 3) for x in U]
        if not all(properties(relation, leaves)):
            continue
        models += 1
        summaries = {xs: summary(xs, relation, leaves) for xs in LISTS}
        for xs in LISTS:
            good, lo, hi = summaries[xs]
            for x in U:
                if good and ((x, lo) in relation or (hi, x) in relation):
                    assert xs.count(x) == 0
                if good and x in xs:
                    assert xs.count(x) == 1
                checks += 2
        for a, b in product(SHORT, repeat=2):
            ga, la, ha = summaries[a]
            gb, lb, hb = summaries[b]
            if ga and gb and ((ha, lb) in relation or (hb, la) in relation):
                assert intersection(a, b) == 0
            checks += 1
        for a, b, c in product(SHORT, PARTS, PARTS):
            if summaries[b+c][0]:
                assert intersection(a, b+c) == intersection(a, b) + intersection(a, c)
            checks += 1
assert models == 19 * 8, models

# Dropping faithfulness would erase an actually present value using false bounds.
relation = {(a, b) for a, b in PAIRS if a < b}
leaves = [(True, 2-x, 2-x) for x in U]
assert properties(relation, leaves) == (False, True, True)
good, lo, hi = summary((0,), relation, leaves)
assert good and (0, lo) in relation and (0,).count(0) != 0
for lo, hi in ((0, 1), (1, 0)):
    leaves = [(True, lo, hi), (True, 1, 1), (True, 2, 2)]
    assert not properties(relation, leaves)[0]  # both endpoints matter

# Reflexivity licenses duplicate entries even with faithful leaves.
leaves = [(True, x, x) for x in U]
relation = {(0, 0)}
assert properties(relation, leaves) == (True, False, True)
assert summary((0, 0), relation, leaves)[0] and (0, 0).count(0) != 1

# Local adjacent comparisons alone are insufficient: a cyclic comparator
# wrongly says the last value is below the first, excluding a present value.
relation = {(0, 1), (1, 2), (2, 0)}
assert properties(relation, leaves) == (True, True, False)
good, lo, hi = summary((0, 1, 2), relation, leaves)
assert good and (hi, 0) in relation and (0, 1, 2).count(0) != 0
print(f'Summary query contract: {models} finite models / {checks} query checks; '
      'unfaithful endpoints, reflexivity and nontransitivity counterexamples verified')
