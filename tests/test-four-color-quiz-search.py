"""Compare native proposal selection against the Python search on real boxes."""
import importlib.util
import os
from pathlib import Path
import random

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('typed', ROOT / 'prover/four-color/experiment/typed-presentation-input.py')
typed = importlib.util.module_from_spec(spec)
spec.loader.exec_module(typed)
g = typed.g
catalog = g.catalog_quizzes(ROOT / 'build/four-color/reference/configurations.v')
assert catalog.native is not None, 'build/four-color/quiz-search.so must be built'
randomizer = random.Random(401)
checked = 0
navigation_checked = 0
native = g.qm.module('quiz-search')
navigation = catalog.native.library.um_quiz_navigation
navigation.argtypes = [native.Pointer, native.Integer, native.Pointer, native.Pointer, native.Pointer]
navigation.restype = None


def compare_navigation(box, n):
    global navigation_checked
    intervals = native.integers(bound for interval in box for bound in interval)
    degrees, left, right = ((native.Integer * (20*n))() for _ in range(3))
    navigation(intervals, n, degrees, left, right)
    for kind in range(20):
        for sector in range(n):
            z = kind, sector
            index = kind*n + sector
            assert degrees[index] == g.qm.degree(box,n,z), (n,box,z,'degree')
            for flag, steps in ((True,left),(False,right)):
                assert divmod(steps[index],n) == g.qm.step(box,n,z,flag), (n,box,z,flag)
            navigation_checked += 1


def compare(box, n):
    global checked
    compare_navigation(box,n)
    native = catalog.uncached_match(box, n)
    search = catalog.native
    catalog.native = None
    try:
        python = catalog.uncached_match(box, n)
    finally:
        catalog.native = search
    assert native == python, (n, box)
    checked += 1


for degree in range(5, 12):
    tree = typed.read_reference(ROOT / f'build/four-color/reference/present{degree}.v')
    nodes = list(typed.walk(tree))
    for node in randomizer.sample(nodes, min(12, len(nodes))):
        compare(g.lb.box(node['part']), degree)
for case in (g.qm.first_case(), g.qm.inner_root_case(), g.qm.rotated_root_case()):
    _, n, box, _ = g.qm.fields(case)
    for sparse in ('', '1'):
        os.environ['UM4CT_SPARSE_MATCHES'] = sparse
        compare(box, n)
        compare([(lo, 0) for lo, hi in box], n)
        compare([(0, 0)] * len(box), n)
# Audit navigation outside the reference degrees and at every inner/fan edge.
for n in range(2,15):
    for spoke in (0,4,5,6,7,8,9,11):
        box = [(spoke,spoke+1)] * (5*n)
        compare_navigation(box,n)
        if n == 14 and spoke == 8:compare(box,n)
    for _ in range(12):
        box = [(lo,randomizer.choice((0,lo+1,lo+2)))
               for lo in (randomizer.randrange(13) for _ in range(5*n))]
        compare_navigation(box,n)
    compare_navigation([(2**31-1,0)]*(5*n),n)
print(f'Native and Python searches selected identical witnesses for {checked} reference and endpoint boxes; '
      f'{navigation_checked} navigation locations agreed.')
