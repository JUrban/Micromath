"""Offline degree-generic/scoped importer tests; no kernel facts are supplied."""
import importlib.util
from pathlib import Path
import tempfile

ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('census',ROOT/'prover/four-color/experiment/presentation-census.py')
c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
p=c.typed

def source(n,body):
    return f'Lemma exclude{n} : excluded_arity {n}.\nProof.\nPresentation red.\n{body}\nQed.\n'

with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)/'source.v'
    for n in range(5,12):
        path.write_text(source(n,f'Pcase A: s[{n}] <= 5.\nReducible.\nSimilar to A[0].'))
        root=p.read_reference(path)
        assert len(root['part'])==n
        assert root['right']['labels']['A'] is root['left']
        row=c.census(path)
        assert row['commands']==3 and row['degree']==n
        assert row['similar_dependencies'][0]['target_line']==root['left']['line']
        # A Similar node uses the same compiled interface for every degree.
        # Build only the leaf with a deliberately unavailable label: no search
        # or admitted terminal may silently close that missing dependency.
        try:p.build_case(root['right'],[])
        except ValueError as e:assert 'external label needs its proof' in str(e)
        else:raise AssertionError('unproved external label accepted')
        # Check the produced header without performing expensive terminal search.
        # An identity-label node must fail above; a tiny hubcap uses real bound
        # search and is left to the kernel integration test, not mocked here.
    invalid=[
        source(5,'Pcase A: s[6] <= 5.\nReducible.\nReducible.'),
        source(5,'Similar to A[0].'),
        source(5,'Pcase A: s[1] <= 5.\nSimilar to A[0].\nReducible.'),
        source(5,'Pcase A: s[1] <= 5.\nReducible.\nSimilar to A[6].'),
        source(5,'Hubcap $[6]<=0 $.'),
        source(5,'Hubcap $[1,2,3]<=0 $.'),
        source(5,'Hubcap $.'),
        source(5,'Pcase: s[1] <= 5.\nReducible.'),
        source(5,'Reducible.\nReducible.'),
        source(5,'Unknown.'),
        source(5,'Reducible.').replace('excluded_arity 5','excluded_arity 6'),
    ]
    for text in invalid:
        path.write_text(text)
        try:p.read_reference(path)
        except ValueError:pass
        else:raise AssertionError(f'invalid input accepted: {text}')
    # Same-spelled labels in sibling subtrees must not escape their lexical scope.
    path.write_text(source(5,'Pcase: s[1] <= 5.\nPcase A: s[2] <= 5.\nReducible.\nSimilar to A[0].\nSimilar to A[0].'))
    try:p.read_reference(path)
    except ValueError:pass
    else:raise AssertionError('escaped label accepted')

reference=ROOT/'build/four-color/reference'
manifest={name:digest for digest,name in (line.split() for line in (ROOT/'prover/four-color/data/reference.sha256').read_text().splitlines())}
expected={5:(49,10,5,10),6:(637,236,21,62),7:(5299,1989,480,181),
          8:(4423,1715,387,110),9:(2807,1015,301,88),10:(865,256,103,74),11:(341,53,27,91)}
checked=0
for n,(commands,caps,matches,similar) in expected.items():
    path=reference/f'present{n}.v'
    if not path.exists():continue  # Optional downloaded reference; never fetch during tests.
    row=c.census(path,manifest[path.name]);checked+=1
    assert row['commands']==commands and row['degree']==n
    assert row['kinds']==dict(split=(commands-1)//2,hubcap=caps,match=matches,similar=similar)
print(f'Presentation import: all seven degrees, rejected bad syntax/scopes; {checked} pinned full sources parsed (not kernel replay).')
