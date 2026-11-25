#!/usr/bin/env python3
"""Dependency slicing must retain a replayable core, not every listed hint."""
import importlib.util
import itertools
from pathlib import Path
import tempfile

ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('core',ROOT/'prover/four-color/experiment/lrat-core.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)

# Irrelevant unit before the contradiction, a satisfied hint, trailing hints,
# an unrelated learned clause, and deletion of an ancestor after its use.
with tempfile.TemporaryDirectory(dir=ROOT/'build/four-color',prefix='test-core-') as td:
    d=Path(td);cnf=d/'input.cnf';lrat=d/'input.lrat'
    cnf.write_text('p cnf 3 5\n1 0\n-1 2 0\n-2 0\n3 0\n1 3 0\n')
    lrat.write_text('6 3 0 4 0\n7 2 0 6 1 5 2 0\n8 d 1 2 0\n9 0 7 3 6 0\n')
    r=m.analyze(cnf,lrat,None,d/'out')
    assert r['raw_ancestor_inputs']==5 and r['needed_inputs']==3,r
    assert r['learned_clauses']==3 and r['needed_additions']==2
    assert m.checker.check_lrat(d/'out/core.coverage.cnf',d/'out/core.lrat')['rup_additions']==2
    assert m.rup_reasons([1,-1],[1],{1:[3]})==[]
    for hints,db in (([2],{1:[1]}),([-1],{1:[1]}),([1],{1:[1,2]}),([1],{1:[1]})):
        try:m.rup_reasons([],hints,db)
        except AssertionError:pass
        else:raise AssertionError('invalid RUP accepted')
    cnf.write_text('p cnf 1 2\n1 0\n0\n');lrat.write_text('')
    r=m.analyze(cnf,lrat,None,d/'empty')
    assert r['needed_inputs']==1 and r['needed_additions']==0
    cnf.write_text('p cnf 16 3\n-1 -6 -9 -14 0\n-1 -6 -9 -15 0\n0\n')
    metadata={'ring':[0,1,2,3],'edges':[(0,1),(1,2),(2,3),(3,0)],'base_clauses':0,
              'color_encoding':'onehot','block_mode':'minimized','initial_boundary':[[0,1,0,1]]}
    r=m.analyze(cnf,lrat,metadata,d/'types')
    assert dict(r['blocks']['all']['types'])=={'direct-only':1,'Kempe-only':1,'mixed':1}
    assert dict(r['blocks']['needed']['types'])=={'mixed':1}

# Exhaustive row enumeration independently checks the cycle DP.
for width in range(3,6):
    words=[w for w in itertools.product(range(4),repeat=width)
           if all(w[i]!=w[(i+1)%width] for i in range(width))]
    for fixed in itertools.product((None,0,1),repeat=width):
        cube=[(i,c) for i,c in enumerate(fixed) if c is not None]
        expected=sum(all(w[i]==c for i,c in cube) for w in words)
        assert m.cycle_count(width,cube)==expected,(width,cube)
print('LRAT core slicing, deleted ancestors, irrelevant hints, tautologies, empty input and cycle counts passed.')
