#!/usr/bin/env python3
"""Offline Kempe blocks use vertex colors and give checked full-diagram CNFs."""
import importlib.util
import itertools
import random
from pathlib import Path
import tempfile

ROOT=Path(__file__).resolve().parents[1]
s=importlib.util.spec_from_file_location('enumerated',ROOT/'prover/four-color/experiment/enumerated-diagram.py')
m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
# Nontrivial palette closure, coverage, literal deletion, and rejection of
# an over-generalized clause. The short blocks need not share a single repair.
remaining={(0,1,0,1)};targets=[(0,1,2,1),(0,1,2,3)]
cubes,stats=m.blocks.minimize(remaining,targets)
assert stats['blocks']==1 and set(map(len,cubes))=={2}
survivors=m.blocks.palette_closure(remaining)
try:m.blocks.audit(survivors,targets,[cubes[0][1:]])
except AssertionError:pass
else:raise AssertionError('unsafe literal deletion was accepted')
try:m.blocks.minimize(remaining,[(2,3,2,3)])
except AssertionError:pass
else:raise AssertionError('palette image of survivor was blocked')
empty,stats=m.blocks.minimize(set(),targets)
assert empty==[[]] and stats['audit']['covered_targets']==2
# Cross-check the fast audit against both the set implementation and a literal
# row-by-row oracle, including invalid blocks and incomplete covers.
rng=random.Random(20261119)
for _ in range(500):
    width=rng.randrange(1,6)
    words=list(itertools.product(range(4),repeat=width))
    survivors=rng.sample(words,rng.randrange(min(len(words),30)+1))
    targets=rng.sample(words,rng.randrange(1,min(len(words),20)+1))
    cubes=[[(i,rng.randrange(4)) for i in range(width) if rng.randrange(2)]
           for _ in range(rng.randrange(5))]
    def matches(word,cube):return all(word[i]==c for i,c in cube)
    expected=(all(not any(matches(w,cube) for w in survivors) and
                  all(any(matches(w,cube[:k]+cube[k+1:]) for w in survivors)
                      for k in range(len(cube))) for cube in cubes) and
              all(any(matches(w,cube) for cube in cubes) for w in targets))
    for audit in (m.blocks.audit,m.blocks.audit_sets):
        try:audit(survivors,targets,cubes);accepted=True
        except AssertionError:accepted=False
        assert accepted==expected,(audit.__name__,survivors,targets,cubes)
for _ in range(50):
    words=list(itertools.product(range(4),repeat=4))
    remaining=rng.sample(words,rng.randrange(5))
    survivors=m.blocks.palette_closure(remaining)
    targets=sorted(set(words)-set(survivors))
    if targets:
        cubes,_=m.blocks.minimize(remaining,targets)
        m.blocks.audit_sets(survivors,targets,cubes)
# Exhaustively check all one-hot bit assignments, including zero/multiple
# colors, on a contracted triangle. Lex picks (0,0,1) from its palette orbit.
g={'vertices':3,'contract':[(0,1)],'edges':[(0,1),(0,2),(1,2)],'ring':[]}
f,eq=m.diagram_formula(g,'onehot');accepted=0
for values in itertools.product((False,True),repeat=f.n):
    colors=[[c for c,v in enumerate(row) if values[v-1]] for row in eq]
    expected=colors==[[0],[0],[1]]
    actual=all(any(values[abs(lit)-1]==(lit>0) for lit in clause) for clause in f.cs)
    assert actual==expected
    accepted+=actual
assert accepted==1
# The lex clauses select exactly one representative of every palette orbit,
# even when boundary order differs from vertex-index order.
g={'vertices':5,'contract':[],'edges':[],'ring':[4,2]}
f,eq=m.diagram_formula(g,'onehot');order=m.palette_order(g)
assert order==[0,4,2,1,3]
for colors in itertools.product(range(4),repeat=5):
    values={eq[v][c]:colors[v]==c for v in range(5) for c in range(4)}
    actual=all(any(values[abs(lit)]==(lit>0) for lit in clause) for clause in f.cs)
    renaming={}
    canonical=tuple(renaming.setdefault(colors[v],len(renaming)) for v in order)
    assert actual==(canonical==tuple(colors[v] for v in order))
# Two contracted components must not both be fixed to color 0. Their joining
# ordinary edge requires different colors; the second component stays free.
g={'vertices':4,'contract':[(0,1),(2,3)],'edges':[(0,1),(1,2),(2,3)],'ring':[]}
for encoding in ('hybrid','onehot'):
    f,eq=m.diagram_formula(g,encoding);accepted=0
    for colors in itertools.product(range(4),repeat=4):
        values={eq[v][c]:colors[v]==c for v in range(4) for c in range(4)}
        if encoding=='hybrid':
            values.update({2*v+k+1:bool(colors[v]>>k&1) for v in range(4) for k in range(2)})
        actual=all(any(values[abs(lit)]==(lit>0) for lit in clause) for clause in f.cs)
        expected=colors==(0,0,1,1)
        assert actual==expected
        accepted+=actual
    assert accepted==1
# v0 is not on either contracted edge. The first red edge must now have color
# 1, while the second may have color 0 or 2. No red edge is silently fixed to 0.
g={'vertices':5,'contract':[(1,2),(3,4)],'edges':[(0,1),(1,2),(2,3),(3,4)],'ring':[]}
for encoding in ('hybrid','onehot'):
    f,eq=m.diagram_formula(g,encoding);accepted=[]
    for colors in itertools.product(range(4),repeat=5):
        values={eq[v][c]:colors[v]==c for v in range(5) for c in range(4)}
        if encoding=='hybrid':values.update({2*v+k+1:bool(colors[v]>>k&1) for v in range(5) for k in range(2)})
        if all(any(values[abs(lit)]==(lit>0) for lit in clause) for clause in f.cs):accepted.append(colors)
    assert accepted==[(0,1,1,0,0),(0,1,1,2,2)],accepted
with tempfile.TemporaryDirectory(dir=m.BASE,prefix='test-enumerated-') as td:
    # A minimized empty survivor set yields an input empty clause and often an
    # empty LRAT. Accept that contradiction, but never an empty proof of SAT.
    cnf=Path(td)/'empty.cnf';proof=Path(td)/'empty.lrat';proof.write_text('')
    cnf.write_text('p cnf 1 1\n0\n')
    assert m.full.survey.check.check_lrat(cnf,proof)['rup_additions']==0
    cnf.write_text('p cnf 1 1\n1 0\n')
    try:m.full.survey.check.check_lrat(cnf,proof)
    except AssertionError:pass
    else:raise AssertionError('empty proof of satisfiable input accepted')
    r=m.trial('cf002',Path(td)/'cf002.json',True)
    assert r['minimization']['blocks']==1 and r['minimization']['literal_count']==0
    assert r['result']=='UNSAT' and 'challenge proven' in r['micromath']['check']['log']
    for name in ('cf001','cf006'):
        for encoding,per_vertex in (('hybrid',6),('onehot',4)):
            results={}
            for mode in ('exact','minimized'):
                analyze=Path(td)/'core-analysis' if (name,encoding,mode)==('cf006','onehot','minimized') else None
                r=m.trial(name,Path(td)/(name+'-'+mode+'-'+encoding+'.json'),True,mode,encoding,analysis_dir=analyze);results[mode]=r
                if analyze is not None:
                    a=r['dependency_analysis']
                    assert a['blocks']['needed']['count']<=a['blocks']['all']['count']
                    assert a['micromath']['check']['log'].strip()=='challenge proven'
                    assert (analyze/'blocks.csv').exists()
                assert r['result']=='UNSAT' and not r.get('checks_pending')
                assert r['theory']['uncovered']==0
                assert r['encoding']['variables']==per_vertex*r['encoding']['vertices']
                assert 'challenge proven' in r['micromath']['check']['log']
                assert r['lrat']['rup_additions']>0
            assert results['exact']['encoding']['kempe_blocks']>0
            assert results['minimized']['minimization']['blocks']<results['exact']['encoding']['clauses']
print('Offline enumeration, vertex-color CNF, LRAT and independent Micromath checks passed.')
