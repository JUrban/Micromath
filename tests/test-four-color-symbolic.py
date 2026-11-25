#!/usr/bin/env python3
"""Symbolic producer checks; enumeration is confined to the independent audit."""
import importlib.util
import itertools
import json
from pathlib import Path
import tempfile
ROOT=Path(__file__).resolve().parents[1];BASE=ROOT/'build/four-color'
spec=importlib.util.spec_from_file_location('survey',ROOT/'prover/four-color/experiment/symbolic-survey.py')
survey=importlib.util.module_from_spec(spec);spec.loader.exec_module(survey);check=survey.check

def rejected(fn):
    try:fn()
    except AssertionError:return
    raise AssertionError('malformed witness accepted')

with tempfile.TemporaryDirectory(prefix='symbolic-test-',dir=BASE) as td:
    d=Path(td)
    report=survey.survey(d/'report.json')
    assert [x['canonical_boundary_states'] for x in report['colorings']]==[18435,18435]
    assert all(x['patterns_tried']<x['total_patterns'] for x in report['kempe'])
    graph,_=survey.graph_fixture(d);n,ring,edges=check.read_graph(graph)
    prefix=d/'colors';row=json.loads(survey.run([BASE/'color-cubes',graph,prefix]))
    boxes=check.check_cubes(graph,d/'colors.cubes',d/'colors.coverage.cnf')
    # Pick an actual extension from a generated family; verify the SAT lex
    # formula accepts exactly one of its 24 palette permutations.
    colors=list(map(int,(d/'colors.cubes').read_text().splitlines()[1].split('|')[0].split()[1:]))
    inside=[v for v in range(n) if v not in ring]
    b=next(iter(survey.projected_states(graph,boxes[:1])));assignment=dict(zip(ring,b));assignment.update(zip(inside,colors))
    _,clauses=check.read_cnf(d/'colors.initial.cnf');accepted=0
    for perm in itertools.permutations(range(4)):
        c=[perm[assignment[v]] for v in range(n)];values={}
        for v in range(n):
            for k in range(2):values[2*v+k+1]=bool(c[v]>>k&1)
            for k in range(4):values[2*n+4*v+k+1]=c[v]==k
        accepted+=all(any(values[abs(l)]==(l>0) for l in cl) for cl in clauses)
    assert accepted==1
    lines=(d/'colors.cubes').read_text().splitlines();left,right=lines[1].split('|');allowed=right.split();allowed[0]=str(int(allowed[0])^1);lines[1]=left+'| '+' '.join(allowed);(d/'bad.cubes').write_text('\n'.join(lines)+'\n')
    rejected(lambda:check.check_cubes(graph,d/'bad.cubes',d/'colors.coverage.cnf'))
    prefix=d/'case';r=json.loads(survey.run([BASE/'symbolic-kempe',graph,'01010101020213',3,prefix]));assert r['result']=='COVERED'
    lines=(d/'case.witness').read_text().splitlines();parts=lines[1].split();parts[2:]=['0']*n;lines[1]=' '.join(parts);(d/'bad.witness').write_text('\n'.join(lines)+'\n')
    rejected(lambda:check.check_kempe(graph,d/'bad.witness',d/'case.coverage.cnf'))
    # A grouping that cannot repair this source must return a real unsupported
    # matching. Independently refute its switching CNF with the matching fixed.
    prefix=d/'negative';r=json.loads(survey.run([BASE/'symbolic-kempe',graph,'01010101020213',1,prefix]));assert r['result']=='UNCOVERED'
    source=list(map(int,'01010101020213'));trace=[source[13-i]^source[(12-i)%14] for i in range(14)];active=[i for i,x in enumerate(trace) if x!=1]
    chords=[(a,b) for i,a in enumerate(active) for j,b in enumerate(active) if i<j and (j-i)%2]
    last=(d/'negative.witness').read_text().splitlines()[-1].split();assert last[0]=='uncovered';xs=list(map(int,last[1:]));pairs=list(zip(xs[::2],xs[1::2]));assert tuple(pairs) in list(survey.pairings(active))
    nv,clauses=check.read_cnf(d/'negative.switch.cnf');clauses += [[2*n+14+chords.index(pair)+1] for pair in pairs]
    cnf=d/'negative.coverage.cnf';cnf.write_text(f'p cnf {nv} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses))
    survey.prove_cnf(prefix)
print('Symbolic cf110: projected families match bulk exactly; lex orbit, Kempe coverage, independent RUP replay, uncovered pattern and malformed witnesses checked.')
