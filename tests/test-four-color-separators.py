#!/usr/bin/env python3
"""Exhaustive small-graph oracle for separator classification and witnesses."""
import importlib.util
import itertools
import json
from pathlib import Path
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'build/four-color'
spec=importlib.util.spec_from_file_location('survey',ROOT/'prover/four-color/experiment/separator-survey.py')
survey=importlib.util.module_from_spec(spec);spec.loader.exec_module(survey)
g={'vertices':6,'ring':[2,3,4,5],'contract':[(0,1)],
   'edges':[(0,1),(2,3),(3,4),(4,5),(2,5),(0,2),(0,3),(0,4),(1,2),(1,4),(1,5)]}
patterns=[{}, {2:0,3:1,4:0,5:1}, {0:2,2:0,3:1,4:0,5:1},
          {2:0,3:1,4:2,5:1}, {0:0,2:0}]
clauses=[[-4*v-c-1 for v,c in p.items()] for p in patterns]
models=[c for c in itertools.product(range(4),repeat=g['vertices'])
        if c[0]==c[1] and all(c[a]!=c[b] for a,b in g['edges'] if (a,b)!=(0,1))]


def direct_component_repair(colors):
    adj=[set() for _ in colors]
    for a,b in g['edges']:
        if (a,b)!=(0,1):adj[a].add(b);adj[b].add(a)
    for root,other in ((0,1),(1,0)):
        for second in range(4):
            if second==colors[root]:continue
            reached={root};todo=[root]
            while todo:
                for v in adj[todo.pop()]:
                    if colors[v] in (colors[root],second) and v not in reached:
                        reached.add(v);todo.append(v)
            if other not in reached and not reached.intersection(g['ring']):return True
    return False


with tempfile.TemporaryDirectory(prefix='separator-test-',dir=BASE) as td:
    d=Path(td);graph=d/'graph';cnf=d/'input.cnf';prefix=d/'result'
    graph.write_text(f'FC-GRAPH 1 6 4 {len(g["edges"])}\n2 3 4 5\n'+'\n'.join(f'{a} {b}' for a,b in g['edges'])+'\n')
    cnf.write_text(f'p cnf 24 {len(clauses)}\n'+'\n'.join(' '.join(map(str,c))+' 0' for c in clauses)+'\n')
    p=subprocess.run([BASE/'classify-separators',graph,cnf,'0','0','1',prefix,'10'],text=True,capture_output=True,check=True)
    witnesses=json.loads(Path(str(prefix)+'.witnesses.json').read_text())['witnesses']
    rows=[json.loads(line) for line in Path(str(prefix)+'.classification.jsonl').read_text().splitlines()]
    for w in witnesses:survey.audit_witness(g,w)
    for colors in models:
        assert any(survey.applies(w,colors) for w in witnesses)==direct_component_repair(colors)
    kinds=[]
    for pattern,row in zip(patterns,rows):
        completions=[c for c in models if all(c[v]==color for v,color in pattern.items())]
        repairs=[direct_component_repair(c) for c in completions]
        kind=('structural' if not completions else 'separation-only' if all(repairs)
              else 'mixed' if any(repairs) else 'other-only')
        assert kind==row['kind'],(pattern,kind,row)
        kinds.append(kind)
        if kind=='separation-only':
            common=any(all(survey.applies(w,c) for c in completions) for w in witnesses)
            assert (row['uniform_witness']>=0)==common
        if 'separation_model' in row:
            survey.audit_model(g,clauses[row['clause_id']-1],row['separation_model'])
            assert survey.applies(witnesses[row['separation_witness']],row['separation_model'])
        if 'other_model' in row:
            survey.audit_model(g,clauses[row['clause_id']-1],row['other_model'])
            assert not direct_component_repair(row['other_model'])
    assert kinds==['mixed','separation-only','separation-only','other-only','structural']
    # An omitted frontier vertex must never silently weaken the color premises.
    bad=dict(witnesses[0],separator=witnesses[0]['separator'][1:])
    try:survey.audit_witness(g,bad)
    except AssertionError:pass
    else:raise AssertionError('accepted incomplete separator')
    bad=dict(witnesses[0],clause=witnesses[0]['clause'][1:])
    try:survey.audit_witness(g,bad)
    except AssertionError:pass
    else:raise AssertionError('accepted incomplete separator clause')
    # Reversing the selected edge must preserve the mathematical classification.
    reverse=d/'reverse'
    subprocess.run([BASE/'classify-separators',graph,cnf,'0','1','0',reverse,'10'],text=True,capture_output=True,check=True)
    reverse_rows=[json.loads(line) for line in Path(str(reverse)+'.classification.jsonl').read_text().splitlines()]
    assert [r['kind'] for r in reverse_rows]==kinds
print('Separator classification matches exhaustive coloring/component oracle; negative witnesses rejected.')
