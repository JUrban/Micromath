#!/usr/bin/env python3
"""Exact exterior-swap distances and fixed-argument premise regression."""
import copy
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('argument',ROOT/'prover/four-color/experiment/exterior-argument.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
r=json.loads((ROOT/'prover/four-color/figures/cf219-exterior-argument.json').read_text())
graph=r['graph'];outside=[tuple(e) for e in r['outside_index_edges']]
states,distance,hist=m.exact_histogram(graph,outside)
assert dict(hist)=={0:20,1:59,2:10,3:1}
assert distance[m.canonical(r['example']['before'])]==3
# A boundary word alone does not determine the number of component swaps.
# The same word is repaired in one swap for the bare ring exterior.
word=tuple(r['example']['before']);n=len(word)
assert not m.extension(graph,word)
ring_edges=[(i,(i+1)%n) for i in range(n)]
assert any(m.extension(graph,after) for after,_,_ in
           m.load('draw-shortest-swaps').neighbors(word,ring_edges))
fixed=m.argument(graph,outside,r['example'])
assert fixed['required_initial_masks']==r['required_initial_masks']
bad=copy.deepcopy(r['example']);bad['steps'][0]['component'].pop()
try:m.argument(graph,outside,bad)
except AssertionError:pass
else:raise AssertionError('accepted a non-whole component')
with tempfile.TemporaryDirectory(prefix='test-exterior-',dir=m.BASE) as td:
    d=Path(td);n=len(graph['ring']);g=d/'graph';e=d/'extendable';c=d/'contracted'
    g.write_text(f'FC-GRAPH 1 {n} {n} {len(outside)}\n'+' '.join(map(str,range(n)))+'\n'+'\n'.join(f'{a} {b}' for a,b in outside)+'\n')
    e.write_text(''.join(''.join(map(str,w))+'\n' for w in states if m.extension(graph,w)))
    c.write_text(''.join(''.join(map(str,w))+'\n' for w in states if m.extension(graph,w,True)))
    subprocess.run([m.BASE/'shortest-swaps','--exterior',g,e,c,d/'shortest.json','10'],capture_output=True,text=True,check=True)
    answer=json.loads((d/'shortest.json').read_text())
    assert answer['histogram']=={'0':20,'1':59,'2':10,'3':1}
    masks=d/'masks';masks.write_text(' '.join(map(str,fixed['required_initial_masks'])))
    result=subprocess.run([m.BASE/'minimize-witness',g,masks,d/'proof'],capture_output=True,text=True,check=True)
    minimal=json.loads(result.stdout)
    assert minimal['masks']==r['minimization']['masks']
    assert sum(4-x.bit_count() for x in minimal['masks'])==18
    # Every removal must preserve the same recorded requirements; test all
    # palettes, not just representative assignments.
    for w in states:
        for palette in m.itertools.permutations(range(4)):
            colors=[palette[x] for x in w]
            if all(mask>>x&1 for mask,x in zip(minimal['masks'],colors)):
                assert all(mask>>x&1 for mask,x in zip(fixed['required_initial_masks'],colors))
print('Exact exterior histogram agrees across C++/Python; fixed sequence and minimized premises checked; partial component rejected.')
