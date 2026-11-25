#!/usr/bin/env python3
"""One fixed exterior swap argument, its minimal premises, and exact distances.

The interior is used only for the final extension witness. No survivor-family
union justifies deleting a premise. Generic Kempe soundness is not kernel-proved.
"""
import argparse
from collections import Counter,deque
import importlib.util
import itertools
import json
from pathlib import Path
import subprocess
import tempfile

HERE=Path(__file__).parent
ROOT=HERE.parents[2]
BASE=ROOT/'build/four-color'


def load(name):
    s=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m


def extension(graph,word,contract=False):
    colors=dict(zip(graph['ring'],word));free=set(range(graph['vertices']))-colors.keys()
    a,b=graph['contract'][0];adj=[set() for _ in range(graph['vertices'])]
    for u,v in graph['edges']:
        if contract and {u,v}=={a,b}:continue
        adj[u].add(v);adj[v].add(u)
    def visit():
        if not free:return colors.copy()
        choices={v:set(range(4))-{colors[u] for u in adj[v] if u in colors} for v in free}
        if contract:
            for v,u in ((a,b),(b,a)):
                if v in choices and u in colors:choices[v]&={colors[u]}
        v=min(free,key=lambda v:(len(choices[v]),v));free.remove(v)
        for c in sorted(choices[v]):
            colors[v]=c;result=visit()
            if result:free.add(v);colors.pop(v);return result
        colors.pop(v,None);free.add(v);return None
    return visit()


def canonical(word):
    names={};return tuple(names.setdefault(c,len(names)) for c in word)


def exact_histogram(graph,outside):
    """Independent Python oracle; computes extension predicates directly."""
    n=len(graph['ring']);adj=[set() for _ in range(n)]
    for a,b in outside:adj[a].add(b);adj[b].add(a)
    states=[];word=[]
    def visit(maximum):
        v=len(word)
        if v==n:states.append(tuple(word));return
        banned={word[u] for u in adj[v] if u<v}
        for c in range(min(3,maximum+1)+1):
            if c not in banned:word.append(c);visit(max(maximum,c));word.pop()
    visit(-1);distance={};todo=deque();source=[]
    for word in states:
        if extension(graph,word):distance[word]=0;todo.append(word)
        if extension(graph,word,True):source.append(word)
    moves=load('draw-shortest-swaps').neighbors
    while todo:
        word=todo.popleft()
        for after,_,_ in moves(word,outside):
            next=canonical(after)
            if next not in distance:distance[next]=distance[word]+1;todo.append(next)
    return states,distance,Counter(distance.get(word,-1) for word in source)


def argument(graph,outside,example):
    n=len(graph['ring']);permutations=[list(range(4)) for _ in range(n)];required=[15]*n;steps=[]
    current=tuple(example['before']);moves=load('draw-shortest-swaps').neighbors
    def require(v,mask):required[v]&=sum(1<<c for c in range(4) if mask>>permutations[v][c]&1)
    for step in example['steps']:
        after=tuple(step['after']);a,b=step['colors'];component=set(step['component'])
        assert (after,(a,b),sorted(component)) in list(moves(current,outside))
        frontier={v for x,y in outside for u,v in ((x,y),(y,x)) if u in component and v not in component}
        for v in component:require(v,(1<<a)|(1<<b))
        for v in frontier:require(v,15^((1<<a)|(1<<b)))
        # Proper colors on a connected induced subgraph plus this frontier
        # condition certify exactly one whole bichromatic component.
        reached={min(component)}
        while True:
            more=reached|{v for x,y in outside for u,v in ((x,y),(y,x)) if u in reached and v in component}
            if more==reached:break
            reached=more
        assert reached==component
        for v in component:permutations[v]=[a+b-c if c in (a,b) else c for c in permutations[v]]
        steps.append(dict(step,frontier=sorted(frontier)))
        current=after
    interior=extension(graph,current);assert interior
    ring=set(graph['ring']);target=[15]*n;pos={v:i for i,v in enumerate(graph['ring'])}
    for a,b in graph['edges']:
        for u,v in ((a,b),(b,a)):
            if u in ring and v not in ring:target[pos[u]]&=~(1<<interior[v])
    for v,mask in enumerate(target):require(v,mask)
    assert all(mask>>example['before'][v]&1 for v,mask in enumerate(required))
    return {'required_initial_masks':required,'steps':steps,'target_masks':target,
            'interior_witness':{v:c for v,c in interior.items() if v not in ring}}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--input',type=Path,default=HERE.parent/'figures/cf219-exterior-argument.json')
    p.add_argument('--output',type=Path,default=BASE/'cf219-exterior-argument')
    p.add_argument('--kernel',action='store_true');args=p.parse_args();args.output.mkdir(parents=True,exist_ok=False)
    record=json.loads(args.input.read_text())
    graph=record.get('graph')
    if graph is None:
        graph=json.loads((BASE/'cf219-separators-final/theory-inputs.json').read_text())['graph']
    ring=graph['ring'];pos={v:i for i,v in enumerate(ring)};n=len(ring)
    if 'outside_index_edges' in record:
        outside=[tuple(e) for e in record['outside_index_edges']]
    else:
        outside=sorted({tuple(sorted((i,(i+1)%n))) for i in range(n)}|
                       {tuple(sorted((pos[a],pos[b]))) for a,b in record['exterior_edges']})
    states,dist,hist=exact_histogram(graph,outside)
    recorded_histogram=record.get('exact_histogram',record.get('histogram'))
    assert dict(hist)=={int(k):v for k,v in recorded_histogram.items()}
    assert dist[canonical(record['example']['before'])]==record['example']['minimum_swaps']
    fixed=argument(graph,outside,record['example'])
    report={'scope':'One fixed argument for a specified exterior; not a proof covering every cf219 exterior.',
            'graph':graph,'outside_index_edges':outside,'example':record['example'],
            'exact_histogram':dict(sorted(hist.items())),**fixed}
    with tempfile.TemporaryDirectory(prefix='exterior-argument-',dir=BASE) as td:
        d=Path(td);g=d/'graph';masks=d/'masks';prefix=d/'premises'
        g.write_text(f'FC-GRAPH 1 {n} {n} {len(outside)}\n'+' '.join(map(str,range(n)))+'\n'+'\n'.join(f'{a} {b}' for a,b in outside)+'\n')
        masks.write_text(' '.join(map(str,fixed['required_initial_masks']))+'\n')
        run=subprocess.run([BASE/'minimize-witness',g,masks,prefix],text=True,capture_output=True,check=True)
        minimal=json.loads(run.stdout);report['minimization']=minimal
        # An independent finite check that the minimized premises preserve THIS
        # argument, including colors that are not lex representatives.
        covered=0
        for word in states:
            for palette in itertools.permutations(range(4)):
                c=tuple(palette[x] for x in word)
                if all(mask>>x&1 for mask,x in zip(minimal['masks'],c)):
                    covered+=1
                    assert all(mask>>x&1 for mask,x in zip(fixed['required_initial_masks'],c))
        assert covered;report['covered_labelled_exterior_colorings']=covered
        replay=load('symbolic-replay');report['premise_LRAT']=replay.survey.prove_cnf(prefix)
        if args.kernel:
            base=d/'bool.umd';replay.measured([ROOT/'build-axioms','--fragment','bool',base])
            report['premise_micromath']=replay.replay(prefix,base)
    (args.output/'argument.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'histogram':report['exact_histogram'],'minimum_swaps':record['example']['minimum_swaps'],
                      'required_masks':fixed['required_initial_masks'],'minimal_masks':minimal['masks'],
                      'covered_colorings':covered,'LRAT':report['premise_LRAT']},indent=2))


if __name__=='__main__':main()
