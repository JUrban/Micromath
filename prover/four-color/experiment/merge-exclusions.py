#!/usr/bin/env python3
"""Shorten proved color nogoods, with explicit RUP certificates.

This only uses input clauses: no table-membership unit or semantic admission.
The output contains a derivation for each added clause. Color completeness and
boundary edge inequalities discharge the eliminated coordinate's four cases.
"""
from collections import defaultdict
from pathlib import Path

def augment(cnf, graph, output, reverse=False):
    rows=[]
    for line in Path(cnf).read_text().splitlines():
        if line.startswith('p '):variables=int(line.split()[2])
        elif line and line[0] not in 'c%':rows.append(tuple(map(int,line.split()[:-1])))
    original=len(rows);width=len(graph['ring']);positions={v:i for i,v in enumerate(graph['ring'])}
    onehot={};edges={};active={};known={}
    for id,row in enumerate(rows,1):
        if len(row)==4 and all(x>0 for x in row) and len({(x-1)//4 for x in row})==1:
            onehot[(row[0]-1)//4]=id
        if len(row)==2 and all(x<0 for x in row):edges[frozenset(row)]=id
        if len(row)==width and all(x<0 and (-x-1)//4 in positions for x in row):
            word=[-1]*width
            for x in row:word[positions[(-x-1)//4]]=(-x-1)%4
            if all(c>=0 for c in word):active[tuple(word)]=id;known[tuple(word)]=id
    first=len(active);word_ids=set(active.values());proof=[];passes=0
    order=list(range(width));
    if reverse:order.reverse()
    while True:
        changed=0;passes+=1
        for pos in order:
            groups=defaultdict(dict)
            for word,id in active.items():
                if word[pos]>=0:
                    key=word[:pos]+(-1,)+word[pos+1:];groups[key][word[pos]]=(word,id)
            for key,children in groups.items():
                if key in known:continue
                hints=[];v=graph['ring'][pos]
                for c in range(4):
                    if c in children:hints.append(children[c][1]);continue
                    # This branch is already impossible: a fixed boundary
                    # neighbor has the same color. Its binary input suffices.
                    forbidden=next((edges.get(frozenset((-4*v-c-1,-4*graph['ring'][j]-c-1)))
                                    for j,color in enumerate(key) if color==c and
                                    frozenset((-4*v-c-1,-4*graph['ring'][j]-c-1)) in edges),None)
                    if forbidden is None:break
                    hints.append(forbidden)
                else:
                    row=tuple(-4*graph['ring'][j]-c-1 for j,c in enumerate(key) if c>=0)
                    if not row:continue  # Keep the final contradiction in LRAT proper.
                    id=len(rows)+1;rows.append(row);known[key]=id
                    proof.append(f"{id} {' '.join(map(str,row))} 0 {' '.join(map(str,hints+[onehot[v]]))} 0\n")
                    for word,_ in children.values():active.pop(word,None)
                    active[key]=id;changed+=1
        if not changed:break
    output=Path(output)
    kept=[id for id in range(1,original+1) if id not in word_ids]+sorted(active.values())
    with output.open('w') as f:
        f.write(f'p cnf {variables} {len(kept)}\n')
        for id in kept:f.write(' '.join(map(str,rows[id-1]))+' 0\n')
    return ''.join(proof),kept,len(rows),{'original_clauses':original,'added_clauses':len(proof),'initial_words':first,
                          'remaining_cubes':len(active),'passes':passes,'reverse':reverse,
                          'remaining_literals':sum(sum(c>=0 for c in w) for w in active)}


def remap_lrat(text, inputs, last_prefix):
    """Preserve the solver's inputs and derivations under the original IDs."""
    ids={i+1:old for i,old in enumerate(inputs)}
    result=[];last=last_prefix
    for line in text.splitlines():
        row=line.split()
        if not row or row[0]=='c':continue
        if row[1]=='d':
            deleted=[ids[int(x)] for x in row[2:-1]]
            if deleted:result.append(f"{last} d {' '.join(map(str,deleted))} 0\n")
            continue
        cut=row.index('0',1);last+=1;source=int(row[0])
        if source in ids:raise ValueError('LRAT reuses a clause ID')
        hints=[int(x) for x in row[cut+1:-1]]
        if any(x<=0 for x in hints):raise ValueError('only RUP additions supported')
        result.append(f"{last} {' '.join(row[1:cut])} 0 {' '.join(str(ids[x]) for x in hints)} 0\n")
        ids[source]=last
    return ''.join(result)
