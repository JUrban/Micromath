#!/usr/bin/env python3
"""Propose structural witnesses. Only structure-certificate's replay is evidence."""
import argparse
from collections import deque
import importlib.util
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
spec=importlib.util.spec_from_file_location('structure_data',HERE/'structure-data.py')
source=importlib.util.module_from_spec(spec);spec.loader.exec_module(source)
_host_spec=importlib.util.spec_from_file_location('structure_host',HERE/'host-preparation.py')
_host=importlib.util.module_from_spec(_host_spec);_host_spec.loader.exec_module(_host)
_native=_host.load()


def orbits(p):
    result=[None]*len(p)
    for i in range(len(p)):
        if result[i] is not None: continue
        row=[i];j=p[i]
        while j!=i:
            assert j not in row
            row.append(j);j=p[j]
        for j in row: result[j]=row
    return result


def witnesses(g):
    if _native is not None:return _native.structure_witnesses(g)
    m=g['dart_map'];audit=source.audit(m)
    e,n,f,r,c=(m[k] for k in ('edge','node','face','ring','contract'))
    nn=len(e);no,fo=orbits(n),orbits(f)
    labels,nv=source.maps.cycles(f);reps=[labels.index(i) for i in range(nv)]
    inverse=[[] for _ in range(nn)]
    for i in range(nn):
        for j in (e[i],n[i],f[i]):inverse[j].append(i)
    parent=[0]*nn;rank=[None]*nn;rank[0]=0;todo=deque([0])
    while todo:
        p=todo.popleft()
        for i in inverse[p]:
            if rank[i] is None:rank[i]=rank[p]+1;parent[i]=p;todo.append(i)
    assert all(x is not None for x in rank)
    band={labels[x] for x in r};kernel=set(range(nv))-band
    adjacency=[{labels[e[x]] for x in fo[reps[j]]} for j in range(nv)]
    center=audit['radius2_center'];rad=[]
    for i in range(nn):
        if labels[i] in band:rad.append((0,(0,0)));continue
        z=min(adjacency[labels[center]]&adjacency[labels[i]]&kernel)
        a=next(x for x in fo[center] if labels[e[x]]==z)
        b=next(x for x in fo[i] if labels[e[x]]==z)
        rad.append((reps[z],(a,b)))
    t=audit['triad'];triad=(t['dart'],t['nonadjacent_endpoint']) if t else (0,0)
    ends=[y for x in c for y in (x,e[x])]
    neighbors=[[] for _ in range(nv)]
    for a,b in g['edges']:neighbors[a].append(b);neighbors[b].append(a)
    return [e,n,f,r,c,ends,no,fo,parent,rank,rad,center,triad,labels,reps,
            [sorted(row) for row in neighbors],g['ring'],g['contract']]


class SourceTuple(tuple):
    """Source data keeps its table layout inside an interval-box consumer."""
    _canonical_tables=True

def source_tuple(fields):
    out=0
    for value in reversed(fields):out=(value,out)
    return SourceTuple(out)

def encode(value):
    if getattr(value,'_canonical_tables',False):return 's '+encode(tuple(value))
    if isinstance(value,int):return f'n {value}'
    if isinstance(value,tuple):
        assert len(value)==2
        return 'p '+encode(value[0])+' '+encode(value[1])
    return 'l '+str(len(value))+' '+' '.join(map(encode,value))


def sparse_witnesses(fields):
    """Untrusted proposal: exact incidence witnesses in both directions."""
    edge, labels, neighbors = fields[0], fields[13], fields[15]
    by_pair = {}
    for dart, mate in enumerate(edge):
        by_pair.setdefault((labels[dart], labels[mate]), dart)
    forwards = [[by_pair[(u,v)] for v in row] for u,row in enumerate(neighbors)]
    positions = [{v:i for i,v in enumerate(row)} for row in neighbors]
    backwards = [positions[labels[d]][labels[e]] for d,e in enumerate(edge)]
    return fields + [forwards, backwards]


def orbit_witnesses(fields):
    """Inverse positions, proposed only; no proof facts produced here."""
    if len(fields)==18:fields=sparse_witnesses(fields)
    return fields+[[row.index(d) for d,row in enumerate(fields[k])] for k in (6,7)]


def write(path,fields):
    header = 'UM4CT-STRUCTURE-ORBITS-1' if len(fields)==22 else 'UM4CT-STRUCTURE-SPARSE-1' if len(fields)==20 else 'UM4CT-STRUCTURE-1'
    path.write_text(header+'\n'+'\n'.join(map(encode,fields))+'\n')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('name');p.add_argument('output',type=Path)
    p.add_argument('--indexed-orbits',action='store_true',help='include orbit inverse positions (implies sparse)')
    p.add_argument('--sparse',action='store_true',help='include forward dart and reverse neighbor-position witnesses')
    p.add_argument('--catalog',type=Path,default=ROOT/'build/four-color/reference/configurations.v')
    a=p.parse_args()
    entry=next(x for x in source.inputs.read_catalog(a.catalog) if x[0]==a.name)
    g=source.maps.configuration(entry[1],entry[2],with_map=True)
    a.output.parent.mkdir(parents=True,exist_ok=True)
    fields=witnesses(g)
    write(a.output,orbit_witnesses(fields) if a.indexed_orbits else sparse_witnesses(fields) if a.sparse else fields)
    print(f'{a.name}: {len(g["dart_map"]["edge"])} darts, {g["vertices"]} vertices; witnesses proposed')

if __name__=='__main__':main()
