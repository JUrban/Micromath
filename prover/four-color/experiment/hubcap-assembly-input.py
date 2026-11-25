#!/usr/bin/env python3
"""Propose compatible U1 rows and independently checkable local-bound inputs."""
import argparse
import importlib.util
from pathlib import Path
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('gb',HERE/'guarded-bound-input.py');g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
ROOT=g.ROOT;f=g.qm.fields

def header():
    words=(ROOT/'prover/four-color/data/present7-first.hubcap').read_text().split()
    if words[:2]!=['FC-HUBCAP','1']:raise ValueError('hubcap fixture header')
    n,k=map(int,words[2:4]);at=4+4*k;count=int(words[at]);at+=1;rows=[]
    for _ in range(count):
        count=int(words[at]);at+=1;sites=[int(x)-1 for x in words[at:at+count]];at+=count
        b=int(words[at]);at+=1;rows.append((sites,(2,(max(b,0),max(-b,0)))))
    if at!=len(words):raise ValueError('trailing hubcap fixture')
    return n,rows

def first_case(catalog):
    bounds,stats=g.first_four_cases();last,info=g.last_case(catalog);bounds.append(last);stats.append(info)
    return (header(),(g.lb.first_part(),bounds)),stats

def sample_case():
    # A fully checked but deliberately small forbidden part. Its single match
    # is shared across four local bounds; no full-presentation claim is made.
    local,matches=g.reflection_case();data=f(local);rows=[];bounds=[]
    for sites in ([0,1],[2,3],[4,5],[6]):
        copy=data.copy();copy[2]=sites;bounds.append((g.p.tup(*copy),matches))
        rows.append((sites,(2,(0,0))))
    return ((7,rows),(data[1],bounds))

def write(path,cases):
    path.write_text('MM4CT-HUBCAP-ASSEMBLY-1 '+str(len(cases))+'\n'+'\n'.join(g.p.encode(c) for c in cases)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path)
    p.add_argument('--catalog',type=Path,default=ROOT/'build/four-color/reference/configurations.v');p.add_argument('--sample',action='store_true');a=p.parse_args()
    a.output.parent.mkdir(parents=True,exist_ok=True)
    c=sample_case() if a.sample else first_case(a.catalog)[0];write(a.output,[c])
