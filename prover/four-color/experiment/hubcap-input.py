#!/usr/bin/env python3
"""Untrusted extraction of terminal hubcap inequalities; not branch/fit proofs."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

ENTRY=re.compile(r'\$\[\s*(\d+)(?:\s*,\s*(\d+))?\s*\]\s*<=\s*(\(\s*-\s*\d+\s*\)|\d+)')

def weighted_rows(entries):
    """Propose the reference's doubled weights; HC_CHECK verifies the cover.
    Preserve multiplicity, including repeated positions within a row.
    """
    counts=Counter(i for sites,_ in entries for i in sites)
    return [(sites,(2 if counts[sites[0]]==1 else 1,
                    (max(0,bound),max(0,-bound)))) for sites,bound in entries]

def extract(path):
    original=path.read_text();text=re.sub(r'\(\*.*?\*\)',lambda m:'\n'*m[0].count('\n'),original,flags=re.S)
    arities=set(map(int,re.findall(r'\bexcluded_arity\s+(\d+)',text)))
    if len(arities)!=1:raise ValueError('expected one excluded_arity in presentation')
    n=arities.pop();cases=[]
    matches=list(re.finditer(r'\bHubcap\s+(.*?)\$\.',text,re.S))
    if len(matches)!=len(re.findall(r'\bHubcap\s+\$',text)):raise ValueError('unterminated/unrecognized Hubcap')
    for match in matches:
        body=match[1]
        if ENTRY.sub('',body).strip():raise ValueError('unrecognized Hubcap expression')
        entries=[([int(x)-1 for x in (a,b) if x],int(re.sub(r'[()\s]','',value))) for a,b,value in ENTRY.findall(body)]
        rows=weighted_rows(entries)
        cases.append({'line':text[:match.start()].count('\n')+1,'hub':n,'rows':rows})
    if not cases:raise ValueError('no hubcaps found')
    return cases

def value(x):
    if isinstance(x,int):return 'n '+str(x)
    if isinstance(x,tuple):return 'p '+' '.join(map(value,x))
    return 'l '+str(len(x))+' '+' '.join(map(value,x))

def write(path,cases):
    path.write_text('MM4CT-HUBCAP-1 '+str(len(cases))+'\n'+''.join(value((c['hub'],c['rows']))+'\n' for c in cases))

def canonical(case):
    # Row order carries no external binding. Preserve multiplicity, including
    # repeated sites inside a row; the kernel still verifies the chosen order.
    return tuple(sorted((tuple(s),w,p,q) for s,(w,(p,q)) in case['rows']))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('source',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--limit',type=int,default=32);p.add_argument('--all',action='store_true')
    a=p.parse_args()
    if not 1<=a.limit<=4096:p.error("--limit must be 1..4096")
    cases=extract(a.source);unique={}
    for case in cases:unique.setdefault(canonical(case),case)
    selected=cases if a.all else list(unique.values())[:a.limit]
    write(a.output,selected)
    report={'scope':'terminal conditional charge bounds only; no local fit or branch coverage claimed','source_sha256':hashlib.sha256(a.source.read_bytes()).hexdigest(),'source_hubcaps':len(cases),'distinct_bounds':len(unique),'selected':len(selected),'lines':[c['line'] for c in selected]}
    a.output.with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
