"""Propose the four finite one-position source bounds in unavoidability.v.

Unlike a hubcap, this bounds incoming/source rules alone. Its tables therefore
require the source-bound checker; the ordinary local-bound checker is not used.
The common DAG search supplies witnesses only, never proof facts.
"""
import argparse
import importlib.util
import json
from pathlib import Path
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('guarded',HERE/'guarded-bound-input.py')
g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
ROOT=HERE.parents[2]

def cases(catalog):
    quizzes=g.catalog_quizzes(catalog)
    rules,names=g.lb.d.load_catalog(ROOT/'definitions/four-color/discharge-catalog.c')
    full=g.lb.d.symmetrize([rules[n] for n in names]);result=[];reports=[]
    for n in range(5,9):
        part=[g.lb.d.sector() for _ in range(n)]
        table=[g.lb.box(r) for r in g.lb.d.source(full,n)]
        case,report=g.search(part,[2],5,full,quizzes,split_ranges=True,
                             tables=(table,[]),pivot_strategy='terminal')
        report['source_rules']=report.pop('targets');report.pop('sources')
        result.append(case);reports.append(dict(degree=n,**report))
    return result,reports

def write(path,values):
    path.write_text('MM4CT-SOURCE-BOUND-1 '+str(len(values))+'\n'+'\n'.join(g.p.encode(c) for c in values)+'\n')

def write_uniform(path,value):
    path.write_text('MM4CT-UNIFORM-BOUND-1 1\n'+g.p.encode(value)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path)
    p.add_argument('--catalog',type=Path,default=ROOT/'build/four-color/reference/configurations.v')
    p.add_argument('--uniform',action='store_true',help='also check arity support and the complete range, proving a uniform map bound')
    a=p.parse_args();values,report=cases(a.catalog)
    if a.uniform:write_uniform(a.output,g.p.tup(5,9,5,values))
    else:write(a.output,values)
    print(json.dumps(report,indent=2))
