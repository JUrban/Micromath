#!/usr/bin/env python3
"""cf110 symbolic SAT trials. Producer does not enumerate boundary states or
matchings. Exhaustive audits run afterward, separately, only for verification.
Keeps a compact report and removes temporary CNF/LRAT/witness files.
"""
import argparse
import importlib.util
import itertools
import json
from pathlib import Path
import subprocess
import tempfile
ROOT=Path(__file__).resolve().parents[3];BASE=ROOT/'build/four-color'

def module(name):
    spec=importlib.util.spec_from_file_location(name,Path(__file__).with_name(name+'.py'))
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
check=module('symbolic-check');drawing=module('draw-configuration')

def run(args, **kwargs):
    p=subprocess.run(list(map(str,args)),capture_output=True,text=True,timeout=60,**kwargs)
    assert p.returncode==0,(args,p.stdout,p.stderr)
    return p.stdout

def graph_fixture(directory):
    tokens=(ROOT/'prover/four-color/data/cf110.config').read_text().split();k=int(tokens[2]);indices=list(map(int,tokens[3:3+k]));program=tokens[3+k:-1]
    g=drawing.configuration(program,indices);path=directory/'graph'
    path.write_text(f'FC-GRAPH 1 {g["vertices"]} {len(g["ring"])} {len(g["edges"])}\n'+' '.join(map(str,g['ring']))+'\n'+'\n'.join(f'{a} {b}' for a,b in g['edges'])+'\n')
    return path,program

def prove_cnf(prefix):
    cnf=Path(str(prefix)+'.coverage.cnf');proof=Path(str(prefix)+'.lrat')
    p=subprocess.run([ROOT/'sat/cadical/build/cadical','--quiet','--lrat','--no-binary',cnf,proof],capture_output=True,text=True,timeout=60)
    assert p.returncode==20,(p.stdout,p.stderr)
    return check.check_lrat(cnf,proof)

def projected_states(graph,boxes):
    # Audit only: enumerate canonical proper boundary colorings inside the
    # producer's boxes. The producer never calls this routine.
    _,ring,edges=check.read_graph(graph);pos={v:i for i,v in enumerate(ring)};adj=[[] for _ in ring]
    for a,b in edges:
        if a in pos and b in pos:
            a,b=sorted((pos[a],pos[b]));adj[b].append(a)
    states=set()
    for box in boxes:
        colors=[]
        def go(i,maximum):
            if i==len(ring):states.add(tuple(colors));return
            for c in range(min(3,maximum+1)+1):
                if box[i]>>c&1 and all(colors[j]!=c for j in adj[i]):
                    colors.append(c);go(i+1,max(maximum,c));colors.pop()
        go(0,-1)
    return states

def pairings(items):
    # Independent exhaustive audit: form arbitrary pairings, reject crossings.
    if not items:yield ();return
    a,*rest=items
    for b in rest:
        for tail in pairings([v for v in rest if v!=b]):
            p=((a,b),)+tail
            if not any(x<u<y<v or u<x<v<y for x,y in p for u,v in p):yield p

def survey(output,conflicts="prime"):
    report={'scope':'Symbolic SAT experiments, not Micromath certificates or complete cf110 reducibility','colorings':[],'kempe':[]}
    with tempfile.TemporaryDirectory(prefix='symbolic-survey-',dir=BASE) as td:
        d=Path(td);graph,program=graph_fixture(d)
        expected=None
        for label,flags in [('lex',[]),('no-lex',['--no-symmetry'])]:
            prefix=d/label
            row=json.loads(run([BASE/'color-cubes',graph,prefix,*flags]));assert row['result']=='COMPLETE'
            boxes=check.check_cubes(graph,Path(str(prefix)+'.cubes'),Path(str(prefix)+'.coverage.cnf'))
            states=projected_states(graph,boxes)
            if expected is None:expected=states
            else:assert states==expected
            row.update(coverage=prove_cnf(prefix),canonical_boundary_states=len(states),witness_bytes=Path(str(prefix)+'.cubes').stat().st_size)
            report['colorings'].append(row)
        # Differential check against the separately implemented trace recurrence.
        prefix=d/'bulk';run([BASE/'bulk','--initial','--dump',prefix],input='cf110 '+' '.join(program)+'\n')
        old=set()
        for raw in Path(str(prefix)+'.initial').read_text().split():
            code=int(raw);colors=[0]
            for i in range(13):colors.append(colors[-1]^((code>>(2*i))&3))
            rename={};old.add(tuple(rename.setdefault(c,len(rename)) for c in reversed(colors)))
        assert old==expected and len(old)==18435
        for word,fixed in [('01010101020213',3),('01210103232301',2)]:
            prefix=d/'kempe'
            row=json.loads(run([BASE/'symbolic-kempe',graph,word,fixed,prefix,'--conflicts',conflicts]));assert row['result']=='COVERED' and row['source_extends']==0
            active,masks=check.check_kempe(graph,Path(str(prefix)+'.witness'),Path(str(prefix)+'.coverage.cnf'))
            all_patterns=list(pairings(active));coverage=[]
            for mask in masks:
                coverage.append(sum(all((mask>>a&1)==(mask>>b&1) for a,b in p) for p in all_patterns))
            assert all(any(all((mask>>a&1)==(mask>>b&1) for a,b in p) for mask in masks) for p in all_patterns)
            _,clauses=check.read_cnf(Path(str(prefix)+'.coverage.cnf'))
            widths=[len(c) for c in clauses[row['matching_clauses']:]]
            row.update(word=word,fixed=fixed,total_patterns=len(all_patterns),patterns_covered_per_mask=coverage,
                       cover_clause_width_min=min(widths),cover_clause_width_max=max(widths),
                       coverage=prove_cnf(prefix),witness_bytes=Path(str(prefix)+'.witness').stat().st_size)
            report['kempe'].append(row)
        Path(output).write_text(json.dumps(report,indent=2)+'\n')
    return report

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--output',type=Path,default=BASE/'symbolic-results.json');parser.add_argument('--conflicts',choices=['cut','trim','short','prime'],default='prime');a=parser.parse_args()
    report=survey(a.output,a.conflicts)
    for topic in ('colorings','kempe'):
        for row in report[topic]:print(topic,json.dumps(row))
    print('Checked report:',a.output,'; temporary data removed.')
