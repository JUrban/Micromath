#!/usr/bin/env python3
"""Separate single-cut Kempe conflicts, rerun SAT, and check its LRAT/core.

The classification uses all proper contracted colorings, not just lex minima.
The new SAT instance keeps the original lex clauses. Separator clauses carry
explicit graph-cut witnesses; remaining bulk blocks keep their original audit.
This is host classification plus Boolean proof replay, not a kernel proof of
the cut-recoloring lemma or of the remaining bulk Kempe semantics.
"""
import argparse
from collections import Counter
import csv
import importlib.util
import json
import resource
from pathlib import Path
import subprocess
import tempfile
import time

HERE=Path(__file__).parent
ROOT=HERE.parents[2]
BASE=ROOT/'build/four-color'


def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m


def audit_witness(graph,w):
    region=set(w['region']);cut=set(w['separator']);root=w['endpoint'];a,b=w['swap']
    assert len(graph['contract'])==1
    edge=set(graph['contract'][0]);assert root in edge and root in region
    assert len(edge & region)==1 and not region.intersection(graph['ring'])
    assert 0<=a<4 and 0<=b<4 and a!=b
    frontier={v for x,y in graph['edges'] if {x,y}!=edge
              for u,v in ((x,y),(y,x)) if u in region and v not in region}
    assert frontier==cut and not cut.intersection(edge)
    assert sorted(w['clause'])==sorted([-4*root-a-1]+[4*v+c+1 for v in cut for c in (a,b)])


def applies(w,colors):
    a,b=w['swap']
    return colors[w['endpoint']]==a and all(colors[v] not in (a,b) for v in w['separator'])


def audit_model(graph,cube,colors):
    assert len(colors)==graph['vertices'] and all(c in range(4) for c in colors)
    contract=set(graph['contract'][0])
    assert all((colors[a]==colors[b]) if {a,b}==contract else (colors[a]!=colors[b]) for a,b in graph['edges'])
    assert all(colors[(-lit-1)//4]==(-lit-1)%4 for lit in cube)


def summary(rows,old):
    result={}
    for scope,selected in [('all',rows),('old_LRAT_needed',[r for r in rows if old[r['clause_id']]['needed']=='1'])]:
        result[scope]={'count':len(selected),'kinds':dict(Counter(r['kind'] for r in selected)),
                       'one_common_witness':sum(r.get('uniform_witness',-1)>=0 for r in selected),
                       'cross_tab':dict(Counter(old[r['clause_id']]['type']+'/'+r['kind'] for r in selected))}
    return result


def run(args):
    start=time.perf_counter();args.output.mkdir(parents=True,exist_ok=False);out=args.output
    metadata=json.loads((args.core/'problem.json').read_text())
    records=module('bulk-input').read_catalog(args.catalog)
    _,program,indices=next(row for row in records if row[0]==args.configuration)
    graph=module('draw-configuration').configuration(program,indices)
    assert graph['ring']==metadata['ring'] and sorted(map(tuple,metadata['edges']))==graph['edges']
    assert len(graph['contract'])==1,'this classifier currently supports one selected interior edge'
    graph_file=out/'graph.input'
    graph_file.write_text(f'FC-GRAPH 1 {graph["vertices"]} {len(graph["ring"])} {len(graph["edges"])}\n'+' '.join(map(str,graph['ring']))+'\n'+'\n'.join(f'{a} {b}' for a,b in graph['edges'])+'\n')
    def limit():
        resource.setrlimit(resource.RLIMIT_AS,(1536*1024**2,)*2)
        resource.setrlimit(resource.RLIMIT_FSIZE,(512*1024**2,)*2)
        resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    prefix=out/'separators';base=metadata['base_clauses']
    with (out/'classification.log').open('w') as log:
        result=subprocess.run([BASE/'classify-separators',graph_file,args.core/'full.coverage.cnf',str(base),
                               *map(str,graph['contract'][0]),prefix,str(args.seconds)],text=True,stdout=subprocess.PIPE,
                              stderr=log,timeout=args.seconds+5,preexec_fn=limit)
    assert result.returncode==0,(result.returncode,(out/'classification.log').read_text()[-3000:])
    classifier=json.loads(result.stdout)
    witnesses=json.loads(Path(str(prefix)+'.witnesses.json').read_text())['witnesses']
    rows=[json.loads(line) for line in Path(str(prefix)+'.classification.jsonl').read_text().splitlines()]
    with (args.core/'blocks.csv').open() as f:old={int(r['clause_id']):r for r in csv.DictReader(f)}
    assert len(rows)==len(old) and {r['clause_id'] for r in rows}==old.keys()
    lrat=module('lrat-core');nvars,input_clauses=lrat.checker.read_cnf(args.core/'full.coverage.cnf')
    for w in witnesses:audit_witness(graph,w)
    for row in rows:
        cube=input_clauses[row['clause_id']-1]
        if 'separation_model' in row:
            colors=row['separation_model'];audit_model(graph,cube,colors)
            w=witnesses[row['separation_witness']];assert applies(w,colors)
            changed=colors.copy();a,b=w['swap']
            for v in w['region']:
                if changed[v]==a:changed[v]=b
                elif changed[v]==b:changed[v]=a
            assert all(changed[a]!=changed[b] for a,b in graph['edges'])
            assert all(changed[v]==colors[v] for v in graph['ring'])
        if 'other_model' in row:
            colors=row['other_model'];audit_model(graph,cube,colors)
            assert not any(applies(w,colors) for w in witnesses)
    # No classification claim is used as an axiom. Removing a redundant block
    # weakens the input; the resulting refutation is independently RUP-checked.
    clauses=input_clauses[:base]+[w['clause'] for w in witnesses]
    origins=[{'type':'base','source':i+1} for i in range(base)]
    origins += [{'type':'separator','source':w['id']} for w in witnesses]
    kept=[r for r in rows if r['kind'] in ('mixed','other-only')]
    for row in kept:
        clauses.append(input_clauses[row['clause_id']-1]);origins.append({'type':'bulk','source':row['clause_id']})
    cnf=out/'separated.coverage.cnf';proof=out/'separated.lrat'
    cnf.write_text(f'p cnf {nvars} {len(clauses)}\n'+'\n'.join(' '.join(map(str,c))+' 0' for c in clauses)+'\n')
    sat_start=time.perf_counter()
    sat=subprocess.run([ROOT/'sat/cadical/build/cadical','--quiet','--lrat','--no-binary',cnf,proof],text=True,capture_output=True,timeout=args.seconds,preexec_fn=limit)
    assert sat.returncode==20,(sat.stdout,sat.stderr)
    sat_seconds=time.perf_counter()-sat_start
    checked=lrat.checker.check_lrat(cnf,proof)
    learned,order,raw,needed,goal=lrat.dependencies(clauses,proof)
    core_cnf,core_lrat=lrat.write_core(nvars,{i+1:c for i,c in enumerate(clauses)},learned,order,needed,out/'core')
    lrat.checker.check_lrat(core_cnf,core_lrat)
    used=[dict(clause_id=i,**origins[i-1]) for i in sorted(needed) if i<=len(clauses)]
    (out/'needed-inputs.json').write_text(json.dumps(used,indent=2)+'\n')
    used_seps=[witnesses[r['source']] for r in used if r['type']=='separator']
    used_bulk=[r['source'] for r in used if r['type']=='bulk']
    row_index={r['clause_id']:r for r in rows}
    manifest={'format':'FC-SEPARATED-THEORY-1','graph':graph,
              'scope':'Witness data, not a kernel certificate. All clauses share the proper-contraction/bad-exterior guard.',
              'separators':[dict(w,LRAT_needed=any(r['type']=='separator' and r['source']==w['id'] for r in used)) for w in witnesses],
              'bulk':[{'original_clause':i,'literals':input_clauses[i-1],
                       'classification':row_index[i]['kind'],'original_type':old[i]['type']} for i in used_bulk],
              'input_mapping':used}
    (out/'theory-inputs.json').write_text(json.dumps(manifest,indent=2)+'\n')
    report={'configuration':args.configuration,
            'scope':'Host-checked single-cut witnesses and SAT classification; independently checked Boolean LRAT. Generic graph/Kempe theorems and remaining bulk conflicts are not kernel-certified.',
            'classification_scope':'All proper contracted colorings extending each block, WITHOUT lex restrictions. Complete for one color-pair swap confined away from the boundary. Other does not establish a minimum number of switches.',
            'classifier':classifier,'classification':summary(rows,old),
            'new_input':{'base':base,'separators':len(witnesses),'bulk':len(kept),'removed_bulk':len(rows)-len(kept)},
            'SAT':{'seconds':sat_seconds,**checked},
            'needed':{'input_types':dict(Counter(r['type'] for r in used)),
                      'learned_clauses':sum(i>len(clauses) for i in needed),
                      'separator_regions':len({tuple(w['region']) for w in used_seps}),
                      'separator_widths':dict(Counter(len(w['clause']) for w in used_seps)),
                      'remaining_bulk_original_types':dict(Counter(old[i]['type'] for i in used_bulk))},
            'seconds':time.perf_counter()-start}
    with (out/'classified-blocks.csv').open('w') as f:
        writer=csv.writer(f);writer.writerow(['original_clause','old_LRAT_needed','original_type','separator_kind','common_witness','new_LRAT_needed'])
        for r in rows:writer.writerow([r['clause_id'],old[r['clause_id']]['needed'],old[r['clause_id']]['type'],r['kind'],r.get('uniform_witness',''),int(r['clause_id'] in used_bulk)])
    if args.kernel:
        replay=module('symbolic-replay')
        with tempfile.TemporaryDirectory(prefix='separator-kernel-',dir=BASE) as td:
            foundation=Path(td)/'bool.umd';replay.measured([ROOT/'build-axioms','--fragment','bool',foundation])
            # replay cleans its temporary UMD/UMP through our enclosing directory.
            import shutil
            dest=Path(td)/'core'
            shutil.copyfile(core_cnf,str(dest)+'.coverage.cnf');shutil.copyfile(core_lrat,str(dest)+'.lrat')
            report['micromath']=replay.replay(dest,foundation)
    report['seconds']=time.perf_counter()-start
    (out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))
    return report


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('core',type=Path);p.add_argument('--configuration',default='cf219')
    p.add_argument('--catalog',type=Path,default=BASE/'reference/configurations.v')
    p.add_argument('--output',required=True,type=Path);p.add_argument('--seconds',type=float,default=180)
    p.add_argument('--kernel',action='store_true')
    run(p.parse_args())
