#!/usr/bin/env python3
"""Offline Kempe blocks, then one full-diagram SAT refutation (cf110 by default).

The theory producer is the existing bulk pruning recurrence, not a Micromath
proof. The SAT variables are vertex colors, never membership in a bad-state set.
Only compact reports survive; generated tables/CNF/proofs are temporary.
"""
import argparse
import csv
import hashlib
import io
import itertools
import json
import shutil
from pathlib import Path
import subprocess
import tempfile
import time
import importlib.util

def module(name):
    s=importlib.util.spec_from_file_location(name,Path(__file__).with_name(name+'.py'))
    m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m

full=module('full-survey');inputs=module('bulk-input');blocks=module('boundary-blocks')
ROOT=full.ROOT;BASE=full.BASE

def canonical_vertices(code,r):
    # Same orientation bridge independently tested by symbolic-survey.py:
    # integrate edge differences, reverse the boundary, rename by first use.
    colors=[0]
    for i in range(r-1):colors.append(colors[-1]^((code>>(2*i))&3))
    assert colors[-1]==((code>>(2*(r-1)))&3)
    names={}
    return tuple(names.setdefault(c,len(names)) for c in reversed(colors))

def read_states(path,r):
    return {canonical_vertices(int(line),r) for line in path.read_text().splitlines()}

def boundary_palette_images(word):
    # The first vertex v0 precedes the boundary in the global lex order. That
    # order implies its color is 0; the boundary may start with any permitted
    # color. Nothing assumes a color for an endpoint of a contracted edge.
    seen=set()
    for p in itertools.permutations(range(4)):
        out=tuple(p[c] for c in word)
        if out in seen:continue
        maximum=0;valid=True
        for c in out:
            if c>maximum+1:valid=False;break
            maximum=max(maximum,c)
        if valid:seen.add(out);yield out

def palette_order(g):
    return list(dict.fromkeys([0]+g['ring']+list(range(g['vertices']))))

def diagram_formula(g,color_encoding):
    """Contract selected edges; break palette symmetry only through lex clauses."""
    n=g['vertices'];f=full.check.CNF()
    contracted={tuple(sorted(edge)) for edge in g['contract']}
    if color_encoding=='hybrid':
        bits=f.bits(n)
        for a,b in g['edges']:
            if tuple(sorted((a,b))) not in contracted:f.neq(bits[a],bits[b])
        for a,b in g['contract']:
            for i in range(2):f.parity([bits[a][i],bits[b][i]],0)
        eq=f.eq(bits)
    elif color_encoding=='onehot':
        eq=[[f.var() for _ in range(4)] for _ in range(n)]
        for row in eq:
            f.add(row.copy())
            for a,b in itertools.combinations(row,2):f.add([-a,-b])
        for a,b in g['edges']:
            if tuple(sorted((a,b))) not in contracted:
                for c in range(4):f.add([-eq[a][c],-eq[b][c]])
        for a,b in g['contract']:
            for c in range(4):
                f.add([-eq[a][c],eq[b][c]]);f.add([eq[a][c],-eq[b][c]])
    else:raise ValueError('unknown color encoding')
    order=palette_order(g)
    for i,v in enumerate(order):
        for c in (1,2,3):f.add([-eq[v][c]]+[eq[u][c-1] for u in order[:i]])
    return f,eq

def trial(name,output,kernel=False,block_mode='minimized',color_encoding='onehot',entry=None,temp_root=None,bulk_limit=8000000,bulk_seconds=60,analysis_dir=None):
    report={'scope':'Offline bulk Kempe pruning supplies theory blocks; independently checked SAT refutation over full diagram vertex colors, not a kernel proof of Kempe pruning',
            'configuration':name,'block_mode':block_mode,'color_encoding':color_encoding,'bulk_limit':bulk_limit,'bulk_seconds':bulk_seconds}
    assert block_mode in ('exact','minimized')
    if analysis_dir is not None:
        assert block_mode=='minimized' and color_encoding=='onehot','analysis expects minimized one-hot blocks'
        analysis_dir=Path(analysis_dir);analysis_dir.mkdir(parents=True,exist_ok=False)
    def save():
        temporary=Path(output).with_suffix('.phase.tmp')
        temporary.write_text(json.dumps(report,indent=2)+'\n');temporary.replace(output)
    with tempfile.TemporaryDirectory(prefix='enumerated-diagram-',dir=temp_root or BASE) as td:
        d=Path(td)
        if entry is None:
            tokens=(ROOT/f'prover/four-color/data/{name}.config').read_text().split();k=int(tokens[2])
            indices=list(map(int,tokens[3:3+k]));program=tokens[3+k:-1]
        else:
            entry_name,program,indices=entry;assert entry_name==name
        g=full.survey.drawing.configuration(program,indices)
        assert g['contract']
        # The projected boundary palette enumeration assumes v0 is interior.
        # All 633 catalog configurations have this property.
        assert 0 not in g['ring']
        report['contract_edges']=g['contract'];report['phase']='theory';save()
        n=g['vertices'];r=len(g['ring'])
        line=name+' '+' '.join(program)+' | '+' '.join(inputs.contraction(program,indices))+'\n'
        bulk=d/'bulk';start=time.perf_counter()
        p=subprocess.run([BASE/'bulk','--audit','--limit',str(bulk_limit),'--dump',bulk],input=line,text=True,capture_output=True,timeout=bulk_seconds)
        assert p.returncode==0,p.stderr[-2000:]
        row=next(csv.DictReader(io.StringIO(p.stdout)))
        report['theory']={key:(value if key=='name' else int(value)) for key,value in row.items()}
        report['theory']['seconds']=time.perf_counter()-start
        report['theory']['checks']='bulk recurrence with descent audit; not an independent Kempe proof'
        initial=read_states(Path(str(bulk)+'.initial'),r)
        remaining=read_states(Path(str(bulk)+'.remaining'),r)
        contract=read_states(Path(str(bulk)+'.contract'),r)
        assert len(initial)==int(row['initial']) and len(contract)==int(row['contract'])
        assert not contract&remaining and int(row['uncovered'])==0
        report['phase']='initial representation check';save()
        # Independently validate the trace -> vertex boundary bridge for the
        # initial set using concrete interior-coloring witnesses.
        graph=d/'graph';graph.write_text(f'FC-GRAPH 1 {n} {r} {len(g["edges"])}\n'+' '.join(map(str,g['ring']))+'\n'+'\n'.join(f'{a} {b}' for a,b in g['edges'])+'\n')
        seed=d/'seed';start=time.perf_counter()
        full.survey.run([BASE/'color-cubes',graph,seed])
        boxes=full.survey.check.check_cubes(graph,Path(str(seed)+'.cubes'),Path(str(seed)+'.coverage.cnf'))
        assert full.survey.projected_states(graph,boxes)==initial
        report['initial_bridge_check_seconds']=time.perf_counter()-start
        report['phase']='block minimization and encoding';save()
        start=time.perf_counter();f,eq=diagram_formula(g,color_encoding)
        ring_eq=[eq[v] for v in g['ring']]
        base_clauses=len(f.cs);initial_blocks=kempe_blocks=generalized_blocks=0
        if block_mode=='exact':
            for word in sorted(contract):
                # Every block has a reason: direct extension, or elimination
                # by the bulk recurrence. No arbitrary coloring is blocked.
                assert word in initial or word not in remaining
                for image in boundary_palette_images(word):
                    f.add([-ring_eq[i][c] for i,c in enumerate(image)])
                    if word in initial:initial_blocks+=1
                    else:kempe_blocks+=1
        else:
            targets=[image for word in sorted(contract) for image in boundary_palette_images(word)]
            def prepared(statistics):
                report['minimization']=statistics;report['phase']='block generalization audit';save()
            cubes,report['minimization']=blocks.minimize(remaining,targets,prepared=prepared)
            for cube in cubes:f.add([-ring_eq[i][c] for i,c in cube])
            generalized_blocks=len(cubes)
            report['minimization']['shortest_blocks']=[
                {'forbidden_vertex_colors':[[g['ring'][i],c] for i,c in cube]}
                for cube in sorted(cubes,key=lambda cube:(len(cube),cube))[:8]]
        prefix=d/'full';cnf=Path(str(prefix)+'.coverage.cnf')
        with cnf.open('w') as out:
            out.write(f'p cnf {f.n} {len(f.cs)}\n')
            for clause in f.cs:out.write(' '.join(map(str,clause))+' 0\n')
        report['encoding']={'vertices':n,'ring':r,'variables':f.n,'base_clauses':base_clauses,
                            'palette_order':palette_order(g),'symmetry':'lex','explicit_color_assignments':0,
                            'initial_blocks':initial_blocks,'kempe_blocks':kempe_blocks,
                            'generalized_blocks':generalized_blocks,'clauses':len(f.cs),
                            'cnf_bytes':cnf.stat().st_size,'seconds':time.perf_counter()-start,
                            'cnf_sha256':hashlib.sha256(cnf.read_bytes()).hexdigest()}
        report['checks_pending']=True;report['phase']='SAT';save()
        lrat=Path(str(prefix)+'.lrat');start=time.perf_counter()
        p=subprocess.run([ROOT/'sat/cadical/build/cadical','--quiet','--lrat','--no-binary',cnf,lrat],text=True,capture_output=True,timeout=120)
        report['sat']={'seconds':time.perf_counter()-start,'returncode':p.returncode};save()
        assert p.returncode==20,(p.stdout,p.stderr)
        report['phase']='LRAT check';save()
        start=time.perf_counter();report['lrat']=full.survey.check.check_lrat(cnf,lrat)
        report['lrat']['check_seconds']=time.perf_counter()-start
        if kernel:
            report['phase']='Micromath generation and check';save()
            base=d/'bool.umd';full.replay.measured([ROOT/'build-axioms','--fragment','bool',base])
            report['micromath']=full.replay.replay(prefix,base)
        if analysis_dir is not None:
            report['phase']='LRAT dependency analysis';save()
            saved_cnf=analysis_dir/'full.coverage.cnf';saved_lrat=analysis_dir/'full.lrat'
            shutil.copyfile(cnf,saved_cnf);shutil.copyfile(lrat,saved_lrat)
            metadata={'configuration':name,'ring':g['ring'],'edges':g['edges'],
                      'base_clauses':base_clauses,'color_encoding':color_encoding,'block_mode':block_mode,
                      'initial_boundary':sorted(initial),'survivor_audit':report['minimization']['audit'],
                      'scope':'Block validity is supplied by the audited host Kempe computation, not a kernel proof.'}
            (analysis_dir/'problem.json').write_text(json.dumps(metadata)+'\n')
            report['dependency_analysis']=module('lrat-core').analyze(saved_cnf,saved_lrat,metadata,analysis_dir)
            if kernel:
                core=d/'core'
                for suffix in ('.coverage.cnf','.lrat'):
                    shutil.copyfile(analysis_dir/('core'+suffix),Path(str(core)+suffix))
                report['dependency_analysis']['micromath']=full.replay.replay(core,base)
                (analysis_dir/'analysis.json').write_text(json.dumps(report['dependency_analysis'],indent=2)+'\n')
        del report['checks_pending'];report['result']='UNSAT';report['phase']='complete';save()
    return report

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--configuration',default='cf110');p.add_argument('--kernel',action='store_true')
    p.add_argument('--blocks',choices=('exact','minimized'),default='minimized')
    p.add_argument('--colors',choices=('hybrid','onehot'),default='onehot',help='vertex color encoding (default: onehot)')
    p.add_argument('--bulk-limit',type=int,default=8000000,help='bulk node/operation cap; 0 uses external resource limits')
    p.add_argument('--bulk-seconds',type=float,default=60)
    p.add_argument('--analysis-dir',type=Path,help='retain small CNF/LRAT/core files and analyze block dependencies')
    p.add_argument('--catalog',type=Path,help='read the chosen configuration from the reference catalog')
    p.add_argument('--temp-root',type=Path,help='parent directory for removable temporary artifacts')
    p.add_argument('--output',type=Path,default=BASE/'enumerated-cf110.json');a=p.parse_args()
    entry=None
    if a.catalog:
        entry=next((e for e in inputs.read_catalog(a.catalog) if e[0]==a.configuration),None)
        if entry is None:p.error('configuration not found in catalog')
    print(json.dumps(trial(a.configuration,a.output,a.kernel,a.blocks,a.colors,entry,a.temp_root,a.bulk_limit,a.bulk_seconds,a.analysis_dir),indent=2))
