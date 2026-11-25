#!/usr/bin/env python3
"""Full (not fixed-boundary) contraction check, bounded and independently audited.
Only compact reports survive; CNFs, incremental traces and certificates are
created in a temporary directory. Requires the local CaDiCaL checkout.
"""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile
import time
import importlib.util

def module(name):
    s=importlib.util.spec_from_file_location(name,Path(__file__).with_name(name+'.py'))
    m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
survey=module('symbolic-survey');check=module('full-check');replay=module('symbolic-replay')
ROOT=survey.ROOT;BASE=survey.BASE

def trial(name,seconds,output,kernel=False,separation="eager",minimize=True,retry=0,enumeration="tuned"):
    report={'scope':'Full configuration contraction obstruction; graph/Kempe theory checked at host level, not yet in Micromath','configuration':name}
    with tempfile.TemporaryDirectory(prefix='full-diagram-',dir=BASE) as td:
        d=Path(td);tokens=(ROOT/f'prover/four-color/data/{name}.config').read_text().split();k=int(tokens[2]);g=survey.drawing.configuration(tokens[3+k:-1],list(map(int,tokens[3:3+k])))
        assert len(g['contract'])==1,'single-edge contraction prototype'
        graph=d/'graph';graph.write_text(f'FC-GRAPH 1 {g["vertices"]} {len(g["ring"])} {len(g["edges"])}\n'+' '.join(map(str,g['ring']))+'\n'+'\n'.join(f'{a} {b}' for a,b in g['edges'])+'\n')
        seed=d/'seed';prefix=d/'full'
        report['seeds']=json.loads(survey.run([BASE/'color-cubes',graph,seed,'--seconds',seconds]))
        assert report['seeds']['result']=='COMPLETE'
        started=time.perf_counter()
        p=subprocess.run(list(map(str,[BASE/'full-diagram',graph,Path(str(seed)+'.cubes'),*g['contract'][0],prefix,'--seconds',seconds,'--separation',separation,'--retry-repairs',retry,'--enumeration',enumeration,*([] if minimize else ['--no-minimize-nodes'])])),text=True,capture_output=True,timeout=seconds+60)
        assert p.returncode==0,(p.stdout,p.stderr)
        report['production']=json.loads(p.stdout);report['progress']=p.stderr;report['wall_seconds']=time.perf_counter()-started
        # Preserve the bounded search result even if a subsequent audit fails.
        # Only the completed report below asserts that all checks passed.
        report['audit_pending']=True
        Path(output).write_text(json.dumps(report,indent=2)+'\n')
        report['audit']=check.audit(graph,seed,prefix,tuple(g['contract'][0]))
        del report['audit_pending']
        if report['production']['result']=='COMPLETE':
            report['final_sat']=survey.prove_cnf(prefix)
            if kernel:
                base=d/'bool.umd';replay.measured([ROOT/'build-axioms','--fragment','bool',base]);report['final_micromath']=replay.replay(prefix,base)
        else:report['incomplete']=True
        Path(output).write_text(json.dumps(report,indent=2)+'\n')
    return report

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--configuration',default='cf110');p.add_argument('--seconds',type=int,default=300);p.add_argument('--kernel',action='store_true');p.add_argument('--separation',choices=('eager','lazy','off'),default='eager');p.add_argument('--no-minimize-nodes',action='store_true');p.add_argument('--retry-repairs',type=int,default=0);p.add_argument('--enumeration',choices=('default','ilb','tuned'),default='tuned');p.add_argument('--output',type=Path,default=BASE/'full-results.json');a=p.parse_args()
    print(json.dumps(trial(a.configuration,a.seconds,a.output,a.kernel,a.separation,not a.no_minimize_nodes,a.retry_repairs,a.enumeration),indent=2))
