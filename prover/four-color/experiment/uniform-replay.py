#!/usr/bin/env python3
"""Close the reference uniform source-score bound with live exclusions.

This retains only fixed mathematical assumptions. All finite rule support,
source bounds, source matches, color/Kempe/SAT and reflection work is replayed.
Large proof bytes go directly to both checkers by default.
"""
import argparse
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2];BASE=ROOT/'build/four-color'

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output',type=Path,required=True)
    p.add_argument('--seconds',type=int,default=300);p.add_argument('--memory-mib',type=int,default=1536)
    p.add_argument('--compact',action='store_true',help='pruned export (higher memory; temporary proof stored on disk)')
    p.add_argument('--score-only',action='store_true',help='stop at the uniform transfer bound instead of the degree exclusion')
    a=p.parse_args()
    if int(subprocess.check_output(['du','-s',ROOT],text=True).split()[0])*1024>4*1024**3:
        raise RuntimeError('prune reproducible artifacts before uniform replay')
    spec=importlib.util.spec_from_file_location('source_bound',HERE/'source-bound-input.py')
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
    cases,search=m.cases(BASE/'reference/configurations.v')
    selected=sorted({name for row in search for name in row['source_configs']})
    originals=sorted({name.split('/')[0] for name in selected})
    mirrors=sorted({name.split('/')[0] for name in selected if '/mirror' in name})
    with tempfile.TemporaryDirectory(prefix='uniform-replay-',dir=BASE) as temporary:
        source=Path(temporary)/'input';m.write_uniform(source,m.g.p.tup(5,9,5,cases))
        command=[sys.executable,HERE/'diagram-batch.py','--shared-only','--uniform-bound',source,
                 '--configurations',*originals,'--seconds',str(a.seconds),'--memory-mib',str(a.memory_mib),
                 '--output',a.output]
        if mirrors:command+=['--reflect-configurations',*mirrors]
        if not a.score_only:command+=['--degree-cap']
        if not a.compact:command+=['--pipe']
        subprocess.run(command,check=True)
    report=a.output/'summary.json';value=json.loads(report.read_text())
    value.update(source_bound=5,arity_support=[5,9],degree_cap=not a.score_only,configuration_sources=selected,search=search)
    report.write_text(json.dumps(value,indent=2)+'\n')

if __name__=='__main__':main()
