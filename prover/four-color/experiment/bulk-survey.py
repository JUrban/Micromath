#!/usr/bin/env python3
"""Measure shared mathematical operations, NOT Micromath kernel steps.
No network or proof artifacts. The input is the pinned reference catalog.
"""
import argparse
import csv
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import re
import subprocess
import time
ROOT=Path(__file__).resolve().parents[3];BASE=ROOT/'build/four-color'
spec=importlib.util.spec_from_file_location('bulk_input',Path(__file__).with_name('bulk-input.py'))
module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('catalog',type=Path);args=parser.parse_args()
catalog=module.read_catalog(args.catalog)
lines={name:name+' '+' '.join(p)+' | '+' '.join(module.contraction(p,indices))+'\n' for name,p,indices in catalog}
rings={name:2+p.count('Y') for name,p,_ in catalog}
report={'scope':'Untrusted exact set-level computation; operation counts are not kernel steps or a completed four-color proof',
        'catalog_sha256':hashlib.sha256(args.catalog.read_bytes()).hexdigest(),'initial_batches':[],'samples':[],'comparisons':[]}
def run(names,flags):
    start=time.monotonic()
    try:
        p=subprocess.run([BASE/'bulk','--limit','8000000',*flags],input=''.join(lines[n] for n in names),text=True,capture_output=True,timeout=40)
    except subprocess.TimeoutExpired:return {'names':names,'flags':flags,'error':'timeout'}
    if p.returncode:return {'names':names,'flags':flags,'error':p.stderr[-600:],'seconds':time.monotonic()-start}
    rows=list(csv.DictReader(io.StringIO(p.stdout)))
    for row in rows:
        for k in list(row):
            if k!='name':row[k]=int(row[k])
    operations={n:{'new':int(a),'hits':int(b),'shortcuts':int(c)} for n,a,b,c in re.findall(r'OPS (\w+) new=(\d+) hits=(\d+) shortcuts=(\d+)',p.stderr)}
    return {'names':names,'flags':flags,'rows':rows,'operations':operations,'cpu_seconds':float(re.search(r'CPU ([.\d]+)',p.stderr)[1]),
            'seconds':time.monotonic()-start,'nodes':rows[-1]['total_nodes'],'distinct_operations':rows[-1]['total_operations']}
def save(): (BASE/'bulk-results.json').write_text(json.dumps(report,indent=2)+'\n')
def initial(names):
    result=run(names,['--initial'])
    if 'error' in result and len(names)>1:
        k=len(names)//2;initial(names[:k]);initial(names[k:]);return
    report['initial_batches'].append(result);save()
    print('initial',len(names),'configs',result.get('distinct_operations',result.get('error')),flush=True)
for ring in range(6,15):initial([n for n in lines if rings[n]==ring])
# Cross-check the independent explicit trace census already produced by estimate.py.
expected={r['name']:int(r['extendable']) for r in csv.DictReader((BASE/'catalog-workload.csv').open())}
actual={r['name']:r['initial'] for b in report['initial_batches'] if 'rows' in b for r in b['rows']}
assert actual==expected
for ring in range(6,15):
    names=[n for n in lines if rings[n]==ring]
    for i in sorted({0,(len(names)-1)//2,len(names)-1}):
        name=names[i];result=run([name],[]);report['samples'].append(result);save()
        if 'rows' in result:assert result['rows'][0]['uncovered']==0,(name,result)
        print('closure',name,result.get('distinct_operations',result.get('error')),flush=True)
for names in (['cf001','cf002','cf006','cf328'],):
    for flags in ([],['--plain'],['--rotate'],['--finish'],['--binary'],['--blocked'],['--audit']):
        result=run(names,flags);report['comparisons'].append(result);save()
        print('comparison',flags,result.get('distinct_operations',result.get('error')),flush=True)
report['totals']={'initial_distinct_operations':sum(b.get('distinct_operations',0) for b in report['initial_batches']),
                  'initial_configs':len(actual),'closure_samples_completed':sum('rows' in b for b in report['samples']),
                  'closure_samples_attempted':len(report['samples'])}
import statistics
counts={r:sum(rings[n]==r for n in lines) for r in range(6,15)}
costs={r:[b['distinct_operations'] for b in report['samples'] if 'rows' in b and b['rows'][0]['ring']==r] for r in range(6,15)}
report['scenario']={'scope':'Per-configuration sample extrapolation, not a bound; no cross-configuration reuse credit, not kernel steps',
    'distinct_operations':{name:int(sum(counts[r]*fun(v) for r,v in costs.items() if v)) for name,fun in [('min_sample',min),('median_sample',statistics.median),('max_sample',max)]}}
save();print(json.dumps(report['totals']));print(json.dumps(report['scenario']))
