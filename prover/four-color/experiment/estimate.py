#!/usr/bin/env python3
"""Untrusted workload census and explicit extrapolation, not a 4CT certificate.
No downloads. Supply the pinned reference configurations.v (see data/NOTICE.md).
Large sample artifacts are temporary; preserve only CSV/JSON measurements.
"""
import argparse
import hashlib
import csv
import io
import json
from pathlib import Path
import re
import statistics
import subprocess
import tempfile
import time

ROOT=Path(__file__).resolve().parents[3]
BASE=ROOT/'build/four-color'
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('catalog',type=Path)
parser.add_argument('--samples-per-ring',type=int,default=3)
args=parser.parse_args()
assert 1<=args.samples_per_ring<=5
programs=dict(re.findall(r'Definition (cf\d+) := Config\*?\s+[\d\s]+(H[^.]+)\.',args.catalog.read_text()))
assert len(programs)==633
programs={n:' '.join(p.split()) for n,p in programs.items()}
text=''.join(n+' '+p+'\n' for n,p in programs.items())
start=time.monotonic()
census=subprocess.run([BASE/'workload','--dag'],input=text,text=True,capture_output=True,check=True,timeout=120)
rows=list(csv.DictReader(io.StringIO(census.stdout)))
assert len(rows)==633
for row in rows:
    for key in ('ring','states','extendable','missing','min_rows','max_rows'):row[key]=int(row[key])
assert {x['name']:x['extendable'] for x in rows if x['name'] in ('cf001','cf002','cf006','cf328')}=={'cf001':16,'cf002':39,'cf006':266,'cf328':500}
(BASE/'catalog-workload.csv').write_text(census.stdout)
report={'scope':'Untrusted census; sampled assumption-based coverage proofs; extrapolation is not a bound on full 4CT',
        'catalog_seconds':time.monotonic()-start,
        'catalog_sha256':hashlib.sha256(args.catalog.read_bytes()).hexdigest(),
        'initial_table_dag':{'distinct_nodes':int(rows[-1]['dag_nodes']),'unfolded_node_visits':int(rows[-1]['dag_visits']),
                             'scope':'Initial trace-set representation only, not operation costs or a kernel proof'},
        'totals':{k:sum(x[k] for x in rows) for k in ('states','extendable','missing','min_rows','max_rows')},'rings':{},'samples':[]}
with tempfile.TemporaryDirectory(prefix='estimate-',dir=BASE) as directory:
    d=Path(directory)
    for ring in range(6,15):
        group=[x for x in rows if x['ring']==ring]
        picked=sorted({(i*(len(group)-1))//max(1,args.samples_per_ring-1) for i in range(args.samples_per_ring)})
        measurements=[]
        for index in picked:
            name=group[index]['name'];step=d/'sample.step';prefix=d/'proof'
            sample=subprocess.run([BASE/'workload','--sample',step],input=name+' '+programs[name]+'\n',text=True,capture_output=True,timeout=30)
            if sample.returncode:
                report['samples'].append({'name':name,'ring':ring,'failed':sample.stderr[-1000:]});continue
            p=subprocess.run([BASE/'coverage-experiment',step,prefix],text=True,capture_output=True,timeout=30)
            if p.returncode:
                report['samples'].append({'name':name,'ring':ring,'failed':p.stderr[-1000:]});continue
            check=subprocess.run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')],text=True,capture_output=True,check=True)
            assert 'challenge proven' in check.stdout
            m=re.search(r'generated=(\d+) exported=(\d+)',p.stdout)
            masks=int(re.search(r'witnesses=(\d+)',p.stdout)[1])
            measurement={'name':name,'ring':ring,'partition_rows':int(step.read_text().splitlines()[0].split()[-1]),
                         'masks':masks,'generated':int(m[1]),'exported':int(m[2]),
                         'bytes':prefix.with_suffix('.ump').stat().st_size,
                         'cpu_seconds':float(re.search(r'CPU=([.\d]+)',p.stdout)[1]),'log':p.stdout.strip()}
            report['samples'].append(measurement);measurements.append(measurement)
            print(name,measurement['generated'],measurement['exported'],f'{masks} masks',flush=True)
        summary={'configurations':len(group),'missing':sum(x['missing'] for x in group),'samples':len(measurements)}
        if measurements:
            for k in ('generated','exported','bytes','cpu_seconds'):
                values=[m[k] for m in measurements]
                summary[k]={'min':min(values),'median':statistics.median(values),'max':max(values)}
        report['rings'][str(ring)]=summary
report['scenario']={
    'assumption':'Every initially nonextendable state is processed separately at a sampled first-generation cost for its ring. No cross-state sharing credit. Excludes initial-coloring proofs, contractions, discharging and mathematical library proofs. Samples are not random and do not bound later eliminations.',
    **{metric:{q:sum(r['missing']*r[metric][q] for r in report['rings'].values() if r['samples']) for q in ('min','median','max')} for metric in ('generated','exported','bytes','cpu_seconds')}}
(BASE/'estimate-results.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report['totals']))
print(json.dumps(report['scenario'],indent=2))
