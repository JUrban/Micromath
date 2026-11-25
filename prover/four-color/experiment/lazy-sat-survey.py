#!/usr/bin/env python3
"""Bounded SAT/Kempe trial. Keeps a small report; deletes all generated tables,
CNF bodies and witnesses. No kernel-proof claim, downloads, or axiom changes.
"""
import argparse
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
ROOT=Path(__file__).resolve().parents[3]
BASE=ROOT/'build/four-color'

def load(name):
    spec=importlib.util.spec_from_file_location(name,Path(__file__).with_name(name+'.py'))
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
inputs=load('bulk-input');audit=load('lazy-sat-audit').audit
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('catalog',type=Path)
p.add_argument('--name',default='cf110')
p.add_argument('--seconds',type=int,default=45)
p.add_argument('--output',type=Path,default=BASE/'lazy-sat-results.json')
a=p.parse_args()
if a.seconds<=0:p.error('--seconds must be positive')
entry=next(x for x in inputs.read_catalog(a.catalog) if x[0]==a.name)
name,program,indices=entry;ring=2+program.count('Y')
line=name+' '+' '.join(program)+' | '+' '.join(inputs.contraction(program,indices))+'\n'
report={'scope':'Untrusted finite Kempe obstruction; not a Micromath certificate',
        'name':name,'ring':ring,'budget_seconds':a.seconds,'runs':[]}

def save():
    a.output.write_text(json.dumps(report,indent=2)+'\n')

def command(args,**kwargs):
    return subprocess.run(list(map(str,args)),text=True,capture_output=True,
                          check=True,timeout=max(a.seconds+30,90),**kwargs)

with tempfile.TemporaryDirectory(prefix='lazy-sat-survey-',dir=BASE) as td:
    d=Path(td);prefix=d/name
    prep=command([BASE/'bulk','--initial','--dump',prefix],input=line)
    report['initial_table_preparation']=prep.stdout.strip()
    Path(str(prefix)+'.remaining').unlink()
    common=[BASE/'lazy-sat',ring,str(prefix)+'.initial',str(prefix)+'.contract']
    for label,flags in [('dense',['--dense','--batch','200000']),('sparse',[]),('sparse-prefer-fixed',['--prefer-fixed'])]:
        body=d/'clauses';witness=d/'witness'
        out=command(common+flags+['--seconds',a.seconds,'--cnf',body,'--witness',witness])
        r=json.loads(out.stdout);r.update(mode=label,flags=flags,body_bytes=body.stat().st_size,witness_bytes=witness.stat().st_size)
        if r['result']=='UNSAT':
            checked=command(common+['--check',witness,'--cnf',d/'checked'])
            r['witness_check']=json.loads(checked.stdout)
            # Streaming comparison: don't keep large generated files in RAM.
            with body.open('rb') as f,(d/'checked').open('rb') as g:
                while True:
                    x,y=f.read(65536),g.read(65536)
                    assert x==y
                    if not x:break
            verification=audit(body);assert verification['result']=='UNSAT'
            needed=set(verification.pop('needed_witness_lines'))
            nw=nb=0
            with witness.open() as f:
                for i,line in enumerate(f,1):
                    if i in needed:nw+=len(line.split())-2;nb+=len(line.encode())
            verification.update(needed_pattern_witnesses=nw,needed_witness_bytes=nb)
            r['independent_dual_horn_audit']=verification
        report['runs'].append(r);save()
        print(label,json.dumps({k:v for k,v in r.items() if k not in ('witness_check','independent_dual_horn_audit')}),flush=True)
        body.unlink();witness.unlink()
        if (d/'checked').exists():(d/'checked').unlink()
print('Saved',a.output,'; temporary tables and certificates removed.')
