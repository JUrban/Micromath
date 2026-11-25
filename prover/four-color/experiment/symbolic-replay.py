#!/usr/bin/env python3
"""Replay symbolic coverage LRAT through Micromath, using only Boolean axioms.
The resulting theorem refutes the explicit CNF. Graph/Kempe interpretation and
witness soundness remain separate mathematical obligations, checked here only
at host level. Temporary .umd/.ump/CNF/LRAT artifacts are removed.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
ROOT=Path(__file__).resolve().parents[3];BASE=ROOT/'build/four-color'
spec=importlib.util.spec_from_file_location('symbolic_survey',Path(__file__).with_name('symbolic-survey.py'))
survey=importlib.util.module_from_spec(spec);spec.loader.exec_module(survey)

def measured(args,expected=0):
    start=time.perf_counter()
    with tempfile.TemporaryFile(mode='w+') as log:
        env=os.environ.copy();env['MICROMATH_SLOT_STATS']='1'
        child=subprocess.Popen(list(map(str,args)),stdout=log,stderr=log,env=env)
        _,status,usage=os.wait4(child.pid,0)
        child.returncode=os.waitstatus_to_exitcode(status)
        log.seek(0);text=log.read()
    assert child.returncode==expected,(args,child.returncode,text[-5000:])
    return {'seconds':time.perf_counter()-start,'cpu_seconds':usage.ru_utime+usage.ru_stime,
            'peak_rss_kib':usage.ru_maxrss,'log':text}

def replay(prefix,base):
    cnf=Path(str(prefix)+'.coverage.cnf');umd=Path(str(prefix)+'.umd');ump=Path(str(prefix)+'.ump')
    lrat=Path(str(prefix)+'.lrat')
    imported=measured([ROOT/'sat/build-challenge',base,cnf,umd])
    proof=measured([ROOT/'sat/prove-lrat',umd,lrat,ump])
    check=measured([ROOT/'check-solution',umd,ump]);assert 'challenge proven' in check['log']
    slots=measured([ROOT/'proof-slots',ump]);highest=int(slots['log'].strip())
    prepared=re.search(r'Preparation (\d+), initial clause proofs (\d+), initial clause import/global facts (\d+), RUP (\d+) kernel calls',proof['log'])
    exported=re.search(r'exported (\d+) of (\d+) kernel steps',proof['log'])
    assert prepared and exported,proof
    names=('library_preparation','initial_clause_proofs','initial_clause_import','rup_calls')
    proof.update(zip(names,map(int,prepared.groups())))
    proof['exported_steps'],proof['generated_calls']=map(int,exported.groups())
    proof['outside_calls']=proof['generated_calls']-sum(proof[n] for n in names)
    assert proof['outside_calls']>=0
    proof['problem_setup_calls']=proof['initial_clause_proofs']+proof['initial_clause_import']
    rows=[json.loads(s[6:]) for s in proof['log'].splitlines() if s.startswith('SLOTS ')]
    proof['peak_live_theorems']=max(row['peak_live'] for row in rows)
    proof['highest_exported_slot']=highest;proof['certificate_bytes']=ump.stat().st_size
    proof['cnf_sha256']=hashlib.sha256(cnf.read_bytes()).hexdigest()
    proof['challenge_sha256']=hashlib.sha256(umd.read_bytes()).hexdigest()
    proof['proof_sha256']=hashlib.sha256(ump.read_bytes()).hexdigest()
    proof['log']='\n'.join(line for line in proof['log'].splitlines() if not line.startswith('SLOTS '))
    return {'import':imported,'proof':proof,'check':check}

def trial(output,with_coloring=False,conflicts="prime"):
    report={'scope':'Kernel-checked Boolean refutations of explicit coverage CNFs; not graph-theoretic Kempe soundness or full reducibility',
            'axiom_fragment':'bool','cases':[]}
    with tempfile.TemporaryDirectory(prefix='symbolic-replay-',dir=BASE) as td:
        d=Path(td);base=d/'bool.umd';graph,_=survey.graph_fixture(d)
        measured([ROOT/'build-axioms','--fragment','bool',base])
        cases=[('kempe-14','01210103232301',2),('kempe-12','01010101020213',3)]
        if with_coloring:cases.append(('color-projection',None,None))
        for name,word,fixed in cases:
            prefix=d/name
            if word:
                production=json.loads(survey.run([BASE/'symbolic-kempe',graph,word,fixed,prefix,'--conflicts',conflicts]))
                assert production['result']=='COVERED' and production['source_extends']==0
                survey.check.check_kempe(graph,Path(str(prefix)+'.witness'),Path(str(prefix)+'.coverage.cnf'))
            else:
                production=json.loads(survey.run([BASE/'color-cubes',graph,prefix]));assert production['result']=='COMPLETE'
                survey.check.check_cubes(graph,Path(str(prefix)+'.cubes'),Path(str(prefix)+'.coverage.cnf'))
            lrat=survey.prove_cnf(prefix)
            row={'name':name,'producer':production,'lrat':lrat,**replay(prefix,base)}
            report['cases'].append(row)
            Path(output).write_text(json.dumps(report,indent=2)+'\n')
            p=row['proof'];print(f"{name}: {lrat['rup_additions']} RUP additions; {p['generated_calls']:,} generated / {p['exported_steps']:,} exported kernel steps / {p['certificate_bytes']:,} bytes; independently checked",flush=True)
        wrong=measured([ROOT/'check-solution',d/'kempe-14.umd',d/'kempe-12.ump'],expected=1)
        assert 'invalid solution' in wrong['log']
        report['cross_challenge_rejected']=True
        proof=d/'kempe-14.ump';bad=d/'truncated.ump';bad.write_bytes(proof.read_bytes()[:-1])
        invalid=measured([ROOT/'check-solution',d/'kempe-14.umd',bad],expected=1)
        assert 'invalid solution' in invalid['log']
        report['truncated_proof_rejected']=True
        Path(output).write_text(json.dumps(report,indent=2)+'\n')
    return report

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--with-coloring',action='store_true');p.add_argument('--conflicts',choices=['cut','trim','short','prime'],default='prime')
    p.add_argument('--output',type=Path,default=BASE/'symbolic-kernel-results.json');args=p.parse_args()
    trial(args.output,args.with_coloring,args.conflicts)
    print('Report:',args.output,'; temporary proof artifacts removed.')
