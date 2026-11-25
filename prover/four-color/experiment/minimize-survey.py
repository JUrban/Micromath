#!/usr/bin/env python3
"""Measure SAT replay at the theory-solver conflict interface.
The primary metric takes each emitted conflict as an input clause, as for the
original experiment. An optional comparison derives it through the old wide-cut
interface. Graph/Kempe soundness remains separate; all artifacts temporary.
"""
import argparse
import importlib.util
import json
from pathlib import Path
import tempfile
ROOT=Path(__file__).resolve().parents[3];BASE=ROOT/'build/four-color'
def load(name):
    s=importlib.util.spec_from_file_location(name,Path(__file__).with_name(name+'.py'));m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
survey=load('symbolic-survey');replay=load('symbolic-replay');conflict=load('conflict-proof')

def trial(output):
    report={'scope':'Primary: Boolean replay given emitted theory conflicts. Optional bridge derives reduced conflicts from original wide ones. Graph/Kempe justification remains a separate obligation','cases':[]}
    with tempfile.TemporaryDirectory(prefix='minimize-survey-',dir=BASE) as td:
        d=Path(td);g,_=survey.graph_fixture(d);base=d/'bool.umd';replay.measured([ROOT/'build-axioms','--fragment','bool',base])
        for name,word,fixed in [('14-active','01210103232301',2),('12-active','01010101020213',3)]:
            for mode in ('cut','trim','short','prime'):
                p=d/'case';producer=json.loads(survey.run([BASE/'symbolic-kempe',g,word,fixed,p,'--conflicts',mode]));assert producer['result']=='COVERED'
                survey.check.check_kempe(g,Path(str(p)+'.witness'),Path(str(p)+'.coverage.cnf'))
                lrat=survey.prove_cnf(p)
                if mode=='cut':combined=dict(lrat,minimization_rup_additions=0,minimization_unit_hints=0);target=p
                else:
                    target=d/'original';combined=conflict.compose(p,target)
                    Path(str(target)+'.cnf').replace(Path(str(target)+'.coverage.cnf'))
                row={'case':name,'mode':mode,'producer':producer,'final_coverage_lrat':lrat,**replay.replay(p,base)}
                # An alternative implementation path, NOT an inherent extra
                # cost of direct theory justification for a short conflict.
                if mode!='cut':row['wide_conflict_bridge']={'lrat':combined,**replay.replay(target,base)}
                report['cases'].append(row);Path(output).write_text(json.dumps(report,indent=2)+'\n')
                q=row['proof'];print(f"{name} {mode}: {producer['cover_masks']} masks, {producer['blocks']} clauses / {producer['block_literals']} literals; {lrat['rup_additions']} RUP additions at the theory interface; {q['generated_calls']:,} calls / {q['exported_steps']:,} exported / {q['certificate_bytes']:,} bytes",flush=True)
    return report
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output',type=Path,default=BASE/'minimize-results.json');a=p.parse_args();trial(a.output)
    print('Checked report:',a.output,'; all temporary proofs removed.')
