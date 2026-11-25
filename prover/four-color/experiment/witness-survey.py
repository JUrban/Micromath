#!/usr/bin/env python3
"""Witness-first SAT experiment. No bulk pruning or survivor tables are read.

Every theory input has a fixed coloring, cut, or switch-to-earlier-witness
argument. SAT coverage of switch arguments is included in the cost, not hidden
in a host set computation. Generic graph/Kempe semantics are not kernel-proved.
"""
import argparse
import gzip
import json
import resource
import subprocess
import tempfile
import time
from pathlib import Path
import importlib.util

HERE=Path(__file__).parent
ROOT=HERE.parents[2]
BASE=ROOT/'build/four-color'


def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m


def trial(name,seconds,output,kernel=False,resume=None,search_only=False,lrat_mb=3000):
    output.mkdir(parents=True,exist_ok=False)
    started=time.perf_counter()
    report={'configuration':name,'scope':'Witness-first host theory audit plus Boolean certificates; generic graph/Kempe semantics not kernel-proved.',
            'bulk_tables_used':False,'lex_order':'contract endpoints, boundary, remaining interior',
            'limits':{'generation_seconds':seconds,'address_space_MiB':1536,'single_file_MB':lrat_mb}}
    def save():
        report['seconds']=time.perf_counter()-started
        (output/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def run(args):
        p=subprocess.run(list(map(str,args)),text=True,capture_output=True,timeout=seconds+5)
        assert p.returncode==0,(args,p.returncode,p.stderr[-2000:])
        return json.loads(p.stdout),p.stderr
    check=module('full-check');survey=module('symbolic-survey');replay=module('symbolic-replay')
    local=ROOT/f'prover/four-color/data/{name}.config'
    if local.exists():
        tokens=local.read_text().split();k=int(tokens[2]);program=tokens[3+k:-1];indices=list(map(int,tokens[3:3+k]))
    else:
        _,program,indices=next(row for row in module('bulk-input').read_catalog(BASE/'reference/configurations.v') if row[0]==name)
    g=survey.drawing.configuration(program,indices)
    assert len(g['contract'])==1,'single selected edge experiment'
    with tempfile.TemporaryDirectory(prefix='witness-',dir=BASE) as td:
        d=Path(td);graph=d/'graph';seed=d/'seed';prefix=d/'full'
        graph.write_text(f'FC-GRAPH 1 {g["vertices"]} {len(g["ring"])} {len(g["edges"])}\n'+' '.join(map(str,g['ring']))+'\n'+'\n'.join(f'{a} {b}' for a,b in g['edges'])+'\n')
        report['seeds'],_=run([BASE/'color-cubes',graph,seed,'--seconds',seconds])
        assert report['seeds']['result']=='COMPLETE'
        resume_options=[]
        if resume:
            loaded=d/'resume';loaded.mkdir()
            for path in resume.glob('full.*.gz'):
                (loaded/path.stem).write_bytes(gzip.decompress(path.read_bytes()))
            resume_options=['--resume',loaded/'full'];report['resumed_from']=str(resume)
        report['phase']='witness discovery';save()
        with (output/'progress.log').open('w') as log:
            p=subprocess.run(list(map(str,[BASE/'full-diagram',graph,str(seed)+'.cubes',*g['contract'][0],prefix,
                                         '--seconds',seconds,'--retry-repairs','100',*resume_options])),text=True,stdout=subprocess.PIPE,stderr=log,timeout=seconds+5)
        assert p.returncode==0,(p.returncode,(output/'progress.log').read_text()[-2000:])
        report['production']=json.loads(p.stdout);report['phase']='independent witness and SAT coverage audit';save()
        # Preserve compact replayable discovery inputs, not generated proof files.
        for path in [graph,Path(str(seed)+'.cubes'),Path(str(seed)+'.coverage.cnf'),
                     *sorted(d.glob('full.*'))]:
            if path.suffix=='.lrat':continue
            if path.suffix=='.cnf' and not (path.name in ('seed.coverage.cnf','full.coverage.cnf') or path.name.endswith('.base.cnf')):continue
            with gzip.open(output/(path.name+'.gz'),'wb') as f:f.write(path.read_bytes())
        if search_only:
            report['phase']='witness discovery only; audit pending';save();return report
        results=[]
        if kernel:
            base=d/'bool.umd';replay.measured([ROOT/'build-axioms','--fragment','bool',base])
        def measure_disk():
            current=sum(p.stat().st_size for p in d.iterdir() if p.is_file())
            report['sampled_peak_temporary_bytes']=max(current,report.get('sampled_peak_temporary_bytes',0))
        def batch_checked(pp,delta,batch):
            measure_disk()
            if kernel:
                row={'part':f'switch-coverage-{delta}-{batch["batch"]}',**replay.replay(pp,base)};results.append(row)
                measure_disk()
                for ext in ('.umd','.ump'):Path(str(pp)+ext).unlink()
                report['micromath']=results
            save()
        try:
            report['audit']=check.audit(graph,seed,prefix,tuple(g['contract'][0]),coverage=True,batch_checked=batch_checked)
        except Exception as error:
            report['phase']='audit failed';report['error']=repr(error);save();raise
        path=Path(str(prefix)+'.witnesses.json')
        with gzip.open(output/(path.name+'.gz'),'wb') as f:f.write(path.read_bytes())
        report['phase']='Boolean kernel replay';save()
        if report['production']['result']=='COMPLETE':
            report['final_LRAT']=survey.prove_cnf(prefix)
            if kernel:results.append({'part':'final-refutation',**replay.replay(prefix,base)})
            measure_disk()
        else:report['incomplete']=True
        if results:
            report['micromath']=results
            report['Boolean_totals']={k:sum(row['proof'][k] for row in results)
                                      for k in ('generated_calls','exported_steps','certificate_bytes')}
        report['phase']='checked';save()
    return report


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--configuration',default='cf219');p.add_argument('--seconds',type=int,default=120)
    p.add_argument('--output',type=Path,required=True);p.add_argument('--kernel',action='store_true')
    p.add_argument('--resume',type=Path);p.add_argument('--search-only',action='store_true')
    p.add_argument('--lrat-limit-mb',type=int,default=3000)
    a=p.parse_args()
    resource.setrlimit(resource.RLIMIT_AS,(1536*1024**2,)*2)
    if not 1<=a.lrat_limit_mb<=3000:p.error('--lrat-limit-mb must be 1..3000')
    resource.setrlimit(resource.RLIMIT_FSIZE,(a.lrat_limit_mb*1000**2,)*2)
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    print(json.dumps(trial(a.configuration,a.seconds,a.output,a.kernel,a.resume,a.search_only,a.lrat_limit_mb),indent=2))
