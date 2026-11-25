#!/usr/bin/env python3
"""Checked all-graph costs in bounded batches, deleting certificates immediately.

Structure+encoding is the current validator. Tuple writes are an unfinished
construction alternative, not additional obligations to add to that validator.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile
import time

ROOT=Path(__file__).resolve().parents[3]
BASE=ROOT/'build/four-color'


def load(name,path):
    spec=importlib.util.spec_from_file_location(name,ROOT/path)
    module=importlib.util.module_from_spec(spec);sys.modules[name]=module
    spec.loader.exec_module(module);return module


pilot=load('survey_tuple','tests/test-four-color-tuple-patch.py')
source=load('survey_structure','prover/four-color/experiment/structure-input.py')


def limits():
    resource.setrlimit(resource.RLIMIT_AS,(1024**3,)*2)
    resource.setrlimit(resource.RLIMIT_FSIZE,(32*1024**2,)*2)


def run(command,**kw):
    before=resource.getrusage(resource.RUSAGE_CHILDREN);start=time.monotonic()
    r=subprocess.run(list(map(str,command)),capture_output=True,timeout=20,preexec_fn=limits,**kw)
    after=resource.getrusage(resource.RUSAGE_CHILDREN)
    if r.returncode:raise RuntimeError(f'{command[0]} exit {r.returncode}: {r.stderr[-2000:].decode(errors="replace")}')
    return r.stdout,dict(exit=0,wall_seconds=time.monotonic()-start,
        cpu_seconds=after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime,
        cumulative_child_peak_rss_kib=after.ru_maxrss)


def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--mode',choices=('structure','tuple','both'),default='both')
    p.add_argument('--batch-size',type=int,default=6)
    p.add_argument('--limit',type=int,default=633)
    p.add_argument('--offset',type=int,default=0)
    a=p.parse_args()
    if not 1<=a.batch_size<=16 or not 1<=a.limit<=633 or a.offset<0:p.error('invalid bounded survey range')
    catalog=BASE/'reference/configurations.v'
    entries=list(pilot.inputs.read_catalog(catalog));assert len(entries)==633
    entries=entries[a.offset:a.offset+a.limit];assert entries
    a.output.mkdir(parents=True,exist_ok=False)
    modes=['structure','tuple'] if a.mode=='both' else [a.mode]
    result=dict(scope=__doc__,catalog_sha256=digest(catalog),selected=[e[0] for e in entries],
        batch_size=a.batch_size,all_633=len(entries)==633,workloads={},complete=False)
    env=dict(os.environ,MM4CT_KERNEL_CALL_BUDGET='6000000')

    def save():
        (a.output/'summary.json').write_text(json.dumps(result,indent=2)+'\n')

    save()
    for mode in modes:
        binary=BASE/('structure-certificate' if mode=='structure' else 'tuple-patch-pilot')
        rows=[];result['workloads'][mode]=dict(binary_sha256=digest(binary),batches=rows,complete=False)
        for first in range(0,len(entries),a.batch_size):
            selected=entries[first:first+a.batch_size]
            with tempfile.TemporaryDirectory(prefix='graph-cost-',dir=BASE) as tmp:
                d=Path(tmp);prefix=d/'proof'
                if mode=='structure':
                    paths=[]
                    for j,(_,program,indices) in enumerate(selected):
                        graph=source.source.maps.configuration(program,indices,with_map=True)
                        fields=source.orbit_witnesses(source.witnesses(graph))
                        path=d/f'input{j}';source.write(path,fields);paths.append(path)
                    (d/'input').write_text(f'MM4CT-STRUCTURE-BATCH-1 {len(paths)}\n'+'\n'.join(map(str,paths))+'\n')
                    command=[binary,d/'input',prefix,'--batch','--indexed-orbits','--with-encoding']
                else:
                    finals=[]
                    for name,program,indices in selected:
                        state=pilot.MeasuredTrace(instructions=True).run(program)
                        expected=pilot.reference.configuration(program,indices,with_map=True)['dart_map']
                        for field,value in state.map(indices).items():assert value==expected[field],(name,field)
                        # Three final canonical tables per graph. Keep them next
                        # to the graph's trace, so later graphs may reuse them.
                        pilot.write(d/'piece',state.records)
                        finals.extend((d/'piece').read_text().splitlines()[1:])
                        n=len(state.edge)
                        for table in (state.edge,state.node,state.face):
                            tree=pilot.padded(table);depth=len(tree).bit_length()-1
                            finals.append(' '.join(map(str,['F',depth,*tree,n,*table])))
                    (d/'input').write_text(f'MM4CT-TUPLE-PATCH-1 {len(finals)}\n'+'\n'.join(finals)+'\n')
                    command=[binary,d/'input',prefix,'--numeric-writes']
                _,generation=run(command,env=env)
                dump,proof=prefix.with_suffix('.umd'),prefix.with_suffix('.ump')
                text,check=run([ROOT/'check-solution',dump,proof]);assert b'challenge proven' in text
                shutil.copyfile(dump,d/'challenge.umd')
                with proof.open('rb') as stream:
                    text,independent=run([BASE/'independent-check'],stdin=stream,cwd=d)
                assert b'challenge proven' in text
                row=json.loads(prefix.with_suffix('.json').read_text())
                row.update(graphs=[e[0] for e in selected],proof_bytes=proof.stat().st_size,dump_bytes=dump.stat().st_size,
                    proof_sha256=digest(proof),input_sha256=digest(d/'input'),
                    generation=generation,check=check,independent=independent)
                if mode=='structure':
                    row['per_graph']=[dict(name=selected[j][0],**json.loads((d/f'proof.case{j}.json').read_text())) for j in range(len(selected))]
                    assert sum(row['case_calls'])+row['setup']+row['assembly']+row['export_finalization']==row['generated'],row
                    row['case_finalization']=sum(row['case_calls'])-sum(g['generated'] for g in row['per_graph'])
                    for key in ('schema_preparation','constant_calls','boolean_preparation','evaluation_calls','encoding_calls'):
                        row[key]=sum(g[key] for g in row['per_graph'])
                rows.append(row)
                save()
            print(f'{mode}: {first+len(selected)}/{len(entries)} checked; batch {row["generated"]:,} calls / {row["exported"]:,} steps',flush=True)
        seen=[name for r in rows for name in r['graphs']]
        assert seen==[e[0] for e in entries] and len(seen)==len(set(seen))
        keys=['generated','exported','proof_bytes']
        keys+=['schema_preparation','constant_calls','boolean_preparation','evaluation_calls','encoding_calls','assembly','setup','case_finalization','export_finalization'] if mode=='structure' else [
            'declaration_calls','numbering_initialization','accessor_preparation','patch_preparation','reads','updates','final_views','claim_closure','export_finalization']
        result['workloads'][mode]['total']={k:sum(r[k] for r in rows) for k in keys}
        result['workloads'][mode]['resources']=dict(
            generation_wall_seconds=sum(r['generation']['wall_seconds'] for r in rows),
            generation_cpu_seconds=sum(r['generation']['cpu_seconds'] for r in rows),
            checking_cpu_seconds=sum(r[k]['cpu_seconds'] for r in rows for k in ('check','independent')),
            maximum_certificate_bytes=max(r['proof_bytes'] for r in rows),
            maximum_theorem_space=max(r['slots' if mode=='structure' else 'theorem_space'] for r in rows),
            # ru_maxrss is cumulative across child processes; do not describe
            # this as a fresh measurement for each workload.
            cumulative_child_peak_rss_kib=max(r['generation']['cumulative_child_peak_rss_kib'] for r in rows))
        result['workloads'][mode]['complete']=True;save()
    result['complete']=True;save()
    print(json.dumps({k:v['total'] for k,v in result['workloads'].items()},indent=2))


if __name__=='__main__':main()
