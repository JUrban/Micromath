#!/usr/bin/env python3
"""Bounded replay of archived charge obligations with the signed compiler.

Reports every requested case, including resource failures. This is constructor
and instance coverage, not a proof of a complete degree presentation. No source
exclusion is imported as an axiom; it remains in the checked bound's premise.
"""
import argparse
from collections import Counter
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('archive',HERE/'semantic-archive-probe.py')
archive=importlib.util.module_from_spec(spec);spec.loader.exec_module(archive)
probe=archive.sat;ROOT=probe.ROOT;BASE=ROOT/'build/four-color'
spec=importlib.util.spec_from_file_location('bound_options',HERE/'bound-options.py')
options=importlib.util.module_from_spec(spec);spec.loader.exec_module(options)
FLAGS=options.SIGNED_FLAGS
spec=importlib.util.spec_from_file_location('stream_check',HERE/'stream-check.py')
stream_check=importlib.util.module_from_spec(spec);spec.loader.exec_module(stream_check)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--degrees',type=int,nargs='+',default=[7,8,9],choices=range(5,12))
    p.add_argument('--cap',type=int,default=0)
    p.add_argument('--bounds',type=int,nargs='+',help='otherwise all bounds of the chosen cap')
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--select-only',action='store_true')
    p.add_argument('--hubcap',action='store_true',help='prove the complete selected hubcap, streaming to both checkers')
    a=p.parse_args()
    if a.cap<0 or a.bounds and min(a.bounds)<0:p.error('negative index')
    if a.hubcap and a.bounds:p.error('--hubcap requires all its bounds')
    a.output.mkdir(parents=True,exist_ok=False)
    env=options.signed_environment(integrated=a.hubcap)
    env['MM4CT_KERNEL_CALL_BUDGET']='6000000'
    binary=BASE/('hubcap-assembly-certificate' if a.hubcap else 'guarded-bound-certificate')
    result=dict(scope=__doc__,options=env.keys() & {'MM4CT_'+k for k in FLAGS},
                binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest(),cases=[],complete=False)
    result['options']=sorted(result['options'])
    def save():
        (a.output/'summary.json').write_text(json.dumps(result,indent=2)+'\n')
    save()
    for degree in a.degrees:
        hubcap=probe.analysis.archive_hubcap(BASE/f'degree{degree}-archive/presentation.gz',a.cap)
        cases=[hubcap] if a.hubcap else hubcap[1][1]
        for bound in a.bounds if a.bounds is not None else range(len(cases)):
            case=cases[bound]
            bounds=case[1][1] if a.hubcap else [case]
            fields=probe.gb.qm.fields(bounds[0][0])
            nodes=[n for c in bounds for n in probe.gb.qm.fields(c[0])[5]]
            row=dict(degree=degree,cap=a.cap,bound=bound,nodes=len(nodes),
                     kinds=dict(Counter(probe.gb.qm.fields(n)[2] for n in nodes)),
                     matches=sum(len(c[1]) for c in bounds),
                     allowance=None if a.hubcap else fields[3]-fields[4],checked=False,
                     whole_hubcap=a.hubcap)
            result['cases'].append(row)
            if not a.select_only:
                with tempfile.TemporaryDirectory(prefix='semantic-coverage-',dir=BASE) as tmp:
                    d=Path(tmp);source=d/'input';prefix=d/'proof'
                    if a.hubcap:source.write_text('MM4CT-HUBCAP-ASSEMBLY-1 1\n'+probe.gb.p.encode(case)+'\n')
                    else:probe.gb.write(source,[case])
                    row['input_sha256']=hashlib.sha256(source.read_bytes()).hexdigest()
                    start=time.monotonic()
                    try:
                        if a.hubcap:
                            logs=a.output/f'degree{degree}-cap{a.cap}'
                            logs.mkdir()
                            measured=stream_check.run([binary,'--raw',source,prefix],prefix,logs,1024,20,env=env)
                            row.update(bytes=measured['certificate_bytes'],proof_sha256=measured['certificate_sha256'],resources=measured['resources'])
                        else:
                            probe.run([binary,'--semantic','--indexed-sources',source,prefix],env=env)
                            dump,proof=prefix.with_suffix('.umd'),prefix.with_suffix('.ump')
                            assert b'challenge proven' in probe.run([ROOT/'check-solution',dump,proof]).stdout
                            shutil.copyfile(dump,d/'challenge.umd')
                            with proof.open('rb') as stream:
                                assert b'challenge proven' in probe.run([BASE/'independent-check'],stdin=stream,cwd=d).stdout
                            row.update(bytes=proof.stat().st_size,proof_sha256=hashlib.sha256(proof.read_bytes()).hexdigest())
                        row.update(json.loads(prefix.with_suffix('.json').read_text()))
                        row['checked']=True
                        row['components']={k:[int(n),int(c)] for k,n,c in
                            (s.split('\t') for s in prefix.with_suffix('.components.tsv').read_text().splitlines())}
                    except (RuntimeError,subprocess.TimeoutExpired,TimeoutError,AssertionError) as e:
                        row['error']=str(e)[-3000:]
                    row['seconds_including_checks']=time.monotonic()-start
            save()
            print(json.dumps({k:row[k] for k in ('degree','cap','bound','nodes','allowance','checked','exported','error') if k in row}),flush=True)
    result['complete']=not a.select_only and all(r['checked'] for r in result['cases'])
    save()
    if not a.select_only and not result['complete']:raise SystemExit(1)


if __name__=='__main__':main()
