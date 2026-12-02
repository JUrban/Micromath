#!/usr/bin/env python3
"""Bounded structural experiment; check twice and discard large artifacts by default."""
import argparse
import hashlib
import importlib.util
import json
import os
import resource
import shutil
import subprocess
import time
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
spec=importlib.util.spec_from_file_location('structure_input',HERE/'structure-input.py')
source=importlib.util.module_from_spec(spec);spec.loader.exec_module(source)


def limits():
    resource.setrlimit(resource.RLIMIT_AS,(1536*1024**2,1536*1024**2))
    resource.setrlimit(resource.RLIMIT_FSIZE,(256*1024**2,256*1024**2))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('name');p.add_argument('--output',type=Path,required=True)
    p.add_argument('--catalog',type=Path,default=ROOT/'build/four-color/reference/configurations.v')
    p.add_argument('--fixture',type=Path)
    p.add_argument('--binary',type=Path,default=ROOT/'build/four-color/structure-certificate')
    p.add_argument('--direct',action='store_true',help='Use prepared native-application recipes; no evaluator fallback')
    p.add_argument('--indexed-orbits',action='store_true')
    p.add_argument('--sparse',action='store_true',help='Direct sparse incidence witnesses in both directions')
    p.add_argument('--linear-tables',action='store_true')
    p.add_argument('--with-encoding',action='store_true',help='also certify the coloring exporter vertex encoding')
    p.add_argument('--keep-artifacts',action='store_true')
    a=p.parse_args();a.sparse=a.sparse or a.indexed_orbits;a.direct=a.direct or a.sparse;out=a.output.resolve();out.mkdir(parents=True,exist_ok=False)
    if a.fixture:
        words=a.fixture.read_text().split();n=int(words[2]);program=words[3+n:-1];indices=list(map(int,words[3:3+n]))
    else:
        _,program,indices=next(x for x in source.source.inputs.read_catalog(a.catalog) if x[0]==a.name)
    graph=source.source.maps.configuration(program,indices,with_map=True)
    fields=source.witnesses(graph)
    if a.sparse:fields=source.sparse_witnesses(fields)
    if a.indexed_orbits:fields=source.orbit_witnesses(fields)
    source.write(out/'structure.input',fields)
    prefix=out/'certificate';binary=a.binary.resolve()
    commands=[]
    def run(label,args,stdin=None,cwd=ROOT):
        start=time.perf_counter();before=resource.getrusage(resource.RUSAGE_CHILDREN)
        r=subprocess.run(list(map(str,args)),input=stdin,cwd=cwd,capture_output=True,timeout=30,preexec_fn=limits)
        (out/(label+'.log')).write_bytes(r.stdout+r.stderr)
        after=resource.getrusage(resource.RUSAGE_CHILDREN)
        commands.append({'label':label,'exit':r.returncode,'wall_seconds':time.perf_counter()-start,
                         'cpu_seconds':after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime,
                         'child_peak_rss_kib':after.ru_maxrss})
        if r.returncode:raise RuntimeError(f'{label} failed: {(r.stdout+r.stderr)[-2000:].decode(errors="replace")}')
        return r.stdout
    run('generate',[binary,out/'structure.input',prefix]+(['--indexed-orbits'] if a.indexed_orbits else ['--sparse'] if a.sparse else ['--direct'] if a.direct else [])+(['--linear-tables'] if a.linear_tables else [])+(['--with-encoding'] if a.with_encoding else []))
    for label,args,stdin,cwd in [
        ('check',[ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')],None,ROOT),
        ('independent',[ROOT/'build/four-color/independent-check'],prefix.with_suffix('.ump').read_bytes(),out)]:
        if label=='independent':shutil.copyfile(prefix.with_suffix('.umd'),out/'challenge.umd')
        if b'challenge proven' not in run(label,args,stdin,cwd):raise RuntimeError(f'{label} did not prove challenge')
    report=json.loads(prefix.with_suffix('.json').read_text())
    report['lookup_options']={key:bool(os.getenv(key)) for key in
                             ('UM4CT_NUMERIC_LOOKUPS','UM4CT_MIXED_TABLES','UM4CT_PAIR_ADAPTERS','UM4CT_SCAN_COUNTS','UM4CT_COUNT_MEMBERSHIP', 'UM4CT_GENERIC_MEMBERSHIP', 'UM4CT_SCAN_SORTED','UM4CT_NO_SORTED_VIEWS','UM4CT_SCAN_ORDERED')}
    report['lookup_options']['UM4CT_BULK_LOOKUPS']=os.getenv('UM4CT_BULK_LOOKUPS', 'auto')
    report.update(name=a.name,direct=a.direct,sparse=a.sparse,indexed_orbits=a.indexed_orbits,balanced_tables=not a.linear_tables,with_encoding=a.with_encoding,commands=commands,
                  binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest(),
                  input_sha256=hashlib.sha256((out/'structure.input').read_bytes()).hexdigest(),
                  challenge_sha256=hashlib.sha256(prefix.with_suffix('.umd').read_bytes()).hexdigest(),
                  proof_bytes=prefix.with_suffix('.ump').stat().st_size,
                  proof_sha256=hashlib.sha256(prefix.with_suffix('.ump').read_bytes()).hexdigest(),
                  admissions_sha256=hashlib.sha256(prefix.with_suffix('.assumptions').read_bytes()).hexdigest())
    if a.direct:report['direct_recipes']=json.loads(prefix.with_suffix('.direct.json').read_text())
    (out/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
    if not a.keep_artifacts:
        for f in [prefix.with_suffix('.umd'),prefix.with_suffix('.ump'),out/'challenge.umd']:f.unlink()
    print(f'{a.name}: both checkers passed; {report["generated"]:,} generated, '
          f'{report["exported"]:,} exported, {report["proof_bytes"]:,} bytes; '
          f'{report["admissions"]} fixed global schemas still admitted')

if __name__=='__main__':main()
