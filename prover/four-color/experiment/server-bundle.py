#!/usr/bin/env python3
"""Package current source, CaDiCaL source and pinned 4CT proposals for a server.

Excludes Git, credentials, binaries, dumps, proofs and unrelated experiments.
The bundle manifest attests bytes, not mathematical validity.
"""
import argparse
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import tarfile

HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2];BASE=ROOT/'build/four-color'
def module(name):
    s=importlib.util.spec_from_file_location(name,HERE/(name+'.py'));m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
def inputs():
    inventory=module('run-inventory');inventory.verify_reference()
    paths=set()
    suffixes={'.c','.h','.cpp','.inc','.py','.mk','.sh','.md'}
    for directory in [ROOT,*(ROOT/n for n in ('definitions','prover','tools','tests','sat','smt'))]:
        candidates=directory.iterdir() if directory==ROOT else directory.rglob('*')
        for path in candidates:
            rel=path.relative_to(ROOT)
            if 'cadical' in rel.parts or '__pycache__' in rel.parts:continue
            if path.is_file() and not path.is_symlink() and (path.suffix in suffixes or path.name in ('Makefile','LICENSE','LICENSE.txt')):paths.add(rel)
    paths.add(Path('implementations/check.c'))
    for directory in (ROOT/'prover/four-color/data',ROOT/'tests/fixtures/four-color'):
        for path in directory.rglob('*'):
            if path.is_file() and not path.is_symlink():paths.add(path.relative_to(ROOT))
    checkout=ROOT/'sat/cadical'
    for path in checkout.rglob('*'):
        rel=path.relative_to(checkout)
        if any(p in ('.git','build','__pycache__') for p in rel.parts):continue
        if path.is_file() and not path.is_symlink():paths.add(path.relative_to(ROOT))
    archive=module('proposal-archive')
    for n in range(5,12):
        directory=BASE/f'degree{n}-archive';archive.load(directory,n,None)
        for name in ('plan.json','presentation.gz'):paths.add((directory/name).relative_to(ROOT))
    for name in inventory.verify_reference():paths.add(Path('build/four-color/reference')/name)
    return sorted(paths)
def main():
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group(required=True)
    g.add_argument('--output',type=Path);g.add_argument('--verify',type=Path,help='verify an extracted server-manifest.json')
    a=p.parse_args();inventory=module('run-inventory')
    if a.verify:
        manifest=json.loads(a.verify.read_text())
        for name,info in manifest['files'].items():
            path=ROOT/name
            if Path(name).is_absolute() or '..' in Path(name).parts:raise ValueError('unsafe manifest path')
            if path.stat().st_size!=info['bytes'] or inventory.digest(path)!=info['sha256']:raise ValueError('bundle mismatch: '+name)
        print('Verified',len(manifest['files']),'source/input files');return
    paths=inputs();manifest=dict(scope=__doc__,files={str(p):dict(bytes=(ROOT/p).stat().st_size,sha256=inventory.digest(ROOT/p)) for p in paths})
    manifest['uncompressed_bytes']=sum(i['bytes'] for i in manifest['files'].values())
    a.output.parent.mkdir(parents=True,exist_ok=True)
    # Exclusive creation: never overwrite an earlier export or user input.
    with a.output.open('xb') as stream,tarfile.open(fileobj=stream,mode='w:gz',compresslevel=1) as tar:
        for path in paths:tar.add(ROOT/path,arcname='micromath/'+str(path),recursive=False)
        data=(json.dumps(manifest,indent=2)+'\n').encode()
        info=tarfile.TarInfo('micromath/server-manifest.json');info.size=len(data);info.mode=0o644;tar.addfile(info,io.BytesIO(data))
    print(json.dumps(dict(file=str(a.output),bytes=a.output.stat().st_size,files=len(paths),
                         uncompressed_bytes=manifest['uncompressed_bytes'],sha256=inventory.digest(a.output)),indent=2))
if __name__=='__main__':main()
