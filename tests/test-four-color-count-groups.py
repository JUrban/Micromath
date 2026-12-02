#!/usr/bin/env python3
"""Checked scalar counting core with ordinary scalar laws.

Includes a kernel equality rearranging the input-order sum into the groups.
This does NOT include catalog-to-pattern import, root pruning, or a presentation
root proof. The challenge counts the supplied Boolean patterns in input order.
"""
import argparse
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('cubes',HERE/'test-four-color-count-cubes.py')
c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
ROOT=c.ROOT

def verify(d,cubes,groups):
    pairs=[]
    for group in groups:
        for at,i in enumerate(group):
            for j in group[:at]:
                common=sorted(x for x in cubes[i] if -x in cubes[j]);assert common
                lit=common[0];pairs.append((i,j,lit) if lit>0 else (j,i,-lit))
    source=d/'input';prefix=d/'result'
    def write(pairs,groups):
        with source.open('w') as f:
            f.write(f'UM4CT-COUNT-GROUPS-1 {len(cubes)} {len(pairs)} {len(groups)}\n')
            for cube in cubes:f.write(str(len(cube))+' '+' '.join(map(str,cube))+'\n')
            for row in pairs:f.write(' '.join(map(str,row))+'\n')
            for group in groups:f.write(str(len(group))+' '+' '.join(map(str,group))+'\n')
    write(pairs,groups)
    result=json.loads(c.run([ROOT/'build/four-color/count-groups-test',source,prefix]).stdout)
    assert result['fixed_assumptions']==0
    dump=prefix.with_suffix('.umd');proof=prefix.with_suffix('.ump')
    assert b'challenge proven' in c.run([ROOT/'check-solution',dump,proof]).stdout
    shutil.copyfile(dump,d/'challenge.umd')
    with proof.open('rb') as stream:
        assert b'challenge proven' in c.run([ROOT/'build/four-color/independent-check'],stdin=stream,cwd=d).stdout
    if pairs:
        write([],groups)
        r=subprocess.run([str(ROOT/'build/four-color/count-groups-test'),str(source),str(d/'bad')],capture_output=True,timeout=15,preexec_fn=c.limits)
        assert r.returncode,'missing conflict evidence accepted'
    return result

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--archive',type=Path);a=p.parse_args();reports=[]
    with tempfile.TemporaryDirectory(prefix='count-groups-',dir=ROOT/'build/four-color') as tmp:
        d=Path(tmp)
        reports.append(verify(d,[[1],[-1],[2],[-2]],[[0,1],[2,3]]))
        reports.append(verify(d,[[1],[-1],[1],[-1]],[[0,3],[2,1]]))
        reports.append(verify(d,[[1,2],[1,-2],[-1,3],[-1,-3]],[[3,1,0,2]]))
        if a.archive:
            loc=ROOT/'prover/four-color/experiment/count-cover-probe.py'
            spec=importlib.util.spec_from_file_location('cover',loc);cover=importlib.util.module_from_spec(spec);spec.loader.exec_module(cover)
            for index,case in enumerate(cover.sat.analysis.archive_bounds(a.archive,0)):
                if index not in (5,6):continue
                formula,info=cover.sat.encode(case,True);proposal=cover.cover(formula.problem,d);assert proposal['cover']=='found'
                reports.append(dict(info,**verify(d,formula.problem[0],proposal['groups'])))
    print(json.dumps(dict(scope=__doc__,reports=reports),indent=2))
if __name__=='__main__':main()
