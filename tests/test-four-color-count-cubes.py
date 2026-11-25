#!/usr/bin/env python3
"""Direct native Boolean witnesses, checked independently; no new axioms."""
import argparse
import importlib.util
import json
from pathlib import Path
import resource
import shutil
import subprocess
import tempfile
ROOT=Path(__file__).resolve().parents[1]
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(1024**3,)*2)
    resource.setrlimit(resource.RLIMIT_FSIZE,(32*1024**2,)*2)
def run(args,**kw):
    r=subprocess.run(list(map(str,args)),capture_output=True,timeout=15,preexec_fn=limits,**kw)
    assert r.returncode==0,(r.returncode,r.stdout[-1000:],r.stderr[-2000:]);return r

def verify(d,cubes,pairs):
    src=d/'input';prefix=d/'result'
    def write(pairs):
        with src.open('w') as f:
            f.write(f'MM4CT-COUNT-CUBES-1 {len(cubes)} {len(pairs)}\n')
            for cube in cubes:f.write(str(len(cube))+' '+' '.join(map(str,cube))+'\n')
            for row in pairs:f.write(' '.join(map(str,row))+'\n')
    write(pairs)
    result=json.loads(run([ROOT/'build/four-color/count-cubes-test',src,prefix]).stdout)
    dump=prefix.with_suffix('.umd');proof=prefix.with_suffix('.ump')
    assert b'challenge proven' in run([ROOT/'check-solution',dump,proof]).stdout
    shutil.copyfile(dump,d/'challenge.umd')
    with proof.open('rb') as stream:
        assert b'challenge proven' in run([ROOT/'build/four-color/independent-check'],stdin=stream,cwd=d).stdout
    bad=list(pairs);a,b,v=bad[0];bad[0]=(a,a,v);write(bad)
    r=subprocess.run([str(ROOT/'build/four-color/count-cubes-test'),str(src),str(d/'bad')],capture_output=True,timeout=15,preexec_fn=limits)
    assert r.returncode,'false conflict accepted'
    return result

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--archive',type=Path);a=p.parse_args();reports=[]
    with tempfile.TemporaryDirectory(prefix='count-cubes-',dir=ROOT/'build/four-color') as tmp:
        d=Path(tmp)
        for cubes,pairs in [([[1],[-1]],[(0,1,1)]),([[1,2,3,4],[2,-3,5,6],[1,1,2],[-1,-1]],[(0,1,3),(2,3,1),(2,3,1)])]:
            reports.append(verify(d,cubes,pairs))
        if a.archive:
            loc=ROOT/'prover/four-color/experiment/count-cover-probe.py'
            spec=importlib.util.spec_from_file_location('cover',loc);c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
            for index,case in enumerate(c.sat.analysis.archive_bounds(a.archive,0)):
                if index not in (5,6):continue
                formula,info=c.sat.encode(case,True);proposal=c.cover(formula.problem,d)
                assert proposal['cover']=='found'
                cubes=formula.problem[0];pairs=[]
                for group in proposal['groups']:
                    for at,i in enumerate(group):
                        for j in group[:at]:
                            common=sorted(x for x in cubes[i] if -x in cubes[j]);assert common
                            lit=common[0];pairs.append((i,j,lit) if lit>0 else (j,i,-lit))
                reports.append(dict(info,**verify(d,cubes,pairs)))
    print(json.dumps(reports,indent=2))
if __name__=='__main__':main()
