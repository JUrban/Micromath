#!/usr/bin/env python3
"""Experimental assumptions are deliberate. Check whole-step coverage, not
merely successful local evaluations. All large artifacts are temporary."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import tempfile
import time

ROOT=Path(__file__).resolve().parents[1]
os.chdir(ROOT)
BASE=ROOT/"build/four-color"
PILOT=BASE/"pilot"
EXPERIMENT=BASE/"coverage-experiment"

def run(args, success=True):
    start=time.perf_counter()
    with tempfile.TemporaryFile(mode="w+") as log:
        env=os.environ.copy();env["MICROMATH_SLOT_STATS"]="1"
        child=subprocess.Popen(list(map(str,args)),stdout=log,stderr=log,env=env)
        _,status,usage=os.wait4(child.pid,0)
        child.returncode=os.waitstatus_to_exitcode(status)
        log.seek(0);text=log.read()
    assert (child.returncode==0)==success,(args,child.returncode,text[-5000:])
    return dict(log=text,seconds=time.perf_counter()-start,
                cpu_seconds=usage.ru_utime+usage.ru_stime,peak_rss_kib=usage.ru_maxrss)

def prove(inputs,prefix,options=()):
    row=run([EXPERIMENT,inputs[0],prefix,*inputs[1:],*options])
    m=re.search(r"normalization=(\d+) coverage=(\d+) witnesses=(\d+) assembly=(\d+) generated=(\d+) exported=(\d+)",row["log"])
    assert m,row
    row.update(zip(("normalization","coverage","witnesses","assembly","generated","exported"),map(int,m.groups())))
    assert sum(row[k] for k in ("normalization","coverage","witnesses","assembly"))==row["generated"]
    slot_rows=[json.loads(s[6:]) for s in row["log"].splitlines() if s.startswith("SLOTS ")]
    row["peak_live_theorems"]=max(s["peak_live"] for s in slot_rows)
    row["log"]="\n".join(s for s in row["log"].splitlines() if not s.startswith("SLOTS "))
    check=run(["./check-solution",prefix.with_suffix(".umd"),prefix.with_suffix(".ump")])
    assert "challenge proven" in check["log"]
    row["check_seconds"]=check["seconds"]
    row["bytes"]=prefix.with_suffix(".ump").stat().st_size
    row["highest_exported_slot"]=int(run(["./proof-slots",prefix.with_suffix(".ump")])["log"].strip())
    assert len(prefix.with_suffix(".assumptions").read_text().splitlines())==12
    return row

report={"scope":"EXPERIMENTAL assumed interfaces; full finite Kempe-step coverage, not reducibility", "cases":{}}
with tempfile.TemporaryDirectory(prefix="coverage-test-",dir=BASE) as directory:
    d=Path(directory);inputs=[]
    cfg=ROOT/"prover/four-color/data/cf001.config";cert=d/"cf001.cert"
    run([PILOT,"search",cfg,cert])
    for i in range(15):
        path=d/f"step-{i}.input";run([PILOT,"step",cfg,cert,i,path]);inputs.append(path)
    report["cases"]["cf001-direct"]=prove(inputs,d/"direct")
    report["cases"]["cf001-matrix"]=prove(inputs,d/"matrix",["--matrix"])
    report["cases"]["cf001-generic"]=prove(inputs,d/"generic",["--generic"])
    assert (d/"direct.umd").read_bytes()==(d/"generic.umd").read_bytes(),"comparison must use identical challenge"
    assert report["cases"]["cf001-direct"]["exported"]<report["cases"]["cf001-generic"]["exported"]
    report["cases"]["single-cached"]=prove(inputs[:1],d/"single")
    report["cases"]["single-uncached"]=prove(inputs[:1],d/"uncached",["--no-cache"])
    assert (d/"single.umd").read_bytes()==(d/"uncached.umd").read_bytes()
    assert report["cases"]["single-cached"]["generated"]<report["cases"]["single-uncached"]["generated"]
    # A missing partition is a semantic hole, not malformed syntax.
    text=inputs[0].read_text().splitlines();h=text[0].split();r,nt,nr=map(int,(h[2],h[4],h[5]));first=2+nt
    missing=text.copy();hh=h.copy();hh[5]=str(nr-1);missing[0]=" ".join(hh);del missing[first]
    bad=d/"missing.input";bad.write_text("\n".join(missing)+"\n")
    result=run([EXPERIMENT,bad,d/"missing","--matrix"],False)
    assert "uncovered valid partition" in result["log"]
    # Duplicating another row must not hide the omitted partition.
    duplicate=text.copy();duplicate[first]=duplicate[first+1]
    bad.write_text("\n".join(duplicate)+"\n")
    assert "uncovered valid partition" in run([EXPERIMENT,bad,d/"duplicate","--matrix"],False)["log"]
    # Compact coverage may discard redundant partition rows. But retaining
    # only one repeated mask must not count as covering all valid partitions.
    duplicate=text[:first]+[text[first]]*nr
    bad.write_text("\n".join(duplicate)+"\n")
    assert "uncovered valid partition" in run([EXPERIMENT,bad,d/"one-mask"],False)["log"]
    # The comparisons below are discharged by kernel equations, not input validation.
    for mode in ("mask","target","permutation"):
        changed=text.copy();row=changed[first].split()
        if mode=="mask":row[r:2*r]=["0"]*r
        elif mode=="target":
            target=int(row[-1]);values=changed[2+target].split();values[0]=str((int(values[0])+1)%4);changed[2+target]=" ".join(values)
        else:row[2*r:2*r+4]=[str((int(v)+1)%4) for v in row[2*r:2*r+4]]
        changed[first]=" ".join(row);bad.write_text("\n".join(changed)+"\n")
        result=run([EXPERIMENT,bad,d/mode,"--matrix"],False)
        assert "certificate mask/flip/target check failed" in result["log"],result
    # Corrupt every candidate, so greedy removal cannot discard the bad row.
    changed=text.copy()
    for j in range(first,len(changed)):
        row=changed[j].split();row[r:2*r]=["0"]*r;changed[j]=" ".join(row)
    bad.write_text("\n".join(changed)+"\n")
    assert "certificate mask/flip/target check failed" in run([EXPERIMENT,bad,d/"bad-compact"],False)["log"]
    for name in ("cf002","cf006","cf328"):
        cfg=ROOT/f"prover/four-color/data/{name}.config";cert=d/f"{name}.cert";path=d/f"{name}.input"
        run([PILOT,"search",cfg,cert]);run([PILOT,"step",cfg,cert,0,path])
        report["cases"][name+"-first"]=prove([path],d/name)
    # Role/statement binding still applies in the experiment.
    run(["./check-solution",d/"cf002.umd",d/"single.ump"],False)
    report["challenge_sha256"]=hashlib.sha256((d/"direct.umd").read_bytes()).hexdigest()
for name,row in report["cases"].items():
    print(f"{name}: {row['generated']:,} generated / {row['exported']:,} exported / {row['bytes']:,} bytes")
(BASE/"coverage-results.json").write_text(json.dumps(report,indent=2)+"\n")
print("Experimental coverage and negative checks passed. Assumptions remain unproved.")
