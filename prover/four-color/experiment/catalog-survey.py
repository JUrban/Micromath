#!/usr/bin/env python3
"""Parallel, resource-bounded catalog measurements of offline diagram proofs.

Each worker and its descendants run in a separate process group. The parent
retains only JSON reports and bounded diagnostics, deleting all case artifacts
even after a timeout or crash. Linux /proc supplies aggregate resident memory.
"""
import argparse
import concurrent.futures
import multiprocessing
from collections import Counter
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import time

ROOT=Path(__file__).resolve().parents[3];BASE=ROOT/'build/four-color'
spec=importlib.util.spec_from_file_location('inputs',Path(__file__).with_name('bulk-input.py'))
inputs=importlib.util.module_from_spec(spec);spec.loader.exec_module(inputs)
MIB=1024**2

def failure_limit(tail):
    if 'File too large' in tail:return 'file size'
    if any(s in tail for s in ('MemoryError','bad_alloc','Cannot allocate memory','out of memory',
                              'bulk: allocation','bulk: node allocation')):return 'address space'
    if 'node budget exhausted' in tail:return 'bulk node budget'
    if 'operation budget exhausted' in tail:return 'bulk operation budget'
    if 'bulk: round bound' in tail:return 'bulk round budget'
    return None

def directory_bytes(path):
    total=0
    for root,_,files in os.walk(path):
        for name in files:
            try:total+=(Path(root)/name).stat().st_size
            except FileNotFoundError:pass
    return total

def group_rss(group):
    total=0;page=os.sysconf('SC_PAGE_SIZE')
    for entry in Path('/proc').iterdir():
        if not entry.name.isdigit():continue
        try:
            fields=(entry/'stat').read_text().rsplit(')',1)[1].split()
            if int(fields[2])==group:total+=int(fields[21])*page
        except (OSError,ValueError,IndexError):pass
    return total

def kill_group(pid):
    try:os.killpg(pid,signal.SIGKILL)
    except ProcessLookupError:pass

def run_limited(command,directory,limits,seconds):
    def restrict():
        resource.setrlimit(resource.RLIMIT_CORE,(0,0))
        for key,value in ((resource.RLIMIT_AS,limits.address_mib*MIB),
                          (resource.RLIMIT_FSIZE,limits.file_mib*MIB)):
            resource.setrlimit(key,(value,value))
    start=time.monotonic();peak_rss=peak_disk=peak_shared_disk=0;reason=None
    log=directory/'worker.log'
    before=resource.getrusage(resource.RUSAGE_CHILDREN)
    with log.open('wb') as output:
        process=subprocess.Popen(list(map(str,command)),stdout=output,stderr=subprocess.STDOUT,
                                 start_new_session=True,preexec_fn=restrict,cwd=ROOT)
        try:
            while process.poll() is None:
                rss=group_rss(process.pid);disk=directory_bytes(directory)
                shared_disk=directory_bytes(limits.shared_temp_root) if getattr(limits,'shared_temp_root',None) else disk
                peak_rss=max(peak_rss,rss);peak_disk=max(peak_disk,disk)
                peak_shared_disk=max(peak_shared_disk,shared_disk)
                if time.monotonic()-start>seconds:reason='wall time'
                elif rss>limits.rss_mib*MIB:reason='aggregate resident memory'
                elif disk>limits.temp_mib*MIB:reason='temporary disk'
                elif getattr(limits,'shared_temp_root',None) and shared_disk>limits.shared_temp_mib*MIB:reason='shared temporary disk'
                elif shutil.disk_usage(directory).free<limits.reserve_mib*MIB:reason='free disk reserve'
                if reason:kill_group(process.pid);break
                time.sleep(0.1)
            process.wait()
        finally:
            kill_group(process.pid);process.wait()
    after=resource.getrusage(resource.RUSAGE_CHILDREN)
    with log.open('rb') as stream:
        stream.seek(max(0,log.stat().st_size-4000));tail=stream.read().decode(errors='replace')
    if reason is None and process.returncode:
        reason='file size' if process.returncode==-signal.SIGXFSZ else failure_limit(tail)
    result={'status':'limited' if reason else 'completed' if process.returncode==0 else 'failed',
            'started_monotonic':start,'finished_monotonic':time.monotonic(),
            'wall_seconds':time.monotonic()-start,
            'cpu_seconds':after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime,
            'peak_group_rss_bytes':peak_rss,'peak_temp_bytes':peak_disk,
            'peak_shared_temp_bytes':peak_shared_disk,'exit_code':process.returncode}
    if reason:result['reason']=reason
    if result['status']!='completed':result['diagnostic']=tail
    return result

def summarize(results):
    checked=[r for r in results if r['status']=='checked']
    sums={}
    for r in checked:
        p=r['report']['micromath']['proof']
        for k in ('generated_calls','exported_steps','certificate_bytes','library_preparation',
                  'problem_setup_calls','rup_calls'):
            sums[k]=sums.get(k,0)+p[k]
    return {'counts':dict(Counter(r['status'] for r in results)),
            'attempted_wall_seconds':sum(r['wall_seconds'] for r in results),
            'attempted_cpu_seconds':sum(r['cpu_seconds'] for r in results),
            'checked_totals':sums,
            'largest_certificates':[{'configuration':r['configuration'],
                'steps':r['report']['micromath']['proof']['exported_steps'],
                'bytes':r['report']['micromath']['proof']['certificate_bytes']}
                for r in sorted(checked,key=lambda r:r['report']['micromath']['proof']['exported_steps'],reverse=True)[:10]]}

def run_case(entry, catalog, limits, deadline):
    name,program,indices=entry
    remaining=max(0,deadline-time.monotonic())
    with tempfile.TemporaryDirectory(prefix='case-',dir=limits.shared_temp_root) as td:
        directory=Path(td);out=directory/'result.json'
        command=[sys.executable,Path(__file__).with_name('enumerated-diagram.py'),
                 '--catalog',catalog,'--configuration',name,'--kernel',
                 '--colors','onehot','--blocks','minimized','--temp-root',directory,'--output',out,
                 '--bulk-limit',limits.bulk_limit,'--bulk-seconds',limits.seconds]
        if getattr(limits,'target_sets',False):
            command=[sys.executable,Path(__file__).with_name('target-coverage.py'),
                     '--catalog',catalog,'--configuration',name,'--kernel',
                     '--encoding',limits.target_encoding,'--temp-root',directory,'--output',out,
                     '--bulk-limit',limits.bulk_limit,'--bulk-seconds',limits.seconds]
        result=run_limited(command,directory,limits,min(limits.seconds,remaining))
        if result.get('reason')=='wall time' and remaining<limits.seconds:
            result['reason']='batch wall time'
        result.update(configuration=name,ring=2+program.count('Y'),contract_edges=len(indices))
        result['limits']={k:getattr(limits,k) for k in ('seconds','address_mib','rss_mib',
            'temp_mib','shared_temp_mib','file_mib','bulk_limit','jobs')}
        if out.exists():
            try:result['report']=json.loads(out.read_text())
            except json.JSONDecodeError:result['report_error']='interrupted report write'
        if result['status']=='completed':
            r=result.get('report',{})
            if r.get('result')=='UNSAT' and 'challenge proven' in r.get('micromath',{}).get('check',{}).get('log',''):
                result['status']='checked'
            else:result['status']='failed';result['reason']='missing completed independent check'
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('catalog',type=Path)
    p.add_argument('--output',type=Path,default=BASE/'catalog-onehot.json')
    p.add_argument('--jobs',type=int,default=1,help='concurrent workers (separate controller processes)')
    p.add_argument('--shared-temp-mib',type=int,default=1024,help='aggregate temporary disk across all workers')
    p.add_argument('--bulk-limit',type=int,default=8000000,help='0 removes the experimental operation cap; external limits still apply')
    p.add_argument('--seconds',type=float,default=30,help='wall seconds per configuration')
    p.add_argument('--total-seconds',type=float,default=1800)
    p.add_argument('--address-mib',type=int,default=1536,help='address space per process, inherited by children')
    p.add_argument('--rss-mib',type=int,default=2048,help='aggregate worker process-group resident memory')
    p.add_argument('--temp-mib',type=int,default=512)
    p.add_argument('--file-mib',type=int,default=128)
    p.add_argument('--reserve-mib',type=int,default=1024,help='minimum free filesystem space')
    p.add_argument('--workspace-mib',type=int,default=4608,help='stop batch above this workspace size')
    p.add_argument('--names',nargs='+',help='optional subset for targeted tests')
    p.add_argument('--target-sets',action='store_true',help='measure target-set coverage only; no Kempe computation')
    p.add_argument('--target-encoding',choices=('exact','dag'),default='dag')
    p.add_argument('--resume',action='store_true',help='retain checked/limited results; continue unattempted and failed cases')
    p.add_argument('--retry-limited',action='store_true',help='with --resume, also retry resource-limited cases')
    a=p.parse_args()
    if a.retry_limited and not a.resume:p.error('--retry-limited requires --resume')
    for key,value in vars(a).items():
        if type(value) in (int,float) and (value<0 or (value==0 and key!='bulk_limit')):p.error(key+' must be positive')
    entries=inputs.read_catalog(a.catalog)
    if a.names:
        missing=set(a.names)-{e[0] for e in entries}
        if missing:p.error('unknown configurations: '+','.join(sorted(missing)))
        entries=[e for e in entries if e[0] in a.names]
    report={'scope':'Independent per-configuration Boolean certificates; bulk Kempe theory remains outside the kernel proof',
            'encoding':'onehot/lex-v0-boundary-interior/equality-all-contractions/v1',
            'catalog_sha256':hashlib.sha256(a.catalog.read_bytes()).hexdigest(),
            'selected':len(entries),'limits':{k:v for k,v in vars(a).items() if type(v) in (int,float)},
            'results':[]}
    if a.target_sets:
        report['scope']='Independent Boolean certificates that every contracted-diagram coloring belongs to its target boundary set; no Kempe computations'
        report['encoding']='target-coverage/onehot/lex-v0-boundary-interior/'+a.target_encoding+'/v1'
    if a.resume:
        old=json.loads(a.output.read_text())
        if old['catalog_sha256']!=report['catalog_sha256'] or old['selected']!=len(entries) or old.get('encoding')!=report['encoding']:
            p.error('resume requires the same catalog, selection and encoding; use a new output for changed encodings')
        selected={e[0] for e in entries}
        if any(r['configuration'] not in selected for r in old['results']):p.error('different resume selection')
        def retain(r):
            return r['status']=='checked' or (r['status']=='limited' and
                r.get('reason')!='batch wall time' and not a.retry_limited)
        report['results']=[r for r in old['results'] if retain(r)]
        report['prior_attempts']=old.get('prior_attempts',[])+[r for r in old['results'] if not retain(r)]
    done={r['configuration'] for r in report['results']}
    def save():
        report['summary']=summarize(report['results'])
        report['summary']['prior_attempt_wall_seconds']=sum(r['wall_seconds'] for r in report.get('prior_attempts',[]))
        temporary=a.output.with_suffix('.tmp');temporary.write_text(json.dumps(report,indent=2)+'\n');temporary.replace(a.output)
    start=time.monotonic();stop=None
    pending=[e for e in entries if e[0] not in done]
    # Reserve aggregate scratch plus one file-size overshoot per active writer.
    if directory_bytes(ROOT)+(a.shared_temp_mib+a.jobs*a.file_mib)*MIB>a.workspace_mib*MIB:
        stop='workspace headroom'
    with tempfile.TemporaryDirectory(prefix='catalog-batch-',dir=BASE) as td:
        a.shared_temp_root=td
        # Spawn separate controllers: preexec_fn and RUSAGE_CHILDREN remain
        # process-local, so concurrent jobs do not mix CPU accounting or locks.
        with concurrent.futures.ProcessPoolExecutor(max_workers=a.jobs,
                mp_context=multiprocessing.get_context('spawn')) as pool:
            active={};next_job=0
            try:
                while active or (next_job<len(pending) and not stop):
                    if time.monotonic()-start>=a.total_seconds:stop='overall wall time'
                    if a.output.with_suffix('.stop').exists():stop='stop file'
                    if shutil.disk_usage(BASE).free<a.reserve_mib*MIB:stop='free disk reserve'
                    while not stop and len(active)<a.jobs and next_job<len(pending):
                        entry=pending[next_job];next_job+=1
                        f=pool.submit(run_case,entry,a.catalog.resolve(),a,start+a.total_seconds)
                        active[f]=entry[0]
                    if not active:break
                    ready,_=concurrent.futures.wait(active,timeout=0.1,
                            return_when=concurrent.futures.FIRST_COMPLETED)
                    for future in ready:
                        name=active.pop(future);result=future.result()
                        report['results'].append(result)
                        report['results'].sort(key=lambda r:r['configuration'])
                        save()
                        print(f'{len(report["results"])}/{len(entries)} {name}: {result["status"]}, {result["wall_seconds"]:.2f}s',flush=True)
            except KeyboardInterrupt:
                # Stop dispatch; running jobs retain their finite time limits
                # and their own process-group cleanup before pool shutdown.
                stop='interrupted'
                for future,name in active.items():
                    if future.cancel():continue
                    report['results'].append(future.result())
                report['results'].sort(key=lambda r:r['configuration'])
    attempted={r['configuration'] for r in report['results']}
    report['not_attempted']=[e[0] for e in entries if e[0] not in attempted]
    report['stopped']=stop;report['wall_seconds']=time.monotonic()-start;save()
    print(json.dumps(report['summary']),flush=True)

if __name__=='__main__':main()
