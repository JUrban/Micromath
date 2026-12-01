"""Check a raw certificate in both kernels without storing its bytes on disk.

The exporter writes PREFIX.umd before opening PREFIX.ump. Opening the latter
FIFO is therefore the snapshot-ready handshake; file existence alone is not.
Only one 256 KiB block is buffered. Each child has an address-space limit, and
one deadline covers generation, backpressure and both checks.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import resource
import select
import subprocess
import time

ROOT=Path(__file__).resolve().parents[3]
BASE=ROOT/'build/four-color'


def run(command,prefix,logs,memory_mib,seconds,*,env=None,checkpoint_dir=None,resume=False,identity=None,stage2_predecessor=None):
    prefix=Path(prefix).resolve();logs=Path(logs).resolve()
    fifo=prefix.with_suffix('.ump');snapshot=prefix.with_suffix('.umd')
    link=prefix.parent/'challenge.umd'
    if fifo.exists() or link.exists() or link.is_symlink():
        raise ValueError('stream checking needs a fresh certificate prefix/directory')
    processes=[];handles=[];started=time.monotonic();deadline=started+seconds
    digest=hashlib.sha256();count=0;fd=None;successful=False;stored_bytes=None
    next_progress=started
    journal=None
    if checkpoint_dir:
        spec=importlib.util.spec_from_file_location('checkpoint_journal',Path(__file__).with_name('checkpoint-journal.py'))
        module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
        journal=module.Journal(checkpoint_dir,resume=resume,identity=identity,prefix=prefix,stage2_predecessor=stage2_predecessor)
        env=dict(os.environ if env is None else env,**journal.environment())
    elif resume:raise ValueError('resume requires a checkpoint directory')
    resumed=dict(journal.latest) if journal and journal.latest else None

    def limits():
        resource.setrlimit(resource.RLIMIT_AS,(memory_mib*1024**2,)*2)
        # Checkpoint state may exceed one GiB. The workspace watchdog still
        # bounds total disk consumption; journal frames themselves are small.
        if not journal:resource.setrlimit(resource.RLIMIT_FSIZE,(1024**3,)*2)
        resource.setrlimit(resource.RLIMIT_CORE,(0,0))

    def start(args,label,cwd=ROOT,pipe=False):
        log=(logs/(label+'.log')).open('wb');handles.append(log)
        proc=subprocess.Popen(list(map(str,args)),cwd=cwd,stdin=subprocess.PIPE if pipe else subprocess.DEVNULL,
                              stdout=log,stderr=log,preexec_fn=limits,env=env)
        entry=dict(proc=proc,label=label,start=time.monotonic(),usage=None)
        processes.append(entry)
        if pipe:os.set_blocking(proc.stdin.fileno(),False)
        return entry

    def poll(entry,block=False):
        proc=entry['proc']
        if proc.returncode is None:
            pid,status,usage=os.wait4(proc.pid,0 if block else os.WNOHANG)
            if pid:
                proc.returncode=os.waitstatus_to_exitcode(status)
                entry['usage']=dict(exit=proc.returncode,wall_seconds=time.monotonic()-entry['start'],
                                    cpu_seconds=usage.ru_utime+usage.ru_stime,peak_rss_kib=usage.ru_maxrss,
                                    terminated_by_runner=entry.get('terminated_by_runner',False))
        return proc.returncode

    def alive():
        if time.monotonic()>deadline:raise TimeoutError(f'streamed proof exceeded {seconds}s')
        for entry in processes:
            status=poll(entry)
            if status not in (None,0):
                raise RuntimeError(f'{entry["label"]} failed ({status}); see {logs/entry["label"]}.log')
        progress()

    def progress(terminal=None):
        """Bounded diagnostics, never evidence that a partial proof passed."""
        nonlocal next_progress
        now=time.monotonic()
        if terminal is None and now<next_progress:return
        next_progress=now+10
        children={}
        for entry in processes:
            proc=entry['proc'];usage=entry['usage']
            row=dict(state='running' if proc.returncode is None else 'exited',
                     exit=proc.returncode,peak_rss_kib=None,rss_kib=None)
            if usage:row.update(usage)
            else:
                # Read inside this runner's PID namespace; outside shell
                # sessions may not be able to see these processes at all.
                try:
                    for line in Path(f'/proc/{proc.pid}/status').read_text().splitlines():
                        key,_,value=line.partition(':')
                        if key in ('VmRSS','VmHWM'):
                            row['rss_kib' if key=='VmRSS' else 'peak_rss_kib']=int(value.split()[0])
                except (OSError,ValueError):pass # Optional platform diagnostics.
            children[entry['label']]=row
        report=dict(state=terminal or 'running',checked=terminal=='succeeded',
                    certificate_bytes_read=count,elapsed_seconds=now-started,
                    seconds_remaining=max(0,deadline-now),processes=children,
                    scope='Stream diagnostics; only terminal success after both checkers is proof evidence.')
        temporary=logs/'stream-progress.json.tmp'
        try:
            temporary.write_text(json.dumps(report,indent=2)+'\n')
            temporary.replace(logs/'stream-progress.json')
        except OSError:pass # Optional telemetry must not interrupt proof replay.

    def send(proc,block):
        pending=memoryview(block);pipe=proc.stdin.fileno()
        while pending:
            alive()
            if select.select([], [pipe], [], .1)[1]:
                try:written=os.write(pipe,pending)
                except BlockingIOError:continue
                pending=pending[written:]

    os.mkfifo(fifo)
    try:
        fd=os.open(fifo,os.O_RDONLY|os.O_NONBLOCK)
        generator=start(command,'batch');checkers=[]
        while True:
            if journal:journal.commit_ready()
            alive()
            # Only EOF observed AFTER a successful exit ends the stream.
            # An empty read before the writer opens is not terminal: it may
            # write and exit between this read and the next wait4. Polling
            # afterward used to hide failed exits and could lose late bytes.
            exited_before_read=generator['proc'].returncode is not None
            try:block=os.read(fd,256*1024)
            except BlockingIOError:block=None
            if block:
                if not checkers:
                    if not snapshot.is_file():raise RuntimeError('exporter opened proof before writing snapshot')
                    link.symlink_to(snapshot)
                    checkers=[start([ROOT/'check-solution',snapshot,'-'],'kernel-check',pipe=True),
                              start([BASE/'independent-check'],'independent-check',cwd=prefix.parent,pipe=True)]
                    if journal and resume:
                        if module.digest(snapshot)!=journal.latest['prefix_sha256']:
                            raise ValueError('resumed challenge differs from checkpoint challenge')
                        for saved in journal.replay():
                            count+=len(saved);digest.update(saved)
                            for checker in checkers:send(checker['proc'],saved)
                count+=len(block);digest.update(block)
                for checker in checkers:send(checker['proc'],block)
                if journal:journal.write(block)
            elif block is None:select.select([fd],[],[],.1)
            elif exited_before_read:break
            else:time.sleep(.005) # FIFO has not had a writer yet.
        if not checkers:
            raise RuntimeError(f'exporter exited successfully but produced no certificate; see {logs/"batch.log"}')
        for checker in checkers:checker['proc'].stdin.close()
        while any(poll(entry) is None for entry in processes):alive();time.sleep(.01)
        alive()
        for checker in checkers:
            if 'challenge proven' not in (logs/(checker['label']+'.log')).read_text():
                raise RuntimeError(f'{checker["label"]} did not prove the challenge')
        stored_bytes=journal.finish(digest.hexdigest()) if journal else None
        successful=True
        return dict(resources=generator['usage'],certificate_bytes=count,
                    certificate_sha256=digest.hexdigest(),stored_certificate_bytes=stored_bytes,streamed=True,
                    resumed_stage=resumed['stage'] if resumed else None,
                    replayed_certificate_bytes=resumed['bytes'] if resumed else 0,
                    resumed_generated_calls=resumed.get('generated',0) if resumed else 0,
                    checks={entry['label']:entry['usage'] for entry in checkers},
                    pipeline_wall_seconds=time.monotonic()-started)
    finally:
        for entry in processes:
            if poll(entry) is None:
                entry['terminated_by_runner']=True
                entry['proc'].kill()
        for entry in processes:
            poll(entry,True)
            if entry['proc'].stdin is not None:entry['proc'].stdin.close()
        # Failed runs need their memory/time and partial byte counts too.
        # Partial bytes are diagnostic only, never a checked certificate.
        (logs/'stream-resources.json').write_text(json.dumps(dict(
            successful=successful,certificate_bytes=count,certificate_sha256=digest.hexdigest(),
            stored_certificate_bytes=stored_bytes,
            resumed_stage=resumed['stage'] if resumed else None,
            replayed_certificate_bytes=resumed['bytes'] if resumed else 0,
            processes={entry['label']:entry['usage'] for entry in processes},
            pipeline_wall_seconds=time.monotonic()-started),indent=2)+'\n')
        progress('succeeded' if successful else 'failed')
        for handle in handles:handle.close()
        if fd is not None:os.close(fd)
        fifo.unlink(missing_ok=True);link.unlink(missing_ok=True)
        if journal:journal.close(successful)
