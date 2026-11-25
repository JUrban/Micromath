#!/usr/bin/env python3
"""Exercise the catalog runner's resource limits using tiny disposable workers."""
import importlib.util
import json
from pathlib import Path
import sys
import subprocess
import tempfile
from types import SimpleNamespace

ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('catalog',ROOT/'prover/four-color/experiment/catalog-survey.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)

with tempfile.TemporaryDirectory(prefix='test-catalog-',dir=m.BASE) as td:
    root=Path(td)
    def run(name,code,seconds=2,**overrides):
        directory=root/name;directory.mkdir()
        options=dict(address_mib=64,file_mib=1,rss_mib=128,temp_mib=8,reserve_mib=1)
        options.update(overrides)
        return m.run_limited([sys.executable,'-c',code,directory],directory,SimpleNamespace(**options),seconds)
    assert run('success','print("ok")')['status']=='completed'
    result=run('memory','x=bytearray(128*1024*1024)')
    assert (result['status'],result['reason'])==('limited','address space'),result
    result=run('file','import pathlib,sys; (pathlib.Path(sys.argv[1])/"large").write_bytes(b"x"*(2*1024*1024))')
    assert (result['status'],result['reason'])==('limited','file size'),result
    result=run('disk','import pathlib,sys,time; (pathlib.Path(sys.argv[1])/"large").write_bytes(b"x"*(2*1024*1024)); time.sleep(10)',file_mib=4,temp_mib=1)
    assert (result['status'],result['reason'])==('limited','temporary disk'),result
    result=run('rss','import time; x=bytearray(32*1024*1024); time.sleep(10)',address_mib=128,rss_mib=24)
    assert (result['status'],result['reason'])==('limited','aggregate resident memory'),result
    result=run('shared-disk','import pathlib,sys,time; (pathlib.Path(sys.argv[1])/"large").write_bytes(b"x"*(2*1024*1024)); time.sleep(10)',
               file_mib=4,temp_mib=8,shared_temp_mib=1,shared_temp_root=root/'shared-disk')
    assert (result['status'],result['reason'])==('limited','shared temporary disk'),result
    result=run('time', '''import pathlib,subprocess,sys,time
p=subprocess.Popen([sys.executable,'-c','import time; time.sleep(30)'])
(pathlib.Path(sys.argv[1])/'child').write_text(str(p.pid))
time.sleep(30)
''',seconds=0.3)
    assert (result['status'],result['reason'])==('limited','wall time'),result
    pid=int((root/'time/child').read_text());stat=Path('/proc')/str(pid)/'stat'
    assert not stat.exists() or stat.read_text().rsplit(')',1)[1].split()[0]=='Z','descendant still running'
    catalog=m.BASE/'reference/configurations.v'
    if catalog.exists():
        report=root/'stopped.json';report.with_suffix('.stop').touch()
        command=[sys.executable,spec.origin,catalog,'--names','cf001','--output',report]
        subprocess.run(command,check=True,capture_output=True)
        result=json.loads(report.read_text())
        assert result['stopped']=='stop file' and result['not_attempted']==['cf001']
        subprocess.run(command+['--resume'],check=True,capture_output=True)
        result['results']=[{'configuration':'cf001','status':'limited','reason':'wall time',
                            'wall_seconds':1,'cpu_seconds':0.9}]
        report.write_text(json.dumps(result))
        subprocess.run(command+['--resume'],check=True,capture_output=True)
        kept=json.loads(report.read_text())
        assert kept['results']==result['results'] and not kept['not_attempted']
        subprocess.run(command+['--resume','--retry-limited'],check=True,capture_output=True)
        retried=json.loads(report.read_text())
        assert not retried['results'] and retried['not_attempted']==['cf001']
        assert retried['prior_attempts']==result['results']
        result['results'][0]['reason']='batch wall time'
        report.write_text(json.dumps(result))
        subprocess.run(command+['--resume'],check=True,capture_output=True)
        retried=json.loads(report.read_text())
        assert not retried['results'] and retried['not_attempted']==['cf001']
        result['encoding']='old-encoding';report.write_text(json.dumps(result))
        assert subprocess.run(command+['--resume'],capture_output=True).returncode==2
        parallel=root/'parallel.json'
        subprocess.run([sys.executable,spec.origin,catalog,'--names','cf001','cf002','cf004','cf006',
                        '--jobs','4','--bulk-limit','0','--output',parallel],check=True,capture_output=True)
        rows=json.loads(parallel.read_text())['results']
        assert len(rows)==4 and all(r['status']=='checked' for r in rows),rows
        assert max(r['started_monotonic'] for r in rows)<min(r['finished_monotonic'] for r in rows), 'workers did not overlap'
        assert all(r['limits']['jobs']==4 and r['limits']['bulk_limit']==0 for r in rows)
print('Catalog wall, address-space, RSS, file and directory limits; process-group cleanup passed.')
