"""FIFO lifecycle tests; dummy consumers test transport, not proof validity.

Real certificates are covered separately by test-four-color-window.py.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from unittest.mock import patch

ROOT=Path(__file__).resolve().parents[1]
PAYLOAD=b'transport-test-only\n'*32


def test():
    spec=importlib.util.spec_from_file_location('stream_check',
        ROOT/'prover/four-color/experiment/stream-check.py')
    stream=importlib.util.module_from_spec(spec);spec.loader.exec_module(stream)
    with tempfile.TemporaryDirectory(prefix='four-color-stream-test-') as tmp:
        root=Path(tmp)
        consumer=f'#!{sys.executable}\nimport sys\nassert sys.stdin.buffer.read()=={PAYLOAD!r}\nprint("challenge proven")\n'
        for name in ('check-solution','independent-check'):
            p=root/name;p.write_text(consumer);p.chmod(0o755)
        for mode in ('failed','empty','late-bytes'):
            directory=root/mode;directory.mkdir();prefix=directory/'batch'
            go=directory/'go';children=[];forced=False
            real_popen=subprocess.Popen;real_read=os.read

            def start(*args,**kwargs):
                child=real_popen(*args,**kwargs);children.append(child);return child

            def read(fd,size):
                nonlocal forced
                data=real_read(fd,size)
                if not forced and children and size==256*1024:
                    assert data==b'' # Exporter is still waiting to open FIFO.
                    forced=True;go.touch()
                    # Force exit between an empty read and the following poll.
                    # WNOWAIT observes the child without stealing wait4's usage.
                    deadline=time.monotonic()+5
                    while os.waitid(os.P_PID,children[0].pid,
                                    os.WEXITED|os.WNOWAIT|os.WNOHANG) is None:
                        assert time.monotonic()<deadline,'test exporter did not exit'
                        time.sleep(.001)
                return data

            with patch.object(stream,'ROOT',root),patch.object(stream,'BASE',root), \
                 patch.object(stream.subprocess,'Popen',start),patch.object(stream.os,'read',read):
                try:
                    result=stream.run([sys.executable,Path(__file__).resolve(),
                        '--export',mode,prefix],prefix,directory,128,10)
                except RuntimeError as error:
                    if mode=='failed':assert 'batch failed (1)' in str(error),error
                    elif mode=='empty':assert 'exited successfully but produced no certificate' in str(error),error
                    else:raise
                else:
                    assert mode=='late-bytes'
                    assert result['certificate_bytes']==len(PAYLOAD)
                    assert result['certificate_sha256']==hashlib.sha256(PAYLOAD).hexdigest()
            assert forced
            report=json.loads((directory/'stream-resources.json').read_text())
            assert report['successful']==(mode=='late-bytes')
            assert report['processes']['batch']['exit']==(1 if mode=='failed' else 0)
            assert not prefix.with_suffix('.ump').exists()
            assert not (directory/'challenge.umd').is_symlink()
        # An exporter error terminates waiting checkers. Distinguish those
        # SIGKILL exits from a checker rejection or an external OOM kill.
        directory=root/'failed-with-consumers';directory.mkdir();prefix=directory/'batch'
        consumer=f'#!{sys.executable}\nimport sys\nfrom pathlib import Path\nPath(Path(sys.argv[0]).name+".ready").touch()\nsys.stdin.buffer.read()\n'
        for name in ('check-solution','independent-check'):
            (root/name).write_text(consumer)
        with patch.object(stream,'ROOT',directory),patch.object(stream,'BASE',root):
            (directory/'check-solution').symlink_to(root/'check-solution')
            try:
                stream.run([sys.executable,Path(__file__).resolve(),
                    '--export','failed-with-consumers',prefix],prefix,directory,128,10)
            except RuntimeError as error:assert 'batch failed (2)' in str(error),error
            else:raise AssertionError('failed exporter accepted')
        report=json.loads((directory/'stream-resources.json').read_text())
        assert not report['processes']['batch']['terminated_by_runner']
        for name in ('kernel-check','independent-check'):
            assert report['processes'][name]['exit']==-9
            assert report['processes'][name]['terminated_by_runner']
    print('Failed-exit reporting, successful empty export, and late FIFO bytes passed.')


if __name__=='__main__':
    if len(sys.argv)==1:test()
    else:
        assert sys.argv[1]=='--export'
        mode=sys.argv[2];prefix=Path(sys.argv[3])
        if mode=='failed-with-consumers':
            prefix.with_suffix('.umd').write_bytes(b'transport-test-only')
            with prefix.with_suffix('.ump').open('wb',buffering=0) as f:
                f.write(PAYLOAD)
                deadline=time.monotonic()+5
                while not all((prefix.parent/(n+'.ready')).exists() for n in ('check-solution','independent-check')):
                    assert time.monotonic()<deadline,'consumers did not start'
                    time.sleep(.001)
                sys.exit(2)
        while not (prefix.parent/'go').exists():time.sleep(.001)
        if mode=='failed':
            print('Logic failure: definition',flush=True);sys.exit(1)
        if mode=='late-bytes':
            prefix.with_suffix('.umd').write_bytes(b'transport-test-only')
            prefix.with_suffix('.ump').write_bytes(PAYLOAD)
