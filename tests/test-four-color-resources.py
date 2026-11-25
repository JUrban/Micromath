"""Bounded host preparation, including process cleanup on workspace overflow."""
import importlib.util
import os
import resource
import subprocess
from pathlib import Path
import sys
import tempfile
import time
from unittest.mock import patch

ROOT=Path(__file__).resolve().parents[1]
HERE=ROOT/'prover/four-color/experiment'

def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    result=importlib.util.module_from_spec(spec);spec.loader.exec_module(result);return result

def test():
    inventory=module('run-inventory');runner=module('flip-survey')
    with tempfile.TemporaryDirectory(prefix='four-color-resource-test-') as tmp:
        root=Path(tmp)
        # Deterministic reproduction of the observed cleanup/du race.
        vanished="du: cannot access '/workspace/cost-survey-gone': No such file or directory\n"
        race=subprocess.CompletedProcess([],1,'8\t'+str(root)+'\n',vanished)
        with patch.object(inventory.subprocess,'run',return_value=race) as run:
            assert inventory.workspace_usage(root)==8192
            assert run.call_args.kwargs['env']['LC_ALL']=='C'
            assert run.call_args.args[0][:3]==['du','-sk','--']
            try:
                with inventory.workspace_guard(root,limit_bytes=1):pass
            except RuntimeError as e:assert 'workspace limit exceeded' in str(e)
            else:raise AssertionError('cleanup race disabled the disk limit')
        for diagnostic,summary in (("du: cannot read directory '/private': Permission denied\n",'8\troot\n'),
                                   ("du: error reading '/disk': Input/output error\n",'8\troot\n'),
                                   (vanished,'')):
            failed=subprocess.CompletedProcess([],1,summary,diagnostic)
            with patch.object(inventory.subprocess,'run',return_value=failed):
                try:inventory.workspace_usage(root)
                except RuntimeError:pass
                else:raise AssertionError('real disk measurement error ignored')
        try:inventory.workspace_usage(root/'missing-root')
        except FileNotFoundError:pass
        else:raise AssertionError('missing workspace ignored')
        with inventory.workspace_guard(root,limit_bytes=1024**2,interval=.05):
            usage=runner.timed([sys.executable,__file__,'--exit20'],root/'success',128,5,expected=20)
        assert usage['exit']==20
        runner.timed([sys.executable,__file__,'--limits'],root/'limits',128,5)
        assert int((root/'limits.log').read_text())==128*1024**2
        runner.timed([sys.executable,__file__,'--swap-limits'],root/'swap-limits',256,5)
        assert int((root/'swap-limits.log').read_text())==192*1024**2
        for script in ('diagram-batch','swap-cost-survey'):
            output=root/(script+'-invalid')
            bad=subprocess.run([sys.executable,HERE/(script+'.py'),'--memory-mib','0','--output',output],
                               capture_output=True,timeout=10)
            assert bad.returncode and b'limits must be positive' in bad.stderr
            assert not output.exists()
        try:
            runner.timed([sys.executable,__file__,'--exit20'],root/'wrong-status',128,5)
        except RuntimeError as error:assert 'failed (20)' in str(error)
        else:raise AssertionError('unexpected SAT status accepted')
        try:
            with inventory.workspace_guard(root,limit_bytes=1):pass
        except RuntimeError as error:assert 'workspace limit exceeded' in str(error)
        else:raise AssertionError('oversized workspace accepted')
        payload=root/'temporary-inputs'
        try:
            with inventory.workspace_guard(root,limit_bytes=1024**2,interval=.05):
                with tempfile.TemporaryDirectory(dir=root) as work:
                    payload=Path(work)
                    runner.timed([sys.executable,__file__,'--grow',payload,root/'pid'],root/'growing',128,10)
        except RuntimeError as error:assert 'workspace limit exceeded' in str(error),error
        else:raise AssertionError('growing workspace was not interrupted')
        assert not payload.exists(),'interruption skipped temporary-input cleanup'
        pid=int((root/'pid').read_text())
        # A killed orphan can briefly remain a zombie pending its parent's
        # reaper. It must not remain running or keep writing after cleanup.
        stat=Path(f'/proc/{pid}/stat')
        for _ in range(100):
            if not stat.exists() or stat.read_text().split(') ')[1].startswith('Z'):break
            time.sleep(.01)
        else:raise AssertionError('preparation child survived budget interruption')
    print('Cleanup/du races, genuine disk errors, child memory limits, workspace watchdog, process-group cleanup, and expected SAT status passed.')

if __name__=='__main__':
    if len(sys.argv)==1:test()
    elif sys.argv[1]=='--exit20':sys.exit(20)
    elif sys.argv[1]=='--limits':print(resource.getrlimit(resource.RLIMIT_AS)[0])
    elif sys.argv[1]=='--swap-limits':
        module('swap-cost-survey').memory_limit(192)
        print(resource.getrlimit(resource.RLIMIT_AS)[0])
    elif sys.argv[1]=='--grow':
        directory=Path(sys.argv[2]);Path(sys.argv[3]).write_text(str(os.getpid()))
        (directory/'payload').write_bytes(b'x'*(2*1024**2))
        time.sleep(20)
    else:raise ValueError('unknown test mode')
