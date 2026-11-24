"""Budgets stop work without changing successful proof certificates."""
from pathlib import Path
import subprocess
import os

root=Path(__file__).resolve().parents[1]
exe=root/'build/tests/test-proof-budget'
env={k:v for k,v in os.environ.items() if k not in ('MICROMATH_FOL_STEP_LIMIT','MICROMATH_FOL_UNFOLD_LIMIT')}
def run(mode):
    return subprocess.run([str(exe),mode],cwd=root,capture_output=True,env=env)
plain,guarded=run('plain'),run('guarded')
assert plain.returncode==guarded.returncode==0, (plain.stderr,guarded.stderr)
assert plain.stdout==guarded.stdout and plain.stdout
for mode,text in [('unfold-fail',b'definition unfoldings: 2 (limit 1)'),
                  ('step-fail',b'kernel calls: 2 (limit 1)'),
                  ('unrecorded-steps',b'requires active proof recording'),
                  ('lifo-fail',b'close in LIFO order')]:
    result=run(mode)
    assert result.returncode==1 and text in result.stderr,(mode,result.returncode,result.stderr)
    assert len(result.stderr)<10000
    if mode.endswith('-fail') and mode!='lifo-fail':
        assert b'recent unfolded definitions' in result.stderr
        assert b'no proof fallback' in result.stderr
print('Proof budgets: byte-identical success, inclusive nesting, unfolding/call exhaustion and misuse checks passed')
base=run('fol');assert base.returncode==0,base.stderr
for limit in ('MICROMATH_FOL_STEP_LIMIT','MICROMATH_FOL_UNFOLD_LIMIT'):
    high=subprocess.run([str(exe),'fol'],cwd=root,capture_output=True,env={**env,limit:'100000'})
    assert high.returncode==0 and high.stdout==base.stdout,high.stderr
for limit,kind in [('MICROMATH_FOL_STEP_LIMIT','kernel calls'),
                   ('MICROMATH_FOL_UNFOLD_LIMIT','definition unfoldings')]:
    low=subprocess.run([str(exe),'fol'],cwd=root,capture_output=True,env={**env,limit:'1'})
    assert low.returncode==1 and f'Proof budget exhausted ({kind}): fol_value'.encode() in low.stderr,low.stderr
for bad in ('-1','18446744073709551616','', '2x'):
    failure=subprocess.run([str(exe),'fol'],cwd=root,capture_output=True,env={**env,'MICROMATH_FOL_UNFOLD_LIMIT':bad})
    assert failure.returncode==1 and b'MICROMATH_FOL_UNFOLD_LIMIT' in failure.stderr,failure.stderr
print('FOL budget environment: unchanged successful certificate, bounded failure and invalid settings checked')
