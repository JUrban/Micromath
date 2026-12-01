"""Both endpoints with explicit component premises; no synthetic degree facts."""
import json
from pathlib import Path
import resource
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'build/four-color'
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(1536*1024**2,)*2)
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
def run(command,**kwargs):
    return subprocess.run(list(map(str,command)),capture_output=True,timeout=90,
                          preexec_fn=limits,**kwargs)
with tempfile.TemporaryDirectory(prefix='final-assembly-test-',dir=BASE) as temporary:
    tmp=Path(temporary);reports={}
    for name,options in [('finitary',['--finitary']),('geometric',[]),('charge',['--charge'])]:
        prefix=tmp/name
        p=run([BASE/'assembly-test',prefix,*options]);assert p.returncode==0,p.stderr[-3000:]
        report=json.loads(p.stdout);assert report['admissions']=={'finitary':0,'geometric':5,'charge':6}[name]
        assert 'minimal-counterexample reduction' not in prefix.with_suffix('.assumptions').read_text()
        assert 0 < report['minimality_preparation'] < report['generated'],report
        assert report['generated']-report['minimality_preparation']-report['assembly_law_preparation']<5000,report
        assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')]).stdout
        link=tmp/'challenge.umd';link.unlink(missing_ok=True);link.symlink_to(prefix.with_suffix('.umd'))
        with prefix.with_suffix('.ump').open('rb') as f:
            p=run([BASE/'independent-check'],cwd=tmp,stdin=f)
        assert p.returncode==0 and b'challenge proven' in p.stdout,p.stderr
        reports[name]=report
    for mode in ['--wrong-degree','--wrong-guard','--missing']:
        p=run([BASE/'assembly-test',tmp/'bad',mode]);assert p.returncode!=0
        assert b'four-color assembly fact' in p.stderr,p.stderr[-2000:]
    # A proof retaining the mathematical/computational premises cannot solve
    # the original challenge. Both checkers must reject that substitution.
    prefix=tmp/'open';p=run([BASE/'assembly-test',prefix,'--unconditional'])
    assert p.returncode==0,p.stderr[-3000:]
    p=run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')])
    assert b'challenge proven' not in p.stdout and b'invalid solution' in p.stdout+p.stderr,(p.stdout,p.stderr)
    link=tmp/'challenge.umd';link.unlink();link.symlink_to(prefix.with_suffix('.umd'))
    with prefix.with_suffix('.ump').open('rb') as f:p=run([BASE/'independent-check'],cwd=tmp,stdin=f)
    assert p.returncode!=0 and b'challenge proven' not in p.stdout and b'solution incomplete' in p.stderr,(p.stdout,p.stderr)
    reports['rejected_mutations']=4
    reports['scope']='Conditional assembly only; all computational degree results remain premises. Charge mode admits the global Euler conservation theorem.'
    (BASE/'final-assembly-results.json').write_text(json.dumps(reports,indent=2)+'\n')
print('Final assembly: finitary/geometric conditional endpoints, both kernels; wrong degree, guard, missing fact and unconditional target rejected')
