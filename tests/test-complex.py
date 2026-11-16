"""Complex proofs: separate real preparation, replay each certificate, test reuse.
Fresh checks ensure the incremental library order is not a hidden dependency.
"""
import json
import re
import subprocess
import tempfile
from pathlib import Path

report_dir=Path('build/complex/check');report_dir.mkdir(parents=True,exist_ok=True)
workspace=tempfile.TemporaryDirectory(prefix='complex-proofs-')
out=Path(workspace.name)
report={}
def run(*args):
    p=subprocess.run(list(map(str,args)),capture_output=True)
    assert p.returncode==0,(args,p.stdout,p.stderr)
    return p

def prove(name,state,kind='complex',stem=None):
    stem=stem or name
    challenge,proof=out/'challenge.umd',out/'proof.ump'
    # Two checkpoints suffice: retain the input until the new state and its
    # reuse certificate have both passed the independent checker.
    saved=out/('state-1.umd' if state==out/'state-0.umd' else 'state-0.umd')
    run('./definitions/build-'+kind+'-challenge',name,state,challenge)
    prover='complex' if kind=='complex' else 'reals'
    result=run('./prover/prove-'+prover,challenge,proof,'--save-state',saved)
    assert run('./check-solution',challenge,proof).stdout==b'challenge proven\n'
    m=re.search(rb'Exported (\d+) of (\d+) kernel steps',result.stderr)
    report[stem]={'exported':int(m[1]),'generated':int(m[2]),'bytes':proof.stat().st_size}
    reused=out/'reused.ump'
    result=run('./prover/prove-'+prover,saved,reused)
    assert b'Exported 4 of ' in result.stderr,result.stderr
    assert run('./check-solution',saved,reused).stdout==b'challenge proven\n'
    return saved

implemented={line.split()[0] for line in run('./prover/prove-complex','--list').stdout.decode().splitlines() if line.endswith('implemented')}
base=out/'axioms.umd';run('./build-axioms','--universes','1',base)
state=base
for name in ['real-normalize-valid','real-set-membership','set-tag-outside']:
    state=prove(name,state,'real','preparation-'+name)
for name in ['cpx-pair-zero','cpx-normalize','cpx-real','cpx-normalize-valid',
             'cpx-normalize-idempotent','cpx-real-projection','cpx-real-imag-zero',
             'cpx-pair-valid','cpx-pair-real','cpx-pair-imag','cpx-pair-injective',
             'cpx-add-valid','cpx-neg-valid','cpx-sub-valid','cpx-mul-valid',
             'cpx-inv-valid','cpx-div-valid','cpx-add-comm','cpx-real-valid','cpx-imag-valid','cpx-pair-roundtrip','cpx-add-assoc','cpx-add-zero','cpx-add-inverse',
             'cpx-mul-comm','cpx-mul-zero','cpx-conjugate-involution','cpx-conjugate-add','cpx-mul-assoc',
             'cpx-distributive','cpx-conjugate-mul','cpx-norm-product','cpx-norm-mul','cpx-add-real','cpx-neg-real','cpx-sub-real','cpx-mul-real','cpx-mul-one','cpx-i-square','cpx-inverse-zero','cpx-norm-positive','cpx-norm-zero','cpx-mul-inverse','cpx-inverse-involution','cpx-inv-real','cpx-div-real','cpx-set-membership']:
    preparation={"cpx-norm-zero":["real-mul-inverse"],"cpx-mul-one":["real-mul-one"],"cpx-add-comm":["real-add-comm"],"cpx-add-assoc":["real-add-assoc"],
                 "cpx-add-zero":["real-add-zero"],"cpx-add-inverse":["real-add-inverse"],
                 "cpx-mul-comm":["real-mul-comm"],"cpx-mul-zero":["real-mul-zero"],
                 "cpx-conjugate-add":["real-neg-add"],
                 "cpx-mul-assoc":["real-mul-assoc","real-mul-neg","real-distributive"]}
    for dep in preparation.get(name,[]):
        state=prove(dep,state,"real","preparation-"+dep)
    state=prove(name,state)
carrier='cpx-set-in-universe'
base2=out/'two-universes.umd';run('./build-axioms','--universes','2',base2)
prepared=prove('real-set-in-universe',base2,'real','preparation-real-set-in-universe')
prepared=prove('real-set-membership',prepared,'real','preparation-carrier-real-membership')
prove(carrier,prepared)
catalog={line.split()[0] for line in run('./definitions/build-complex-challenge','--list').stdout.decode().splitlines()}
assert len(catalog)==48 and implemented==catalog,(catalog-implemented,implemented-catalog)
assert implemented <= report.keys(),implemented-report.keys()
for name in sorted(implemented):
    prove(name,base2 if name==carrier else base,stem='fresh-'+name)
# The carrier theorem also works in the two unbounded universe fragments.
for spec in ['w','V']:
    foundation=out/('axioms-'+spec+'.umd');run('./build-axioms','--universes',spec,foundation)
    prove(carrier,foundation,stem='universe-'+spec)
# Its statement is intentionally unavailable with only one universe.
rejected=out/'rejected-carrier.umd';rejected.unlink(missing_ok=True)
p=subprocess.run(['./definitions/build-complex-challenge',carrier,str(base),str(rejected)],capture_output=True)
assert p.returncode and not rejected.exists() and b'at least two universes' in p.stderr,p.stderr
(report_dir/'costs.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))

workspace.cleanup()
