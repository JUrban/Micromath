"""Rank/hierarchy/universe statements, independent replay and saved libraries."""
from pathlib import Path
import json
import re
import struct
import subprocess

out=Path('build/ranks/check');out.mkdir(parents=True,exist_ok=True)
BUILDER='./definitions/build-rank-challenge'
PROVER='./prover/prove-ranks'
def run(*args):
    p=subprocess.run(list(map(str,args)),capture_output=True)
    assert p.returncode==0,(args,p.stdout,p.stderr)
    return p

def kernel(path):
    data=Path(path).read_bytes()
    assert data[:8]==b'MiMATH\0\4'
    last,count=struct.unpack_from('<QQ',data,8)
    return last,[struct.unpack_from('<4Q',data,24+32*i) for i in range(count)]

def checked(challenge,proof):
    assert run('./check-solution',challenge,proof).stdout==b'challenge proven\n'

def measure(result,proof):
    m=re.search(rb'Exported (\d+) of (\d+) kernel steps',result.stderr)
    assert m,result.stderr
    return {'exported':int(m[1]),'generated':int(m[2]),'bytes':proof.stat().st_size}

run('./build-axioms','--fragment','finitary',out/'finitary.umd')
run('./build-axioms','--universes','0',out/'universe-0.umd')
names=[line.split()[0] for line in run(BUILDER,'--list').stdout.decode().splitlines()]
assert all(line.split(maxsplit=1)[1]=='implemented' for line in run(PROVER,'--list').stdout.decode().splitlines())
for name in names:
    base=out/('universe-0.umd' if name.startswith('universe-') else 'finitary.umd')
    challenge=out/(name+'-definition.umd')
    run(BUILDER,name,base,challenge)
    last,original=kernel(base);newlast,thms=kernel(challenge)
    assert thms[:len(original)]==original
    extra=thms[len(original):]
    assert len(extra)==newlast-last
    for symbol,(lhs,f,x,y) in enumerate(extra,last+1):
        assert lhs==symbol and max(f,x,y)<lhs
    shown=run('./print-dump','--math','--no-numbers',challenge)
    assert not shown.stderr,(name,shown.stderr)
    if not name.startswith('universe-'):assert b'rawUniv' not in shown.stdout
    repeated=out/'repeated.umd';run(BUILDER,name,challenge,repeated)
    assert repeated.read_bytes()==challenge.read_bytes()

# Prepare recursion and the reusable ordinal prerequisites separately.
# Zero selected universes: none of the proofs may rely on base nonemptiness.
state=out/'universe-0.umd'
report={'preparation':{},'milestones':{}}
preparation=['membership-recursion','ordinal-member','ordinal-successor','ordinal-comparison','membership-irreflexive','ordinal-union','ordinal-subset-order','transitive-successor-subset','membership-induction']
for name in preparation:
    challenge,proof,saved=(out/(name+suffix) for suffix in ('.umd','.ump','-theory.umd'))
    run('./definitions/build-set-theory-challenge',name,state,challenge)
    result=run('./prover/prove-set-theory',challenge,proof,'--save-state',saved)
    checked(challenge,proof);report['preparation'][name]=measure(result,proof);state=saved

# Dependency order makes each row an incremental cost, not a fresh library.
order=['ordinal-part','rank-recursion','rank-empty','rank-ordinal','rank-member','rank-bound',
       'hierarchy-recursion','hierarchy-empty','hierarchy-membership',
       'universe-height','universe-rank','universe-hierarchy','universe-characterization','universe-rank-membership','universe-linearity','universe-naturals']
assert set(order)==set(names)
for name in order:
    challenge,proof,saved=(out/(name+suffix) for suffix in ('.umd','.ump','-theory.umd'))
    run(BUILDER,name,state,challenge)
    result=run(PROVER,challenge,proof,'--save-state',saved,'--profile')
    (out/(name+'.log')).write_bytes(result.stderr)
    checked(challenge,proof);report['milestones'][name]=measure(result,proof)
    assert report['milestones'][name]['exported']>4
    resumed=out/'resumed.ump';r=run(PROVER,saved,resumed);checked(saved,resumed)
    assert measure(r,resumed)['exported']==4
    state=saved
# Rank and hierarchy genuinely need only the finitary fragment.
challenge=out/'hierarchy-membership-definition.umd';proof=out/'finitary-hierarchy.ump'
result=run(PROVER,challenge,proof);checked(challenge,proof)
report['finitary-hierarchy-from-axioms']=measure(result,proof)
# Also check full on-demand dependency construction from a fresh universe dump.
challenge=out/'universe-linearity-definition.umd';proof=out/'fresh-linearity.ump'
result=run(PROVER,challenge,proof);checked(challenge,proof)
report['linearity-from-axioms']=measure(result,proof)
# Index selection changes the strength, not the closure/linearity proof.
for spec in ['1','w','V']:
    base=out/('universes-'+spec+'.umd');challenge=out/('linearity-'+spec+'.umd');proof=out/('linearity-'+spec+'.ump')
    run('./build-axioms','--universes',spec,base)
    run(BUILDER,'universe-linearity',base,challenge)
    run(PROVER,challenge,proof);checked(challenge,proof)
(out/'costs.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
print(f'{len(order)} rank/hierarchy/universe milestones independently checked and reloaded.')
