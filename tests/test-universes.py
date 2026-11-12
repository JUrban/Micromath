"""Structural universe-count decoding and independently checked first index laws."""
from pathlib import Path
import json
import re
import subprocess

out=Path('build/universes/check');out.mkdir(parents=True,exist_ok=True)
builder='./definitions/build-universe-challenge'
prover='./prover/prove-universes'
def run(*args):
    p=subprocess.run(list(map(str,args)),capture_output=True)
    assert p.returncode==0,(args,p.stdout,p.stderr)
    return p

def prove(name,state,stem,kind="universe"):
    build_cmd="./definitions/build-"+kind+"-challenge"
    prove_cmd="./prover/prove-"+{"universe":"universes","cardinal":"cardinals","rank":"ranks"}[kind]
    challenge,proof,saved=(out/(stem+s) for s in ('.umd','.ump','-theory.umd'))
    run(build_cmd,name,state,challenge)
    result=run(prove_cmd,challenge,proof,'--save-state',saved)
    assert run('./check-solution',challenge,proof).stdout==b'challenge proven\n'
    m=re.search(rb'Exported (\d+) of (\d+) kernel steps',result.stderr)
    report[stem]={'exported':int(m[1]),'generated':int(m[2]),'bytes':proof.stat().st_size}
    again=out/'again.ump';r=run(prove_cmd,saved,again)
    assert b'Exported 4 of ' in r.stderr
    assert run('./check-solution',saved,again).stdout==b'challenge proven\n'
    return saved

report={}
# A large count is decoded symbolically, including beyond machine-size integers.
for spec in ['0','1','2','3','8','15','16','17','65536','999999','1267650600228229401496703205377','w','V']:
    base=out/(spec+'.umd');run('./build-axioms','--universes',spec,base)
    challenge=out/'domain.umd';run(builder,'univ-domain',base,challenge)
    printed=run('./print-dump','--math',challenge)
    assert not printed.stderr,printed.stderr
    if spec not in ['w','V']:
        assert ('def universeCount = '+spec+'\n').encode() in printed.stdout
    else:
        assert b'def universeCount' not in printed.stdout
# This ordered run separates reusable constructor preparation from conversion.
state=out/'999999.umd'
for name in ['ubd0-cardinality','ubd1-cardinality','universe-base-cardinality','selected-nonempty','univ-recursion','univ-next-specification','univ-next-selected','univ-selected','univ-transitive','univ-pair','univ-upair','univ-powerset','univ-iunion','univ-image','univ-subset','univ-bigunion','univ-union2','univ-context','univ-nonempty']:
    state=prove(name,state,name)
# Attribute the rank/linearity library separately from its selected-class corollary.
challenge,proof,saved=(out/('rank-linearity'+suffix) for suffix in ('.umd','.ump','-theory.umd'))
run('./definitions/build-rank-challenge','universe-linearity',state,challenge)
result=run('./prover/prove-ranks',challenge,proof,'--save-state',saved)
assert run('./check-solution',challenge,proof).stdout==b'challenge proven\n'
m=re.search(rb'Exported (\d+) of (\d+) kernel steps',result.stderr)
report['rank-linearity-preparation']={'exported':int(m[1]),'generated':int(m[2]),'bytes':proof.stat().st_size}
state=prove('selected-linearity',saved,'selected-linearity')
for name in ['univ-next-availability','univ-order','univ-injective','univ-graph-injective','univ-exhaustion','univ-graph-cardinality','univ-prefix-cardinality','raw-universe-image-cardinality']:
    state=prove(name,state,name)
for name in ['selected-set-membership','selected-set-cardinality']:
    state=prove(name,state,name)
for name in ['finite-subset','finite-subset-cardinality']:
    state=prove(name,state,name,'cardinal')
state=prove('univ-exhaustion-bound',state,'univ-exhaustion-bound')
state=prove('univ-domain',state,'univ-domain-999999')
# Boundary counts also exercise dependency loading from bare axioms.
for spec in ['0','1','2','3','8','15','16','17','65536','1267650600228229401496703205377']:
    counted=prove('universe-base-cardinality',out/(spec+'.umd'),'count-'+spec)
    if spec in ['0','1','2']:
        selected=prove('selected-set-membership',counted,'selected-member-'+spec)
        selected=prove('selected-set-cardinality',selected,'selected-card-'+spec)
        prove('univ-domain',selected,'univ-domain-'+spec)
for spec in ['0','w','V']:
    state=prove('selected-nonempty',out/(spec+'.umd'),'nonempty-'+spec)
    for name in ['univ-selected','univ-transitive','univ-pair','univ-upair','univ-powerset','univ-iunion','univ-image','univ-subset','univ-bigunion','univ-union2','univ-context','univ-nonempty','univ-next-specification','univ-next-availability','univ-order','univ-injective','univ-graph-injective','univ-exhaustion','univ-graph-cardinality','univ-prefix-cardinality','raw-universe-image-cardinality']:
        state=prove(name,state,name+'-'+spec)
    if spec=='w':
        state=prove('universe-naturals',state,'universe-naturals','rank')
        for name in ['finite-subset','finite-subset-cardinality']:
            state=prove(name,state,name+'-w','cardinal')
        state=prove('univ-exhaustion-bound',state,'univ-exhaustion-bound-w')
    if spec in ['w','V']:
        prove('univ-domain',state,'univ-domain-'+spec)
# Fresh builds must not depend on cached helper preparation or lemma order.
for spec in ['0','999999','w','V']:
    prove('univ-domain',out/(spec+'.umd'),'domain-from-axioms-'+spec)
# Concrete access to the second universe requires two guaranteed universes.
for spec in ['2','999999','w','V']:
    prove('univ-one-defined',out/(spec+'.umd'),'one-defined-'+spec)
for spec in ['0','1']:
    target=out/'rejected-one.umd';target.unlink(missing_ok=True)
    rejected=subprocess.run([builder,'univ-one-defined',str(out/(spec+'.umd')),str(target)],capture_output=True)
    assert rejected.returncode and b'at least two universes' in rejected.stderr and not target.exists()
# A finite bound beyond machine integers still uses structural conversion.
prove('univ-domain',out/'count-1267650600228229401496703205377-theory.umd','domain-101-bit')
# V cofinality through ordinal ranks; attribute the general rank lemma separately.
state=prove('universe-rank-membership',out/'univ-domain-V-theory.umd','universe-rank-membership','rank')
state=prove('univ-ordinal-subset',state,'univ-ordinal-subset')
prove('univ-rank-cover',state,'univ-rank-cover')
prove('univ-rank-cover',out/'V.umd','rank-cover-from-axioms')
for spec in ['0','1','w']:
    rejected=subprocess.run([builder,'univ-rank-cover',str(out/(spec+'.umd')),str(out/'rejected.umd')],capture_output=True)
    assert rejected.returncode!=0 and b'requires the V universe configuration' in rejected.stderr
# Definition-only number sets, with early failure if univ(0) is unavailable.
for spec in ['1','999999','w','V']:
    target=out/('number-sets-'+spec+'.umd')
    run('./definitions/build-number-sets',out/(spec+'.umd'),target)
    printed=run('./print-dump','--math',target)
    assert not printed.stderr,printed.stderr
    for name,predicate in [('omega','natural'),('integers','integer'),('rationals','rational')]:
        assert ('def '+name+' = select (univ 0) (b0. '+predicate+' b0)').encode() in printed.stdout
    repeated=out/'number-sets-again.umd';run('./definitions/build-number-sets',target,repeated)
    assert target.read_bytes()==repeated.read_bytes()
zero_output=out/'rejected-number-sets.umd'
if zero_output.exists():zero_output.unlink()
rejected=subprocess.run(['./definitions/build-number-sets',str(out/'0.umd'),str(zero_output)],capture_output=True)
assert rejected.returncode!=0 and b'univ(0) requires at least one universe' in rejected.stderr
assert not zero_output.exists()
finitary=out/'number-sets-finitary.umd';run('./build-axioms','--fragment','finitary',finitary)
rejected=subprocess.run(['./definitions/build-number-sets',str(finitary),str(zero_output)],capture_output=True)
assert rejected.returncode!=0 and not zero_output.exists()
(out/'costs.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
