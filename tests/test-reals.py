"""Incremental real-library proofs, independently replayed and measured.
Keep rational and context preparation separate from their small corollaries.
"""
import json
import re
import subprocess
import tempfile
from pathlib import Path
report_dir=Path('build/reals/check');report_dir.mkdir(parents=True,exist_ok=True)
workspace=tempfile.TemporaryDirectory(prefix='reals-proofs-')
out=Path(workspace.name)

def run(*args):
    p=subprocess.run(list(map(str,args)),capture_output=True)
    assert p.returncode==0,(args,p.stdout,p.stderr)
    return p

def prove(name,state,kind='real',stem=None):
    stem=stem or name
    challenge,proof=out/'challenge.umd',out/'proof.ump'
    # Two checkpoints suffice: retain the input until the new state and its
    # reuse certificate have both passed the independent checker.
    saved=out/('state-1.umd' if state==out/'state-0.umd' else 'state-0.umd')
    run('./definitions/build-'+kind+'-challenge',name,state,challenge)
    prover={'real':'reals','rational':'rationals','universe':'universes','rank':'ranks'}[kind]
    result=run('./prover/prove-'+prover,challenge,proof,'--save-state',saved)
    assert run('./check-solution',challenge,proof).stdout==b'challenge proven\n'
    m=re.search(rb'Exported (\d+) of (\d+) kernel steps',result.stderr)
    report[stem]={'exported':int(m[1]),'generated':int(m[2]),'bytes':proof.stat().st_size}
    reused=out/'reused.ump'
    result=run('./prover/prove-'+prover,saved,reused)
    assert b'Exported 4 of ' in result.stderr,result.stderr
    assert run('./check-solution',saved,reused).stdout==b'challenge proven\n'
    return saved

report={}
implemented={line.split()[0] for line in run('./prover/prove-reals','--list').stdout.decode().splitlines() if line.endswith('implemented')}
base=out/'axioms.umd';run('./build-axioms','--universes','2',base)
minimal=out/'axioms-one.umd';run('./build-axioms','--universes','1',minimal)
state=base
for name in ['set-tag-outside','real-normalize','dedekind-cut-context',
             'dedekind-cuts-membership','real-context','real-normalize-idempotent']:
    state=prove(name,state)
state=prove('to-rat-closed',state,'rational','rational-library-preparation')
for name in ['real-rational','real-normalize-valid']:
    state=prove(name,state)
# Attribute the reusable universe/induction preparation before number sets.
for name in ['univ-recursion','univ-next-specification']:
    state=prove(name,state,'universe','preparation-'+name)
state=prove('universe-naturals',state,'rank','preparation-universe-naturals')
state=prove('univ-zero-nonempty',state,'universe')
state=prove('natural-set-membership',state)
state=prove('univ-upair',state,'universe','preparation-univ-upair')
state=prove('integer-set-membership',state)
state=prove('rational-set-membership',state)
state=prove('rational-cut-membership',state)
for name in ['rat-le-transitive','rat-min-normalize','rat-eq-order','rat-less-irreflexive']:
    state=prove(name,state,'rational','preparation-'+name)
state=prove('rational-cut-order',state)
state=prove('rational-cut-injective',state)
for name in ['rat-mul-comm','rat-mul-inv','rat-div-closed','rat-le-add','rat-less-translate','rat-less-le','rat-sub-add',
             'rat-midpoint-double','rat-midpoint-between','rat-midpoint-closed','rat-predecessor-less','rat-less-transitive']:
    state=prove(name,state,'rational','preparation-'+name)
state=prove('rational-cut-valid',state)
for name in ['real-encode-rational','real-cut-valid','real-encode-valid','real-encode-cut',
             'real-cut-encode','real-cut-injective','real-set-membership']:
    state=prove(name,state)
# Order now depends on max and the union-of-cuts bridge. Prepare cut
# validity first so these costs are not mislabelled as order transitivity.
lattice = ['dedekind-cut-linear','cut-intersection-valid','cut-union-valid','real-le-cut','real-le-antisymmetric','real-le-transitive','real-le-linear',
           'real-min-comm','real-max-comm','real-min-idempotent','real-max-idempotent',
           'real-min-valid','real-max-valid','real-add-valid','real-neg-valid',
           'real-sub-valid','real-mul-valid','real-div-valid','real-pos-valid','real-inv-valid','real-sup-valid',
           'real-min-assoc','real-max-assoc',
           'real-min-absorption','real-max-absorption','real-le-min',
           'real-sup-over-valid','real-add-cut','real-add-comm','cut-add-member','cut-max-member','cut-add-valid','real-add-rational','real-cut-add-rational','real-add-lower','real-add-zero',
           'real-add-assoc','real-cut-neg-rational','real-neg-rational','real-sub-rational','cut-neg-valid','real-max-dual','real-min-rational','real-max-rational','real-pos-rational','real-min-translate','real-rational-density','real-sup-upper','real-sup-least','real-sup-singleton','real-mul-comm','real-inverse-zero','cut-positive-mul-valid','cut-positive-mul-member','cut-positive-distributive','cut-nonnegative-distributive','real-positive-distributive','real-mul-zero','cut-positive-inv-valid','real-inv-rational','real-mul-rational','real-div-rational','real-positive-decomposition','real-mul-one','real-archimedean','cut-positive-inv-involution','cut-positive-inv-positive','real-inverse-positive','real-inverse-involution','cut-step-boundary','real-add-inverse','real-positive-mul-assoc','real-min-mul-nonnegative','real-neg-add','real-mul-neg','real-mul-assoc','real-distributive','cut-inverse-product-upper','cut-positive-mul-inverse','real-mul-inverse','real-set-in-universe']
for name in lattice:
    if name == 'real-set-in-universe':
        for dependency in ['univ-one-defined','univ-order','univ-transitive','univ-upair','univ-powerset','univ-subset','univ-image']:
            stem='preparation-'+dependency
            if stem not in report:
                state=prove(dependency,state,'universe',stem)
    if name == 'cut-positive-mul-inverse':
        state=prove('rat-relative-gap',state,'rational','preparation-rat-relative-gap')
    if name == 'real-add-rational':
        state=prove('rat-add-dense',state,'rational','preparation-rat-add-dense')
    if name == 'cut-positive-distributive':
        state=prove('rat-positive-add',state,'rational','preparation-rat-positive-add')
    if name == 'cut-positive-mul-member':
        state=prove('rat-positive-scale',state,'rational','preparation-rat-positive-scale')
    if name == 'cut-step-boundary':
        for dependency in ['rat-natural-successor','rat-progression-successor','rat-progression-bound']:
            state=prove(dependency,state,'rational','preparation-'+dependency)
    if name == 'cut-positive-inv-involution':
        state=prove('rat-inv-strict-antitone',state,'rational','preparation-rat-inv-strict-antitone')
    if name == 'real-archimedean':
        for dependency in ['rat-less-integer','rat-le-integer','rat-numerator-product','rat-positive-natural-bound','rat-natural-upper','rat-natural-bound']:
            state=prove(dependency,state,'rational','preparation-'+dependency)
    if name == 'cut-positive-mul-valid':
        for dependency in ['rat-min-absorption','rat-le-scale','rat-pos-nonnegative','rat-mul-zero']:
            state=prove(dependency,state,'rational','preparation-'+dependency)
    if name == 'cut-positive-inv-valid':
        for dependency in ['rat-mul-assoc','rat-inv-positive','rat-inv-antitone']:
            state=prove(dependency,state,'rational','preparation-'+dependency)
    if name == 'real-inv-rational':
        for dependency in ['rat-inv-mul','rat-inv-neg','rat-less-le-transitive']:
            state=prove(dependency,state,'rational','preparation-'+dependency)
    if name == 'real-mul-rational':
        for dependency in ['rat-less-scale','rat-max-cases','rat-le-less-transitive','rat-product-dense','rat-signed-product','rat-positive-product','rat-nonnegative-nonzero-positive']:
            state=prove(dependency,state,'rational','preparation-'+dependency)
    state=prove(name,state)
# New order-only supremum interfaces are measured after the original catalog,
# keeping its before/after costs comparable (including shared helper setup).
for name in ['real-sup-maximum','real-sup-pair','real-sup-monotone','real-sup-over-image','real-sup-rational-approximation','real-sup-upper-characterization']:
    state=prove(name,state)
# Extend the explicit dependency-ordered core with any newly registered
# theorems, exercising their ordinary on-demand prerequisite getters as well.
for name in sorted(implemented-report.keys()):
    state=prove(name,state)
# Fresh derivations must not rely on the preparation order above.
for name in sorted(implemented):
    prove(name,base if name == 'real-set-in-universe' else minimal,stem='fresh-'+name)
for spec in ['w','V']:
    foundation=out/('axioms-'+spec+'.umd')
    run('./build-axioms','--universes',spec,foundation)
    prove('dedekind-cuts-membership',foundation,stem='foundation-'+spec)
    prove('natural-set-membership',foundation,stem='natural-set-'+spec)
    prove('real-set-in-universe',foundation,stem='real-set-in-universe-'+spec)
for spec in ['2','8','999999']:
    foundation=out/('axioms-'+spec+'.umd')
    run('./build-axioms','--universes',spec,foundation)
    prove('univ-zero-nonempty',foundation,'universe','univ-zero-'+spec)
    prove('real-set-in-universe',foundation,stem='real-set-in-universe-'+spec)
rejected=out/'rejected-one.umd';rejected.unlink(missing_ok=True)
r=subprocess.run(['./definitions/build-real-challenge','real-set-in-universe',str(minimal),str(rejected)],capture_output=True)
assert r.returncode and b'at least two universes' in r.stderr and not rejected.exists()
zero=out/'zero.umd';run('./build-axioms','--universes','0',zero)
rejected=out/'rejected-zero.umd';rejected.unlink(missing_ok=True)
r=subprocess.run(['./definitions/build-universe-challenge','univ-zero-nonempty',str(zero),str(rejected)],capture_output=True)
assert r.returncode and not rejected.exists()
catalog={line.split()[0] for line in run('./definitions/build-real-challenge','--list').stdout.decode().splitlines()}
assert implemented == catalog, (catalog-implemented,implemented-catalog)
assert implemented <= report.keys(), implemented-report.keys()
assert {'fresh-'+name for name in implemented} <= report.keys()
(report_dir/'costs.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))

workspace.cleanup()
