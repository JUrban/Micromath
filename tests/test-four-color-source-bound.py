"""Finite source-score caps: four real cases and malformed DAG rejection."""
import copy
import importlib.util
import json
from pathlib import Path
import resource
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parents[1];BASE=ROOT/'build/four-color'
spec=importlib.util.spec_from_file_location('source_bound',ROOT/'prover/four-color/experiment/source-bound-input.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
f=m.g.qm.fields;tup=m.g.p.tup
def replace(value,index,entry):
    fields=f(value);fields[index]=entry;return tup(*fields)
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(2560*1024**2,)*2)
    resource.setrlimit(resource.RLIMIT_FSIZE,(1024**3,)*2)
def run(command,**kw):
    result=subprocess.run(list(map(str,command)),capture_output=True,timeout=120,preexec_fn=limits,**kw)
    assert result.returncode==0,(result.stdout[-1000:],result.stderr[-1500:])
    return result.stdout
def source_providers(prefix):
    imports={line.split()[0] for line in prefix.with_suffix('.assumptions').read_text().splitlines()}
    assert imports.isdisjoint({'consumer-transport','source-bound-induction',
                               'source-bound-map-transport','semantic-source-root','semantic-source-map'})
    components=prefix.with_suffix('.components.tsv').read_text()
    for name in ('semantic-source-root','semantic-source-map'):
        assert f'{name}\t4\t' in components
    return imports
cases,search=m.cases(BASE/'reference/configurations.v')
assert [x['degree'] for x in search]==[5,6,7,8]
assert [x['nodes'] for x in search]==[9,75,79,13]
assert [x['source_rules'] for x in search]==[6,14,40,11]
with tempfile.TemporaryDirectory(prefix='source-bound-test-',dir=BASE) as temporary:
    d=Path(temporary);prefix=d/'certificate';source=d/'input'
    command=[BASE/'guarded-bound-certificate','--semantic','--direct','--source',source,prefix]
    m.write(source,cases);run(command)
    report=json.loads(prefix.with_suffix('.json').read_text())
    assert report['cases']==4
    assert report['generated']<14000000 and report['exported']<7000000
    assert 'checker-soundness' not in source_providers(prefix)
    assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')])
    (d/'challenge.umd').symlink_to(prefix.with_suffix('.umd'))
    with prefix.with_suffix('.ump').open('rb') as proof:
        assert b'challenge proven' in run([BASE/'independent-check'],cwd=d,stdin=proof)
    report.update(certificate_bytes=prefix.with_suffix('.ump').stat().st_size,search=search,
                  sources=json.loads(prefix.with_suffix('.sources.json').read_text()))
    # Larger whole-presentation inputs need indices/list sizes beyond 4096.
    # These two fields are unused by source-bound semantics. A match for
    # another hub is legal when no node selects it.
    local,matches=copy.deepcopy(cases[0]);wide=replace(local,2,[0]*5300)
    foreign=copy.deepcopy(cases[1][1][0])
    assert f(foreign)[1]!=f(matches[0])[1]
    wide=replace(wide,4,5300);m.write(source,[(wide,matches+[foreign])]);run(command)
    assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')])
    with prefix.with_suffix('.ump').open('rb') as proof:
        assert b'challenge proven' in run([BASE/'independent-check'],cwd=d,stdin=proof)
    report['wide_input_checked']=5300
    report['unused_other_hub_match_checked']=True
    bad=[]
    local,matches=copy.deepcopy(cases[0]);bad.append((replace(local,3,0),matches))
    local,matches=copy.deepcopy(cases[0]);bad.append((local,[]))
    local,matches=copy.deepcopy(cases[0]);bad.append((local,[foreign]))
    local,matches=copy.deepcopy(cases[0]);nodes=f(local)[5]
    root=f(nodes[-1]);root[4]=len(nodes)-1;nodes[-1]=tup(*root);bad.append((local,matches))
    local,matches=copy.deepcopy(cases[0]);nodes=f(local)[5]
    root=f(nodes[-1]);root[3]=4096;nodes[-1]=tup(*root);bad.append((local,matches))
    local,matches=copy.deepcopy(cases[0]);nodes=f(local)[5]
    root=f(nodes[-1]);root[1]=[4096];nodes[-1]=tup(*root);bad.append((local,matches))
    local,matches=copy.deepcopy(cases[0]);nodes=f(local)[5]
    root=f(nodes[-1]);root[2]=5;nodes[-1]=tup(*root);bad.append((local,matches))
    for case in bad:
        m.write(source,[case]);result=subprocess.run(list(map(str,command)),capture_output=True,timeout=30,preexec_fn=limits)
        assert result.returncode and b'certificate rejected' in result.stderr,result.stderr[-1500:]
    report['rejected_mutations']=len(bad)
    # Close the finite arity coverage, while still retaining source exclusions.
    uniform=tup(5,9,5,cases);up=d/'uniform'
    ucommand=[BASE/'guarded-bound-certificate','--semantic','--direct','--uniform',source,up]
    m.write_uniform(source,uniform);run(ucommand)
    ur=json.loads(up.with_suffix('.json').read_text())
    assert ur['generated']<34000000
    assert source_providers(up).isdisjoint({'checker-soundness','uniform-source-coverage'})
    assert b'challenge proven' in run([ROOT/'check-solution',up.with_suffix('.umd'),up.with_suffix('.ump')])
    (d/'challenge.umd').unlink();(d/'challenge.umd').symlink_to(up.with_suffix('.umd'))
    with up.with_suffix('.ump').open('rb') as proof:
        assert b'challenge proven' in run([BASE/'independent-check'],cwd=d,stdin=proof)
    ur['certificate_bytes']=up.with_suffix('.ump').stat().st_size
    # A valid restricted-part bound cannot establish an unrestricted bound.
    rules,names=m.g.lb.d.load_catalog(ROOT/'definitions/four-color/discharge-catalog.c')
    full=m.g.lb.d.symmetrize([rules[name] for name in names])
    part=[m.g.lb.d.sector() for _ in range(8)];part[0]=m.g.lb.d.sector(s=(6,7))
    narrow,_=m.g.search(part,[2],5,full,[],tables=([m.g.lb.box(r) for r in m.g.lb.d.source(full,8)],[]))
    m.write(source,[narrow]);run(command) # independently generated checked fact
    assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')])
    swapped=cases[:];swapped[0],swapped[1]=swapped[1],swapped[0]
    bad_uniform=[tup(5,8,5,cases[:3]),tup(6,9,5,cases[1:]),tup(5,9,5,swapped),
                 tup(5,9,4,cases),tup(5,9,5,cases[:3]+[narrow])]
    for value in bad_uniform:
        m.write_uniform(source,value)
        result=subprocess.run(list(map(str,ucommand)),capture_output=True,timeout=120,preexec_fn=limits)
        assert result.returncode and b'certificate rejected' in result.stderr,result.stderr[-1500:]
    ur['rejected_mutations']=len(bad_uniform);report['uniform']=ur
    capcommand=[BASE/'guarded-bound-certificate','--semantic','--direct','--degree-cap',source,up]
    m.write_uniform(source,uniform);run(capcommand)
    cr=json.loads(up.with_suffix('.json').read_text())
    assert source_providers(up).isdisjoint({'checker-soundness','uniform-source-coverage'})
    assert b'challenge proven' in run([ROOT/'check-solution',up.with_suffix('.umd'),up.with_suffix('.ump')])
    with up.with_suffix('.ump').open('rb') as proof:
        assert b'challenge proven' in run([BASE/'independent-check'],cwd=d,stdin=proof)
    cr['certificate_bytes']=up.with_suffix('.ump').stat().st_size
    # Bound 6 is a valid (weaker) score bound, but cannot justify the cutoff 12.
    sixcases=[(replace(c[0],3,6),c[1]) for c in copy.deepcopy(cases)]
    six=tup(5,9,6,sixcases);m.write_uniform(source,six);run(ucommand)
    assert b'challenge proven' in run([ROOT/'check-solution',up.with_suffix('.umd'),up.with_suffix('.ump')])
    result=subprocess.run(list(map(str,capcommand)),capture_output=True,timeout=120,preexec_fn=limits)
    assert result.returncode and b'certificate rejected' in result.stderr
    cr['wrong_bound_rejected']=True;report['degree_cap']=cr
    (BASE/'source-bound-results.json').write_text(json.dumps(report,indent=2)+'\n')
print('Source bounds 5..8, uniform bound and degree cap: both checkers; exclusions retained; malformed DAGs, incomplete/restricted covers and a weaker score bound rejected; temporary artifacts removed')
