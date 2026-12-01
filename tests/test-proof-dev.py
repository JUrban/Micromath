"""Failure diagnostics, typed proof views and real end-to-end runner checks."""
from pathlib import Path
import json
import runpy
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
tool = runpy.run_path(str(root / 'tools/proof-dev.py'))
parse_profile, parse_named = tool['profile_rows'], tool['named_costs']
assert parse_profile('PROFILE header\nPROFILE phase | nested | 2 20 7 1 2 0 1 2 1\n') == [
    dict(name='phase | nested', calls=2, inclusive=20, exclusive=7,
         define=1, proj1=2, proj2=0, refl=1, sub1=2, sub2=1)]
assert parse_profile('PROFILE incomplete | 1 2\n') == []
def run(*args):
    return subprocess.run(list(map(str,args)),cwd=root,capture_output=True,text=True)

for mode, expected in [
    ('bad-proof-view','Proof shape:'),
    ('bad-proof-apply','logic_apply: antecedent'),
    ('bad-proof-contradiction','logic_contradiction: complementary claim'),
    ('bad-proof-compose','implication composition: middle formula'),
    ('bad-proof-compose-shape','implication composition: first'),
    ('bad-proof-rewrite','equality left endpoint'),
    ('bad-proof-match','active folds'),
    ('bad-proof-profile','failed theorem phase'),
]:
    r=run('./build/tests/test-functions',mode)
    assert r.returncode != 0, (mode,r.stdout,r.stderr)
    assert expected in r.stderr, (mode,r.stderr)
    assert len(r.stderr)<12000, (mode,len(r.stderr))

r=run('./build/tests/test-functions','diagnostic-budget')
assert r.returncode==0 and len(r.stderr)<12000,(r.returncode,r.stderr)
assert r'\x0a' in r.stderr and r'\x22' in r.stderr and r'\x5c' in r.stderr,r.stderr

r=run('./build/tests/test-functions','diagnostic-named-profile')
assert r.returncode==0,(r.stdout,r.stderr)
assert 'Active named builders' in r.stderr and r'child\x0a|' in r.stderr,r.stderr
costs=parse_named(r.stdout,6)
assert (costs['preparation'],costs['target'],costs['outside'])==(2,2,2),costs
rows={r['key']:r for r in costs['lemmas']}
assert rows['target']['inclusive']==4 and rows['target']['own']==2
assert rows['child\n|']['inclusive']==2 and rows['child\n|']['own']==1
assert rows['child\n|']['reused']==1 and rows['saved']['loaded']==1
assert rows['recipe']['built']==1 and rows['recipe']['own']==1
for bad in [r.stdout.replace('NAMED-COST 2 2 2','NAMED-COST 3 2 2'), '']:
    try:parse_named(bad,6)
    except RuntimeError:pass
    else:raise AssertionError('bad accounting accepted')

r=run('./build/tests/test-functions','diagnostic-profile')
assert r.returncode==0 and len(r.stderr)<12000,(r.returncode,r.stderr)
assert 'outer proof phase' in r.stderr and r'inner\x0aphase' in r.stderr,r.stderr
assert '26 scopes omitted' in r.stderr and r.stderr.count('steps so far]')==16,r.stderr
assert 'outer proof phase | 1 0 0' in r.stdout,r.stdout
assert 'nested phase | 40 0 0' in r.stdout,r.stdout

r=run('./build/tests/test-functions')
assert r.returncode==0,(r.stdout,r.stderr)
with tempfile.TemporaryDirectory(prefix='proof-dev-') as temp:
    out=Path(temp)/'verified'
    args=[sys.executable,'tools/proof-dev.py','cardinals','sequence-changes-zero',
          '--no-build','--mode','verify','--profile','--output',out]
    r=run(*args);assert r.returncode==0,(r.stdout,r.stderr)
    report=json.loads((out/'report.json').read_text())
    assert report['status']=='passed'
    assert len(r.stdout.splitlines())==4, r.stdout  # Three checked modes and report path.
    summary=run(sys.executable,'tools/proof-dev.py','report',out)
    assert summary.returncode==0 and 'Tokens: unmeasured' in summary.stdout
    assert 'Continuation totals:' in summary.stdout and '[fresh, checked]' in summary.stdout
    card=run(sys.executable,'tools/proof-search.py','--card','sequence-changes-zero',
             '--kind','theorem','--state',report['base']['path'])
    assert card.returncode==0,(card.stdout,card.stderr)
    assert 'rendered statement (not evidence of a proof):' in card.stdout
    assert 'def (challenge ' in card.stdout or 'def challenge =' in card.stdout
    token_args=[sys.executable,'tools/proof-dev.py','tokens',out,'--scope','fixture-local-goal',
                '--source','synthetic test counters','--start','100','--end','125']
    assert run(*token_args).returncode==0
    assert run(*token_args).returncode!=0  # Do not overwrite measurements.
    assert 'Tokens: 25;' in run(sys.executable,'tools/proof-dev.py','report',out).stdout
    assert json.loads((out/'tokens.json').read_text())['used']==25
    result=report['results'][0]
    for mode in ['continuation','fresh','reuse']:
        assert result[mode]['independently_checked']
        assert len(result[mode]['input_sha256'])==64
        assert result[mode]['bytes']>0
        assert sum(row['exclusive'] for row in result[mode]['profile']) == result[mode]['generated']
        costs=result[mode]['named_costs']
        assert sum(costs[k] for k in ('preparation','target','outside'))==result[mode]['generated']
        assert sum(row['own'] for row in costs['lemmas'])==costs['preparation']+costs['target']
    assert result['reuse']['exported']==4
    assert result['fresh']['named_costs']['preparation']>0
    assert result['fresh']['named_costs']['target']>0
    assert result['reuse']['named_costs']['target']==0
    assert any(r['loaded'] for r in result['reuse']['named_costs']['lemmas'])
    assert report['artifacts']['policy']=='final-state'
    assert {p.name for p in out.glob('*.umd')} == {'base.umd', 'sequence-changes-zero-theory.umd'}
    assert not list(out.glob('*.ump'))
    assert len(report['artifacts']['removed']) == 5
    assert Path(report['final_state']).is_file()
    c=run(sys.executable,'tools/proof-dev.py','compare',out,out,'--json')
    assert c.returncode==0,(c.stdout,c.stderr)
    compared=json.loads(c.stdout)
    assert len(compared['comparisons'])==3
    assert all(r['comparable'] for r in compared['comparisons'])
    assert all(v['delta']==0 for r in compared['comparisons'] for v in r['metrics'].values())
    assert all(c['wall_seconds']>=0 and c['cpu_seconds']>=0 for c in report['commands'])
    changed=dict(report, test_revision=True)
    (out/'report.json').write_text(json.dumps(changed))
    assert 'different report revision; not attributed' in run(sys.executable,'tools/proof-dev.py','report',out).stdout
    assert run(*args).returncode!=0  # No accidental overwriting of an earlier run.
    # Sequential proofs release obsolete states, but preserve external inputs.
    sequential=Path(temp)/'sequential'
    r=run(sys.executable,'tools/proof-dev.py','cardinals','sequence-changes-zero',
          'sequence-changes-membership','--state',report['final_state'],
          '--no-build','--output',sequential)
    assert r.returncode==0,(r.stdout,r.stderr)
    assert {p.name for p in sequential.glob('*.umd')} == {'base.umd','sequence-changes-membership-theory.umd'}
    assert Path(report['final_state']).is_file() and not list(sequential.glob('*.ump'))
    # Explicit full retention remains available for certificate inspection.
    retained=Path(temp)/'retained'
    r=run(sys.executable,'tools/proof-dev.py','cardinals','sequence-changes-zero',
          '--state',report['final_state'],'--no-build','--keep-artifacts','--output',retained)
    assert r.returncode==0,(r.stdout,r.stderr)
    assert (retained/'sequence-changes-zero.umd').is_file()
    assert (retained/'sequence-changes-zero.ump').is_file()
    assert json.loads((retained/'report.json').read_text())['artifacts']=={'policy':'all','removed':[]}
    failed=Path(temp)/'failed'
    r=run(sys.executable,'tools/proof-dev.py','cardinals','nonexistent-lemma',
          '--no-build','--output',failed)
    assert r.returncode!=0
    assert json.loads((failed/'report.json').read_text())['status']=='failed'
    assert 'Last command log:' in r.stderr and 'Unknown' in r.stderr
    summary=run(sys.executable,'tools/proof-dev.py','report',failed)
    assert summary.returncode==0 and 'failed' in summary.stdout and 'Last command log:' in summary.stdout
    assert run(sys.executable,'tools/proof-dev.py','tokens',failed,'--scope','test',
               '--source','test','--start','2','--end','1').returncode!=0
    # Byte and line limits apply even to a single gigantic diagnostic line.
    sys.path.insert(0,str(root/'tools'))
    from proof_report import failure_excerpt
    (failed/'huge.log').write_text('x'*20000+'\nlast diagnostic\n')
    excerpt=failure_excerpt(failed,{'commands':[{'log':'huge.log'}]})
    assert len(excerpt)<4200 and excerpt.endswith('last diagnostic')
    assert run(sys.executable,'tools/proof-dev.py','cardinals','x','--state',Path(temp)/'absent').returncode!=0
    # Cross-family preparation is checked separately; cache switches apply only
    # to selected targets. A retry consumes a retained input, never a partial
    # failed output, and verifies its hash before invoking the regular runner.
    prepared=Path(temp)/'prepared'
    r=run(sys.executable,'tools/proof-dev.py','cardinals','sequence-changes-membership',
          '--prepare','cardinals:sequence-changes-zero','--no-build',
          '--no-cache','--no-recipes','--output',prepared)
    assert r.returncode==0,(r.stdout,r.stderr)
    pr=json.loads((prepared/'report.json').read_text())
    assert len(pr['preparations'])==1 and pr['preparations'][0]['proof']['independently_checked']
    commands=pr['commands']
    assert '--no-recipes' not in next(c['argv'] for c in commands if c['label']=='prepare-1-cardinals-sequence-changes-zero')
    assert '--no-recipes' in next(c['argv'] for c in commands if c['label']=='sequence-changes-membership')
    assert 'Explicit prerequisite proofs (1, separate certificates)' in run(sys.executable,'tools/proof-dev.py','report',prepared).stdout
    import hashlib
    retained_input=Path(pr['final_state'])
    fake=Path(temp)/'retry-input';fake.mkdir()
    retry={'family':'cardinals','challenge':'sequence-changes-membership',
           'state':str(retained_input),'base':pr['base']['path'],
           'input_sha256':hashlib.sha256(retained_input.read_bytes()).hexdigest(),
           'flags':['--no-cache','--no-recipes'],'profile':False}
    (fake/'report.json').write_text(json.dumps({'status':'failed','retry':retry}))
    shown=run(sys.executable,'tools/proof-dev.py','retry',fake,'--show')
    assert shown.returncode==0 and '--no-recipes' in shown.stdout and str(retained_input) in shown.stdout
    retried=Path(temp)/'retried'
    r=run(sys.executable,'tools/proof-dev.py','retry',fake,'--no-build','--output',retried)
    assert r.returncode==0,(r.stdout,r.stderr)
    assert json.loads((retried/'report.json').read_text())['status']=='passed'
    retry['input_sha256']='0'*64
    (fake/'report.json').write_text(json.dumps({'status':'failed','retry':retry}))
    r=run(sys.executable,'tools/proof-dev.py','retry',fake,'--show')
    assert r.returncode!=0 and 'input changed' in r.stderr
    assert run(sys.executable,'tools/proof-dev.py','cardinals','x','--prepare','bad:x').returncode!=0
print('Proof development: bounded diagnostics, views, fresh/continuation/reuse and failure reports passed')
