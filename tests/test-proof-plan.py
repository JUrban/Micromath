"""Integration status cannot promote a source callback or a design contract to proof."""
from copy import deepcopy
import json
from pathlib import Path
import runpy
import subprocess
import tempfile

root=Path(__file__).resolve().parents[1]
api=runpy.run_path(str(root/'tools/proof-plan.py'))
plan=json.loads((root/'prover/jordan/grid-plan.json').read_text())
api['validate'](plan)
focused=api['focus_nodes'](plan,'grid-polygon-at-most-two')
assert 'grid-polygon-at-most-two' in focused
assert 'grid-polygon-jordan' not in focused
for node in focused.values():assert set(node['requires'])<=set(focused)
try:api['focus_nodes'](plan,'missing')
except ValueError:pass
else:raise AssertionError('unknown focus accepted')
# A cold source-only view must not run or infer availability from a binary.
source=subprocess.run(['python3','tools/proof-plan.py','prover/four-color/mathematical-plan.json',
    '--focus','color-bit-reconstruction','--source-only','--contract','--json'],
    cwd=root,check=True,capture_output=True,text=True)
source=json.loads(source.stdout)
assert source['target']=='color-bit-reconstruction'
assert source['nodes']['color-bit-reconstruction']['builder']=='unchecked'
assert source['contract_text'].startswith('#')
assert not any(n['observations'] for n in source['nodes'].values())
assert 'ordinary-combinatorial-four-color' not in source['nodes']
section=api['contract_text']('tools/README.md#integration-plans')
assert section.startswith('## Integration plans')
assert '\n## ' not in section
for mutate in [
    lambda p:p['nodes'][p['target']].update(status='proved'),
    lambda p:p['nodes'][p['target']]['requires'].append('missing'),
    lambda p:p['nodes'][p['target']]['requires'].append(p['target']),
    lambda p:p['nodes'].update(orphan={'contract':'AGENTS.md','requires':[]}),
    lambda p:p['nodes'][p['target']].update(contract='prover/jordan/GridArgument.md#absent'),
]:
    changed=deepcopy(plan);mutate(changed)
    try:api['validate'](changed)
    except ValueError:pass
    else:raise AssertionError('invalid plan accepted')
cmd=['python3','tools/proof-plan.py','prover/jordan/grid-plan.json','--json']
result=subprocess.run(cmd,cwd=root,check=True,capture_output=True,text=True)
report=json.loads(result.stdout)
assert report['nodes']['grid-polygon-jordan']['builder']=='implemented'
assert report['nodes']['grid-polygon-at-most-two']['builder']=='implemented'
assert report['nodes']['common-boundary-pair']['builder']=='implemented'
assert report['nodes']['boundary-reachability']['builder']=='implemented'
assert report['nodes']['exterior-boundary-label']['builder']=='implemented'
assert report['nodes']['grid-polygon-jordan-from-bound']['builder']=='implemented'
assert not any(n['observations'] for n in report['nodes'].values())
# The final spine must actually request the dependencies stated in the ledger.
index=runpy.run_path(str(root/'tools/proof-search.py'))['make_index'](root)[0]
target=next(e for e in index if e['kind']=='theorem' and e['family']=='topology' and e['name']=='grid-polygon-jordan')
dependencies={d['name'] for proof in target['proofs'] for d in proof['prerequisites']}
assert dependencies==set(plan['nodes']['grid-polygon-jordan']['requires']),dependencies
# The final continuous-curve spine requests the exact two component interfaces.
final_plan=json.loads((root/'prover/jordan/separation-plan.json').read_text())
api['validate'](final_plan)
assert final_plan['target']=='jordan-curve'
target=next(e for e in index if e['kind']=='theorem' and e['family']=='topology' and e['name']=='jordan-curve')
dependencies={d['name'] for proof in target['proofs'] for d in proof['prerequisites']}
assert dependencies==set(final_plan['nodes']['jordan-curve']['requires']),dependencies
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)/'report.json'
    path.write_text(json.dumps({'family':'topology','status':'failed','results':[]}))
    bad=subprocess.run(cmd+['--report',str(path)],cwd=root,capture_output=True,text=True)
    assert bad.returncode!=0 and 'expected a passed topology' in bad.stderr
print('Proof plans: missing contracts, implemented integration callback, unknown/cyclic/orphan obligations and status separation passed')
