"""Cost accounting is exclusive; incomplete or overlapping reports fail."""
import importlib.util
from pathlib import Path

root = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('budget', root / 'prover/four-color/experiment/proof-cost-budget.py')
budget = importlib.util.module_from_spec(spec)
spec.loader.exec_module(budget)

def report(non_coloring):
    return dict(scope='test fixture', raw=True, shared=dict(
        generated=100+non_coloring, exported=100+non_coloring,
        checks={k: dict(exit=0) for k in ('kernel-check','independent-check')},
        per_graph=[dict(generated=103,structural_calls=3)],
        assembly=dict(presentation_calls=non_coloring-5,uniform_calls=1,
                      reflection_calls=1,final_calls=0), certificate_bytes=1000))

for n in (10,11):
    result=budget.audit(report(n))
    assert result['coloring_with_preparation_and_transport']==100
    assert result['non_coloring']==n and result['outside']==0
    assert result['meets_budget']==(n==10)
    assert result['exported_partition']
pruned=report(10);pruned['raw']=False;pruned['shared']['exported']=95
assert not budget.audit(pruned)['exported_partition']
for kind in ('failed','overlap','negative','bad-structure'):
    bad=report(10)
    if kind=='failed':bad['shared']['checks']['independent-check']['exit']=1
    if kind=='overlap':bad['shared']['assembly']['final_calls']=1
    if kind=='negative':bad['shared']['generated']=-1
    if kind=='bad-structure':bad['shared']['per_graph'][0]['structural_calls']=104
    try:budget.audit(bad)
    except ValueError:pass
    else:raise AssertionError(kind)
print('Four-color cost budget: exclusive accounting, threshold, pruned scope and rejection tests passed')
