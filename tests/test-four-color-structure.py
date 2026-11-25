"""Untrusted shape witness regression; no kernel proof is asserted here."""
import copy
import importlib.util
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
path=ROOT/'prover/four-color/experiment/structure-data.py'
spec=importlib.util.spec_from_file_location('structure',path)
structure=importlib.util.module_from_spec(spec)
spec.loader.exec_module(structure)


def rejected(data, diagnostic):
    try:
        structure.audit(data)
    except ValueError as error:
        assert diagnostic in str(error), str(error)
    else:
        raise AssertionError('malformed structure accepted')


for name in ['cf001','cf002','cf004','cf006','cf110','cf328']:
    words=(ROOT/f'prover/four-color/data/{name}.config').read_text().split()
    size=int(words[2]);indices=list(map(int,words[3:3+size]));program=words[3+size:-1]
    old=structure.maps.configuration(program,indices)
    enriched=structure.maps.configuration(program,indices,with_map=True)
    m=enriched.pop('dart_map')
    assert old==enriched  # Existing SAT/diagram inputs remain unchanged.
    result=structure.audit(m)
    assert result['contract_size']==size and bool(result['triad'])==(size==4)
    if size==4:
        assert len(result['triad']['incidences'])>=3
    # Either dart can represent the contracted edge.
    reversed_edges=copy.deepcopy(m)
    reversed_edges['contract']=[m['edge'][x] for x in m['contract']]
    assert structure.audit(reversed_edges)['contract_size']==size
    duplicate=copy.deepcopy(m);duplicate['contract']*=2
    rejected(duplicate,'node-simple')
    on_ring=copy.deepcopy(m);on_ring['contract']=[m['ring'][0]]
    rejected(on_ring,'off-ring')
    empty=copy.deepcopy(m);empty['contract']=[]
    rejected(empty,'size 1..4')
    malformed=copy.deepcopy(m);malformed['face'][0]=len(m['face'])
    rejected(malformed,'permutations')
    ring=copy.deepcopy(m);ring['ring'][0]=ring['ring'][1]
    rejected(ring,'face-simple')
    # A non-order-preserving relabeling must not change structural validity.
    n=len(m['edge']);rename=lambda x:n-1-x
    relabeled={k:[rename(m[k][rename(x)]) for x in range(n)] for k in ('edge','node','face')}
    relabeled.update({k:[rename(x) for x in m[k]] for k in ('ring','contract')})
    assert structure.audit(relabeled)['contract_size']==size
print('Structural witness preparation: six shapes, four-edge triad, orientation/'
      'label invariance, unchanged graph output and malformed-input rejection passed')
