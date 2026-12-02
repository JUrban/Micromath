"""Differential host preparation; proposals remain independently checked."""
import copy
import importlib.util
from pathlib import Path
import random

ROOT=Path(__file__).resolve().parents[1]
HERE=ROOT/'prover/four-color/experiment'


def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value)
    return value


host=module('host-preparation').load()
assert host is not None, 'build/four-color/host-preparation.so must be built'
structure=module('structure-input');maps=structure.source.maps
quiz=module('quiz-input');archive=module('proposal-archive');bound=module('local-bound-input')
randomizer=random.Random(408)
catalog=structure.source.inputs.read_catalog(ROOT/'build/four-color/reference/configurations.v')
compared=0
for name,program,indices in catalog:
    expected=maps._configuration_map(program)
    assert host.configuration_map(program)==expected,name
    graph=maps.configuration(program,indices,with_map=True)
    for data in (graph,quiz.reflect_graph(graph)):
        native=structure._native;structure._native=None
        try:expected=structure.witnesses(data)
        finally:structure._native=native
        assert host.structure_witnesses(data)==expected,(name,'structure')
        compared+=1

# Retain the old constructor checks on malformed maps and contracts.
for key,change in (('edge',lambda row:row.__setitem__(0,0)),
                   ('face',lambda row:row.__setitem__(0,len(row))),
                   ('ring',lambda row:row.reverse()),
                   ('contract',lambda row:row.extend(row))):
    data=copy.deepcopy(graph);change(data['dart_map'][key])
    try:host.structure_witnesses(data)
    except ValueError:pass
    else:raise AssertionError(('invalid structure accepted',key))

classifications=0
for n in range(2,15):
    def box():
        return [(lo,randomizer.choice((0,lo+1,lo+2)))
                for lo in (randomizer.randrange(5,12) for _ in range(5*n))]
    targets=[box() for _ in range(11)]
    targets+=targets[:2] # Multiplicities and order must survive native packing.
    sources=[box() for _ in range(7)]+targets[:1];sources+=sources[:1]
    tables=host.bound_tables(targets,sources)
    for query in [box() for _ in range(12)]+[[(0,0)]*(5*n),[(5,6)]*(5*n),
                targets[0],sources[0],[(5,5)]+[(0,0)]*(5*n-1)]:
        empty=any(bound.p.empty(r) for r in query)
        contained=set() if empty else {i for i,r in enumerate(targets) if bound.subset(query,r)}
        possible=() if empty else tuple(i for i,r in enumerate(targets) if not bound.disjoint(query,r))
        forced=0 if empty else sum(bound.subset(query,r) for r in sources)
        assert host.classify(tables,query)==(empty,contained,possible,forced)
        classifications+=1

payload=[1,2,3]
source=structure.source_tuple([payload,[(0,(1,2))]])
cases=[(6,[source]*64),(7,[2**100,True,False,[],(0,0)]),
       (8,structure.source_tuple([list(range(30000)),[]]))]
deep=0
for _ in range(20000):deep=(1,deep)
cases.append(deep)
for case in cases:
    assert b''.join(archive.chunks(case))==b''.join(archive.chunks(case,native=False))
before=b''.join(archive.chunks(cases[0]));payload.append(4)
assert b''.join(archive.chunks(cases[0]))!=before
assert b''.join(archive.chunks(cases[0]))==b''.join(archive.chunks(cases[0],native=False))
for value in (-1,(-1,0),[object()],(1,2,3)):
    for native in (False,True):
        try:list(archive.chunks(value,native=native))
        except ValueError:pass
        else:raise AssertionError(('invalid archive value accepted',native,value))
print(f'Native preparation: {compared} original/reflected structures, {classifications} interval classifications, '
      'exact archive bytes, deep terms and malformed inputs passed.')
