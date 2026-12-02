"""Source-only index: registration coverage, locations, scope and dependencies."""
from pathlib import Path
import json
import runpy
import subprocess
import tempfile

root=Path(__file__).resolve().parents[1]
api=runpy.run_path(str(root/'tools/proof-search.py'))
make_index,search=api['make_index'],api['search']
entries,sources=make_index(root)
topology=[e for e in entries if e['kind']=='theorem' and e['family']=='topology']
assert len(topology)==1276 and len({e['name'] for e in topology})==1276
assert all(e['statements'] for e in topology)
assert len([e for e in topology if e['bindings']])==1273
assert {e['name'] for e in topology if not e['bindings']}=={
    'polygon-crossing-obstruction', 'arc-grid-enclosure', 'arc-point-accessible',
}
assert all(p['path'].startswith('prover/') for e in topology for p in e['proofs'])
minimum=search(entries,[],exact='finite-sequence-minimum',kind='theorem')[0]
assert minimum['statements'][0]['path']=='definitions/jordan/sequences.c'
assert minimum['proofs'][0]['path']=='prover/topology/sequence-order.c'
assert {d['name'] for d in minimum['proofs'][0]['prerequisites']} >= {'finite-real-minimum','finite-image','natural-cardinality'}
assert search(entries,['height','nonconstant'],kind='theorem')[0]['name']=='grid-polygon-height-nonconstant'
assert search(entries,[],kind='theorem',family='topology',uses='finite-real-minimum')
helper=search(entries,[],exact='topology_finite_label_value')[0]
assert helper['visibility']=='internal' and helper['declarations'][0]['path']=='prover/topology/internal.h'
assert search(entries,[],exact='fun_graph_value')[0]['visibility']=='public'
assert search(entries,[],exact='finite_sequence_minimum',kind='helper')[0]['visibility']=='local'
assert search(entries,[],exact='require_grid_polygon',kind='definition')[0]['visibility']=='public'
assert search(entries,[],exact='real-le-transitive',kind='theorem')[0]['statements']
for name,callback in [('color-xor-cancel','four_color_xor_cancel'),
                      ('color-xor-bits','four_color_xor_bits')]:
    law=search(entries,[],exact=name,kind='theorem',family='four-color-finitary')[0]
    assert [p['name'] for p in law['proofs']]==[callback],law
    assert law['proofs'][0]['path']=='prover/four-color/color-bits.c'
for e in entries:
    for loc in e.get('statements',[])+e.get('proofs',[])+e.get('declarations',[])+([e['location']] if 'location' in e else []):
        assert loc['path'] in sources and 1 <= loc['line'] <= len(sources[loc['path']]['source'].splitlines()),loc

# No preprocessor execution. Comments/string contents cannot masquerade as C
# functions or registrations. Same-named builders are never proof callbacks.
with tempfile.TemporaryDirectory(prefix='proof-search-') as temp:
    fixture=Path(temp)
    for d in ['definitions/jordan','prover/topology']:(fixture/d).mkdir(parents=True)
    (fixture/'definitions/jordan/statements.c').write_text('''
/* JORDAN_LAW("fake", "comment", ghost); */
static Symbol sample(DefinitionState *s) { return 0; }
JORDAN_BINDER_LAW("sample-law", "A \\"quoted\\" description", 2, 2, sample);
''')
    (fixture/'prover/topology/theorems.c').write_text('''
#include "more.inc"
#define MACRO(name) \\
Theorem name(void) { return 0; }
/* static Theorem fake(void) { return 0; } */
static Theorem sample(void) {
  const char *text="void imaginary(void) { }";
  const char *deps[]={"first", "second"};
  for(int i=0;i<2;++i)require_topology_theorem(s,jordan_challenge(deps[i]));
  return helper();
}
static Theorem (*derivation(const char *name))(void) {
  if(!strcmp(name,"sample-law"))return sample;
  return NULL;
}
Theorem helper(void) { return 0; }
''')
    (fixture/'prover/topology/more.inc').write_text('PROFILE_STATIC_PROOF(profiled, (Symbol x), (x)) { return x; }\n')
    (fixture/'prover/topology/internal.h').write_text('Theorem helper(void);\n')
    tiny,_=make_index(fixture)
    assert not {e['name'] for e in tiny} & {'fake','imaginary','name','ghost'}
    law=search(tiny,[],kind='theorem',exact='sample-law')[0]
    assert law['description']=='A "quoted" description'
    assert len(law['proofs'])==1 and law['proofs'][0]['path']=='prover/topology/theorems.c'
    assert [d['name'] for d in law['proofs'][0]['prerequisites']]==['first','second']
    assert search(tiny,[],exact='profiled')[0]['visibility']=='local'
    assert search(tiny,[],exact='helper')[0]['visibility']=='internal'
    # There is no cached index to go stale.
    with (fixture/'prover/topology/more.inc').open('a') as f:f.write('Theorem added(void) { return 0; }\n')
    assert search(make_index(fixture)[0],[],exact='added')
    with (fixture/'prover/topology/more.inc').open('a') as f:f.write('Theorem unfinished(void) {\n')
    incomplete,sources_incomplete=make_index(fixture)
    assert search(incomplete,[],exact='added') and not search(incomplete,[],exact='unfinished')
    assert sources_incomplete['prover/topology/more.inc']['warnings']


for args in [('--show','topology_finite_label_value'),('--kind','theorem','--family','topology','minimum','--json'),('--limit','-1')]:
    p=subprocess.run(['python3','tools/proof-search.py',*args],cwd=root,capture_output=True,text=True)
    if args==('--limit','-1'):assert p.returncode!=0 and 'nonnegative' in p.stderr
    elif '--json' in args:assert p.returncode==0 and json.loads(p.stdout)['matches']>=3
    else:assert p.returncode==0 and 'finite-chains.c:' in p.stdout and 'internal.h:' in p.stdout
card=subprocess.run(['python3','tools/proof-search.py','--card','next-coordinate-interior-overlap',
                     '--kind','theorem'],cwd=root,capture_output=True,text=True)
assert card.returncode==0,(card.stdout,card.stderr)
assert 'statement/layout source:' in card.stdout and 'application: prover/' in card.stdout
assert 'next-coordinate-overlap' in card.stdout and len(card.stdout)<4000
assert 'not transitive' in card.stdout and 'no prover is invoked' in card.stdout
print('Proof search: source registrations, helper scopes, callbacks, dependencies, excerpts, cards and fresh edits passed')
