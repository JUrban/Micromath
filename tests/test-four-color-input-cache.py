"""Cross-version input reuse pins content/reference, never imports proof facts."""
import importlib.util
import json
from pathlib import Path
import tempfile

ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('cache',ROOT/'prover/four-color/experiment/input-cache.py')
cache=importlib.util.module_from_spec(spec);spec.loader.exec_module(cache)

def write(path,value):path.write_text(json.dumps(value))
def rejected(call,message):
    try:call()
    except (ValueError,FileNotFoundError) as error:assert message in str(error),error
    else:raise AssertionError('invalid cache accepted')

with tempfile.TemporaryDirectory(prefix='four-color-input-cache-') as tmp:
    root=Path(tmp);old=root/'old';old.mkdir();dest=root/'dest';dest.mkdir()
    provenance=dict(reference={'configurations.v':'pinned'},sources={'old':'source'},binaries={'old':'binary'})
    write(old/'run-inventory.json',provenance)
    identity=cache.key(old/'run-inventory.json')
    paths=[]
    for label in cache.FILES:
        path=root/label;path.write_text(label+'\n');paths.append(path)
    expected={label:dict(bytes=path.stat().st_size,sha256=cache.digest(path)) for label,path in zip(cache.FILES,paths)}
    row=dict(configuration='cf001',inputs=expected)
    write(old/'prepared-inputs.json',[row]) # Legacy manifest, no explicit identity.
    cache.save(root/'cache',identity,'cf001',paths,row)
    provenance['sources']={'new':'source'};provenance['binaries']={'new':'binary'}
    current=root/'current.json';write(current,provenance)
    assert cache.key(current)!=identity
    selected=cache.reuse_manifest(old,current,['cf001'])
    assert selected['cf001']['identity']==identity
    result=cache.load(root/'cache',identity,'cf001',dest,expected=selected['cf001']['inputs'])
    assert all(p.read_text()==label+'\n' for label,p in zip(cache.FILES,result[0]))
    audit_reference={**provenance['reference'], 'hypermap.v':'audit-pin', 'sew.v':'another-audit-pin'}
    assert cache.reuse_manifest(old,dict(reference=audit_reference),['cf001'])==selected
    rejected(lambda:cache.reuse_manifest(old,dict(reference={**audit_reference, 'present7.v':'new-pin'}),['cf001']),
             'present7.v')
    write(old/'run-inventory.json',dict(provenance,reference=audit_reference))
    rejected(lambda:cache.reuse_manifest(old,dict(reference={**audit_reference, 'sew.v':'changed'}),['cf001']),
             'sew.v')
    rejected(lambda:cache.reuse_manifest(old,dict(reference={'configurations.v':'pinned'}),['cf001']),
             'reference differs')
    # A reused run records the original identity even though its producer changed.
    write(old/'run-inventory.json',provenance)
    write(old/'prepared-inputs.json',[dict(row,cache_identity=identity)])
    assert cache.reuse_manifest(old,current,['cf001'])['cf001']['identity']==identity
    rejected(lambda:cache.reuse_manifest(old,current,['cf002']),'lacks prepared inputs')
    write(old/'prepared-inputs.json',[row,row])
    rejected(lambda:cache.reuse_manifest(old,current,['cf001']),'duplicate')
    write(old/'prepared-inputs.json',[dict(row,cache_identity='../escape')])
    rejected(lambda:cache.reuse_manifest(old,current,['cf001']),'invalid cache identity')
    write(old/'prepared-inputs.json',[dict(row,cache_identity=None)])
    rejected(lambda:cache.reuse_manifest(old,current,['cf001']),'did not retain a prepared cache for cf001')
    write(old/'prepared-inputs.json',[dict(row,cache_identity=identity)])
    provenance['reference']={'configurations.v':'different'};write(current,provenance)
    rejected(lambda:cache.reuse_manifest(old,current,['cf001']),'configurations.v')
    wrong=dict(expected);wrong['witness']=dict(bytes=0,sha256='wrong')
    rejected(lambda:cache.load(root/'cache',identity,'cf001',dest,expected=wrong),'prior run manifest')
    (root/'cache'/identity/'cf001'/'lrat').write_text('corrupt')
    rejected(lambda:cache.load(root/'cache',identity,'cf001',dest,expected=expected),'content mismatch')
    assert cache.load(root/'cache',identity,'cf002',dest) is None
print('Input reuse: changed producers, legacy/chained manifests, reference and content checks passed.')
