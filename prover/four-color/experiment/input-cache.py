"""Reusable UNTRUSTED coloring witnesses; proofs are always regenerated.

Automatic reuse requires exact producer provenance. Explicit reuse from a prior
run allows a changed producer and later audit-only references, while preserving
recorded reference and input content hashes. This cache contains no .umd/.ump or
theorem facts and grants no logical authority.
"""
import hashlib
import json
import re
from pathlib import Path
import shutil
import tempfile

FILES=('witness','diagram','lrat','structure')
# These files were added for the M4.1 and M5 proof audits. The old producers
# did not read them when preparing any of the four cached input files.
AUDIT_REFERENCES = frozenset({
    'hypermap.v', 'walkup.v', 'jordan.v', 'geometry.v', 'patch.v', 'embed.v',
    'contract.v', 'birkhoff.v', 'snip.v', 'sew.v', 'revsnip.v',
})


def digest(path):
    h=hashlib.sha256()
    with Path(path).open('rb') as f:
        for b in iter(lambda:f.read(1024**2),b''):h.update(b)
    return h.hexdigest()
def key(provenance):
    p=json.loads(Path(provenance).read_text())
    return hashlib.sha256(json.dumps({k:p[k] for k in ('sources','binaries','reference')},sort_keys=True).encode()).hexdigest()
def reuse_manifest(run,provenance,names):
    """Select old UNTRUSTED inputs explicitly, never an old theorem or prefix."""
    run=Path(run)
    old=json.loads((run/'run-inventory.json').read_text())
    current=provenance if isinstance(provenance,dict) else json.loads(Path(provenance).read_text())
    previous_reference = old.get('reference')
    current_reference = current.get('reference')
    if not isinstance(previous_reference, dict) or not previous_reference or not isinstance(current_reference, dict):
        raise ValueError('reused input reference differs from current pinned reference: missing reference inventory')
    changed = {name for name, sha256 in previous_reference.items()
               if name not in current_reference or current_reference[name] != sha256}
    missing = current_reference.keys() - previous_reference.keys() - AUDIT_REFERENCES
    if changed or missing:
        names = ', '.join(sorted(changed | missing))
        raise ValueError('reused input reference differs from current pinned reference: ' + names)
    rows=json.loads((run/'prepared-inputs.json').read_text())
    if not isinstance(rows,list):raise ValueError('invalid prepared input manifest')
    fallback=key(run/'run-inventory.json');selected={}
    for row in rows:
        name=row['configuration']
        if not re.fullmatch(r'cf[0-9]{3}',name) or name in selected:
            raise ValueError('invalid or duplicate prepared configuration')
        identity=row.get('cache_identity',fallback)
        if identity is None:
            raise ValueError('prior run did not retain a prepared cache for '+name)
        if not isinstance(identity,str) or not re.fullmatch(r'[0-9a-f]{64}',identity):
            raise ValueError('invalid cache identity')
        selected[name]=dict(identity=identity,inputs=row['inputs'])
    missing=sorted(set(names)-selected.keys())
    if missing:raise ValueError('prior run lacks prepared inputs: '+', '.join(missing))
    return selected

def validate(root,identity,name,*,expected=None):
    entry=Path(root)/identity/name
    if not entry.exists():return None
    data=json.loads((entry/'entry.json').read_text())
    if data['configuration']!=name or data['identity']!=identity:raise ValueError('input cache identity mismatch')
    if expected is not None and any(data['inputs'][label]!=expected[label] for label in FILES):
        raise ValueError('input cache disagrees with prior run manifest: '+name)
    paths=[]
    for label in FILES:
        path=entry/label
        if path.stat().st_size!=data['inputs'][label]['bytes'] or digest(path)!=data['inputs'][label]['sha256']:
            raise ValueError('input cache content mismatch: '+str(path))
        paths.append(path)
    return paths,data

def load(root,identity,name,directory,*,expected=None):
    validated=validate(root,identity,name,expected=expected)
    if validated is None:return None
    sources,data=validated
    retained=[]
    for label,source in zip(FILES,sources):
        destination=directory/label
        shutil.copyfile(source,destination)
        retained.append(destination)
    return retained,data
def save(root,identity,name,paths,metadata):
    parent=Path(root)/identity;parent.mkdir(parents=True,exist_ok=True)
    entry=parent/name
    if entry.exists():raise FileExistsError(entry)
    with tempfile.TemporaryDirectory(prefix='partial-',dir=parent) as tmp:
        stage=Path(tmp)/'ready';stage.mkdir()
        info=dict(metadata,configuration=name,identity=identity,inputs={})
        for label,path in zip(FILES,paths):
            shutil.copyfile(path,stage/label)
            info['inputs'][label]=dict(bytes=path.stat().st_size,sha256=digest(path))
        (stage/'entry.json').write_text(json.dumps(info,indent=2)+'\n')
        stage.rename(entry)
