#!/usr/bin/env python3
"""Pinned reference coverage census. Parsing is not kernel proof evidence."""
import argparse
from collections import Counter
import hashlib
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
spec = importlib.util.spec_from_file_location('typed_presentation', HERE/'typed-presentation-input.py')
typed = importlib.util.module_from_spec(spec)
spec.loader.exec_module(typed)


def census(path, expected_hash=None):
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    if expected_hash is not None and digest != expected_hash:
        raise ValueError(f'reference hash mismatch: {path}')
    root = typed.read_reference(path)
    rows = list(typed.walk(root))
    counts = Counter(row['kind'] for row in rows)
    depths = []
    def visit(row, depth):
        depths.append(depth)
        if row['kind'] == 'split':
            visit(row['left'], depth+1)
            visit(row['right'], depth+1)
    visit(root, 0)
    # Line references identify the scoped base proof, never a string alias.
    similar = [dict(line=r['line'], label=r['label'],
                    target_line=r['labels'][r['label']]['line'],
                    mirror=r['mirror'], shift=r['shift'])
               for r in rows if r['kind'] == 'similar']
    return dict(file=path.name, sha256=digest, degree=len(root['part']),
                commands=len(rows), kinds=dict(sorted(counts.items())),
                fan_splits=sum(r['kind']=='split' and r['spec'][1]>=2 for r in rows),
                base_fallbacks=sum(r['kind']=='split' and r['fallback'] for r in rows),
                maximum_depth=max(depths),
                local_bounds=sum(len(r['rows']) for r in rows if r['kind']=='hubcap'),
                similar_dependencies=similar)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--reference', type=Path, default=ROOT/'build/four-color/reference')
    p.add_argument('--output', type=Path)
    a = p.parse_args()
    manifest = {name:digest for digest,name in
                (line.split() for line in (HERE.parent/'data/reference.sha256').read_text().splitlines())}
    rows = [census(a.reference/f'present{n}.v', manifest[f'present{n}.v']) for n in range(5,12)]
    result = dict(scope='Untrusted syntax/typed-state coverage; no kernel proof claimed',
                  revision=(HERE.parent/'data/reference.revision').read_text().strip(),
                  presentations=rows,
                  totals=dict(commands=sum(r['commands'] for r in rows),
                              kinds=dict(sum((Counter(r['kinds']) for r in rows),Counter())),
                              local_bounds=sum(r['local_bounds'] for r in rows)))
    if a.output:
        a.output.parent.mkdir(parents=True,exist_ok=True)
        a.output.write_text(json.dumps(result,indent=2)+'\n')
    for r in rows:
        print(f"degree {r['degree']}: {r['commands']} commands, {r['kinds']}, {r['local_bounds']} bounds")
    print(json.dumps(result['totals'],sort_keys=True))

if __name__ == '__main__':
    main()
