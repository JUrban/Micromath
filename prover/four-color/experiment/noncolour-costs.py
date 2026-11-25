#!/usr/bin/env python3
"""Aggregate complete non-colouring surveys; reject holes and duplicate cases.

This accounts for separate checked recordings, not a deduplicated final proof.
"""
import argparse
import csv
from collections import Counter
import importlib.util
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('replay', HERE / 'presentation-replay.py')
replay = importlib.util.module_from_spec(spec)
spec.loader.exec_module(replay)


def load(path):
    return json.loads(path.read_text())


def costs(rows, structural=False):
    def usage(row, label):
        if structural:
            r = next(x for x in row['commands'] if x['label'] == label)
            if r['exit']:raise ValueError('unsuccessful recorded command')
            return r['cpu_seconds'], r['child_peak_rss_kib']
        r = row[label]
        if r['exit']:raise ValueError('unsuccessful recorded command')
        return r['cpu_seconds'], r['peak_rss_kib']
    labels = ['generate', 'check', 'independent'] if structural else ['resources', 'kernel_check', 'independent_check']
    return dict(generated=sum(r['generated'] for r in rows),
                exported=sum(r['exported'] for r in rows),
                certificate_bytes=sum(r['proof_bytes' if structural else 'certificate_bytes'] for r in rows),
                generation_cpu_seconds=sum(usage(r, labels[0])[0] for r in rows),
                kernel_check_cpu_seconds=sum(usage(r, labels[1])[0] for r in rows),
                independent_check_cpu_seconds=sum(usage(r, labels[2])[0] for r in rows),
                peak_rss_kib=max(usage(r, labels[0])[1] for r in rows),
                maximum_slots=max(r.get('slots', 0) for r in rows),
                recordings=len(rows))


def coverage(actual, expected):
    if len(actual) != len(set(actual)):
        raise ValueError('duplicate cases in aggregate')
    if set(actual) != set(expected):
        raise ValueError(f'incomplete coverage: missing {len(set(expected)-set(actual))}, extra {len(set(actual)-set(expected))}')


def native_profile(paths, generated):
    """Exclusive counters partition calls; inclusive counters must not be added."""
    if not all(p.exists() for p in paths):
        return None
    own, misses = Counter(), Counter()
    for path in paths:
        with path.open() as stream:
            for row in csv.DictReader(stream, delimiter='\t'):
                own[row['operation']] += int(row['own_calls'])
                misses[row['operation']] += int(row['misses'])
    outside = generated - sum(own.values())
    if outside < 0:
        raise ValueError('native profile exceeds generated calls')
    return dict(recordings=len(paths), outside=outside,
                operations=[dict(operation=k, calls=v, misses=misses[k])
                            for k, v in own.most_common()])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ['structures', 'quizzes', 'reducible']:
        p.add_argument('--'+arg, type=Path, required=True)
    p.add_argument('--hubcaps', type=Path, nargs='+', required=True)
    p.add_argument('--recovered', type=Path, nargs='*', default=[], help='Separately rechecked Hubcap singletons')
    p.add_argument('--output', type=Path, required=True)
    a = p.parse_args()
    typed = replay.module('typed-presentation-input')
    reference = replay.BASE / 'reference/present7.v'
    catalog = replay.BASE / 'reference/configurations.v'
    nodes = list(typed.walk(typed.read_reference(reference)))
    quiz = replay.module('quiz-input')
    names = [r[0] for r in quiz.s.source.inputs.read_catalog(catalog)]
    result = dict(scope=__doc__, caveat='Fixed global mathematics remains admitted. Presentation composition, other degree cases and global unavoidability are not measured. Rows overlap; no deduplicated total claimed.',
                  reference_sha256=replay.runner.digest(reference), catalog_sha256=replay.runner.digest(catalog), workloads={})
    s = load(a.structures/'summary.json')
    if s['catalog_sha256']!=result['catalog_sha256']:raise ValueError('structure catalog mismatch')
    coverage([r['name'] for r in s['reports']], names)
    result['workloads']['structure_encoding'] = dict(cases=len(names), **costs(s['reports'], True))
    result['structure_profile'] = native_profile(
        [a.structures/r['name']/'certificate.native-costs.tsv' for r in s['reports']],
        result['workloads']['structure_encoding']['generated'])
    q = load(a.quizzes/'summary.json')
    if any(r['source_sha256']!=result['catalog_sha256'] for r in q['reports']):raise ValueError('quiz catalog mismatch')
    coverage([r['search'][0]['name'] for r in q['reports']], names)
    result['workloads']['source_quizzes'] = dict(cases=len(names), **costs(q['reports']))
    for key, dirs, field, kind in [('reducible', [a.reducible], 'batches', 'match'),
                                   ('hubcaps', a.hubcaps, 'reports', 'hubcap')]:
        rows, lines = [], []
        for directory in dirs:
            s = load(directory/'summary.json')
            for field_name in ('catalog_sha256','reference_sha256'):
                if s[field_name]!=result[field_name]:raise ValueError('reference mismatch: '+str(directory))
            for b in s[field]:
                lines.extend(b['lines'])
                r = load(directory/b['directory']/'summary.json')
                # Only reports completed after both independent replays count.
                if r['kernel_check']['exit'] or r['independent_check']['exit']:
                    raise ValueError('failed checker')
                rows.append(r)
        if kind=='hubcap':
            for directory in a.recovered:
                r=load(directory/'summary.json')
                if r['kernel_check']['exit'] or r['independent_check']['exit']:raise ValueError('failed recovery checker')
                line=r['reference_subtree']
                if isinstance(line,str):
                    match=re.fullmatch(r'present7:(\d+)',line)
                    if match:line=int(match.group(1))
                if not isinstance(line,int):raise ValueError('recovery must be a single reference terminal')
                lines.append(line);rows.append(r)
        coverage(lines, [n['line'] for n in nodes if n['kind'] == kind])
        result['workloads'][key] = dict(cases=len(lines), **costs(rows))
    a.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
