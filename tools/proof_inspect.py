"""Read-only theorem workbench: source locations and recent checked/failed attempts.

No build, replay, cleanup, or implicit choice of an initial theory occurs here.
Reports describe historical runs; a source callback is not proof evidence.
"""
import argparse
import json
from pathlib import Path
import re
import runpy
import shlex

from proof_report import failure_excerpt, report_path, summarize
from proof_retention import DEFAULT_ROOT, read_runs

ROOT = Path(__file__).resolve().parents[1]


def select_modes(rows, mode):
    if mode == 'all':
        return rows
    return [dict(challenge=r['challenge'], **{mode: r[mode]})
            for r in rows if mode in r]


def lemma_detail(rows, key):
    """An exact metadata key selects accounting, never supplies proof evidence."""
    lines = [f'  Named helper: {key} (own generated calls, not exported cost)']
    for result in rows:
        for mode in ('continuation', 'fresh', 'reuse'):
            if mode not in result:
                continue
            costs = result[mode].get('named_costs', {})
            if 'lemmas' not in costs:
                lines.append(f'    {mode}: details unavailable (not profiled or retired)')
                continue
            entries = [r for r in costs['lemmas'] if r['key'] == key]
            if not entries:
                lines.append(f'    {mode}: no recorded call to this key')
            for r in entries:
                counters = ', '.join(f'{k}={r[k]}' for k in ('built', 'loaded', 'reused') if k in r)
                lines.append(f"    {mode}: {r['own']:,} own calls; {counters}")
    return '\n'.join(lines)


def attempts(runs, family, challenge):
    """Select this theorem, including checked preparations in other families' runs."""
    for _, directory, report in runs:
        rows = []
        if report['family'] == family:
            rows.extend(r for r in report['results'] if r['challenge'] == challenge)
        rows.extend({'challenge': challenge, 'continuation': r['proof']}
                    for r in report.get('preparations', [])
                    if r['family'] == family and r['challenge'] == challenge)
        retry = report.get('retry', {})
        failing = retry.get('family') == family and retry.get('challenge') == challenge
        requested = report['family'] == family and challenge in report.get('challenges', [])
        if rows or failing or requested:
            yield directory, report, rows, failing


def source_summary(family, challenge):
    api = runpy.run_path(str(ROOT / 'tools/proof-search.py'))
    entries, _ = api['make_index'](ROOT)
    matches = api['search'](entries, [], kind='theorem', family=family, exact=challenge)
    lines = ['Source index (not proof evidence):']
    if not matches:
        lines.append('  No matching theorem registration found.')
    for entry in matches:
        lines.append('  ' + entry['description'])
        for loc in entry['statements'] or [entry['registration']]:
            lines.append('  statement: ' + api['address'](loc))
        for proof in entry['proofs']:
            lines.append(f"  builder: {api['address'](proof)} ({proof['name']})")
        if not entry['proofs']:
            lines.append('  No builder found by source index.')
    return '\n'.join(lines)


def main(argv, families):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('family', choices=families)
    p.add_argument('challenge')
    p.add_argument('--root', type=Path, default=DEFAULT_ROOT, help='managed report directory')
    p.add_argument('--runs', type=int, default=3, help='recent attempts shown (default 3)')
    p.add_argument('--costs', type=int, default=5, help='largest own-call costs in newest completed result; 0 hides them')
    p.add_argument('--no-source', action='store_true', help='skip source indexing')
    p.add_argument('--report', type=Path, help='inspect only this report.json or run directory')
    p.add_argument('--mode', choices=['all', 'continuation', 'fresh', 'reuse'], default='all',
                   help='show only this proof mode (default all)')
    p.add_argument('--lemma', help='exact named helper key; show its own calls and build/load/reuse counts')
    a = p.parse_args(argv)
    if a.runs < 1 or a.costs < 0:
        p.error('--runs must be positive and --costs nonnegative')
    if not re.fullmatch(r'[a-z0-9][a-z0-9-]*', a.challenge):
        p.error('invalid challenge identifier')
    try:
        if not a.no_source:
            print(source_summary(a.family, a.challenge))
        if a.report:
            path = report_path(a.report)
            runs = [(0, path.parent, json.loads(path.read_text()))]
        else:
            runs = read_runs(a.root) if a.root.exists() else []
        found = False
        costs_shown = False
        for i, (directory, report, rows, failing) in enumerate(attempts(runs, a.family, a.challenge)):
            if i >= a.runs:
                break
            found = True
            print(f'\nHistorical run [{report["status"]}]: {directory}/report.json')
            flags = report.get('proof_options', {}).get('flags')
            options = 'unrecorded' if flags is None else ' '.join(flags) if flags else 'default caches/recipes'
            print('  Target options: ' + options +
                  '; ' + report.get('build', 'build configuration unrecorded'))
            preparation = report.get('preparations', [])
            if preparation:
                names = [r['family'] + ':' + r['challenge'] for r in preparation]
                print('  Checked preparation (default caches/recipes): ' +
                      ', '.join(names[:6]) + (f'; {len(names)-6} more' if len(names)>6 else ''))
            selected = select_modes(rows, a.mode)
            if selected:
                # A later failure in a batch must not erase already checked results.
                view = dict(family=a.family, status='recorded results for this theorem', results=selected)
                print(summarize(view, costs=0 if costs_shown or a.lemma else a.costs))
                if a.lemma:
                    print(lemma_detail(selected, a.lemma))
                costs_shown = True
            else:
                print('  No completed check recorded for this theorem' +
                      (f' in mode {a.mode}' if a.mode != 'all' else '') + ' in this run.')
            if i == 0 and report['status'] == 'failed':
                if failing or not rows:
                    print('  ' + report.get('error', 'Run failed.'))
                    print(failure_excerpt(directory, report))
                    if failing:
                        print('Retry (validates retained input): ' + shlex.join([
                            'python3', 'tools/proof-dev.py', 'retry', str(directory)]))
                else:
                    print('  Failure concerns another stage of the run; these results remain recorded.')
        if not found:
            print('\nNo matching recorded attempts. Absence of a report is not absence of a proof.')
        print('\nStatement/layout card: ' + shlex.join(['python3', 'tools/proof-search.py',
            '--card', a.challenge, '--kind', 'theorem', '--family', a.family]))
        print('Historical checks do not certify current sources. Rebuild and verify after changes.')
    except (OSError, ValueError, KeyError, TypeError) as error:
        p.error(str(error))
    return 0
