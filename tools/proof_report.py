"""Compact views of proof-dev evidence and explicitly supplied token counters."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import sys


def report_path(value):
    path = Path(value)
    return path / 'report.json' if path.is_dir() else path


def failure_excerpt(directory, report, limit=4000):
    """Bound bytes read as well as output; compiler lines can be very long."""
    if not report.get('commands'):
        return ''
    command = report['commands'][-1]
    name = command.get('log')
    if not name or Path(name).name != name:
        return ''
    path = Path(directory) / name
    if not path.exists():
        zipped = path.with_name(path.name + '.gz')
        if not zipped.exists():
            return ''
        tail = b''
        with gzip.open(zipped, 'rb') as stream:
            for block in iter(lambda: stream.read(65536), b''):
                tail = (tail + block)[-limit:]
        return f'Last command log: {zipped}\n' + '\n'.join(tail.decode('utf-8', errors='replace').splitlines()[-12:])
    with path.open('rb') as stream:
        stream.seek(max(0, path.stat().st_size - limit))
        tail = stream.read(limit).decode('utf-8', errors='replace')
    return f'Last command log: {path}\n' + '\n'.join(tail.splitlines()[-12:])


def cost_detail(row, limit=5):
    """Named builders own disjoint calls; never sum overlapping inclusive costs."""
    costs = row.get('named_costs', {})
    if 'lemmas' not in costs:
        return '    Named cost details unavailable (not profiled or retired).'
    builders = sorted((r for r in costs['lemmas'] if r['own']),
                      key=lambda r: (-r['own'], r['key']))
    lines = ['    Largest named builders (own generated calls; not exported costs):']
    for r in builders[:limit]:
        label = 'target' if r['target'] else 'prerequisite'
        lines.append(f"      {r['own']:,} [{label}] {r['key']}")
    if len(builders) > limit:
        lines.append(f'      {len(builders)-limit} smaller builders omitted')
    lines.append(f"    Generation: {row.get('wall_seconds', 0):.3f}s wall / "
                 f"{row.get('cpu_seconds', 0):.3f}s CPU")
    return '\n'.join(lines)


def summarize(report, limit=10, costs=0):
    lines = [f"{report.get('family', '?')}: {report['status']}"]
    results = report.get('results', [])
    prepared=[r['proof'] for r in report.get('preparations',[])]
    if prepared:
        lines.append(f'Explicit prerequisite proofs ({len(prepared)}, separate certificates): '+ ' / '.join(
            f"{sum(r[k] for r in prepared):,} {k}" for k in ('exported','generated','bytes')))
    for result in results[:limit]:
        for mode in ('continuation', 'fresh', 'reuse'):
            if mode not in result:
                continue
            row = result[mode]
            checked = 'checked' if row.get('independently_checked') else 'NOT checked'
            lines.append(f"  {result['challenge']} [{mode}, {checked}]: "
                         f"{row['exported']:,} exported / {row['generated']:,} generated; {row['bytes']:,} bytes")
            if 'named_costs' in row:
                named = row['named_costs']
                lines.append('    generated: ' + ' / '.join(
                    f'{named[key]:,} {label}' for key, label in (
                        ('preparation', 'prerequisite'), ('target', 'target'), ('outside', 'outside'))))
            if costs:
                lines.append(cost_detail(row, costs))
    if len(results) > limit:
        lines.append(f'  {len(results)-limit} more challenges; increase --limit to see them')
    # Fresh/reuse runs are checks, not additional mathematical development.
    rows = [r['continuation'] for r in results if 'continuation' in r]
    if rows:
        lines.append('Continuation totals: ' + ' / '.join(
            f"{sum(r[k] for r in rows):,} {k}" for k in ('exported', 'generated', 'bytes')))
    if report.get('final_state'):
        path = Path(report['final_state'])
        lines.append('Final state: ' + str(path) + ('' if path.exists() else ' (retired or moved)'))
    if report.get('retention', {}).get('details_pruned'):
        lines.append('Historical summary: detailed profiles/logs retired; counters and hashes retained.')
    if report.get('error'):
        lines.append('Error: ' + report['error'][:2000])
    return '\n'.join(lines)


def main(argv=None, *, tokens=False):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('report', help='report.json or its directory')
    if tokens:
        p.add_argument('--scope', required=True, help='local goal/run identifier shared by BOTH counters')
        p.add_argument('--source', required=True, help='counter source, e.g. goal tool or app-server telemetry')
        p.add_argument('--start', type=int, required=True, help='cumulative total before the milestone')
        p.add_argument('--end', type=int, required=True, help='cumulative total after the milestone')
    else:
        p.add_argument('--limit', type=int, default=10, help='maximum challenges shown (default 10)')
        p.add_argument('--costs', type=int, default=0, metavar='N',
                       help='show N largest named builders by own generated calls')
    a = p.parse_args(argv)
    path = report_path(a.report)
    try:
        data = path.read_bytes()
        report = json.loads(data)
        token_file = path.with_name('tokens.json')
        report_hash = hashlib.sha256(data).hexdigest()
        if tokens:
            if not a.scope.strip() or not a.source.strip() or not 0 <= a.start <= a.end:
                p.error('supply a nonempty scope/source and 0 <= start <= end from the same counter')
            if report['status'] not in ('passed', 'failed'):
                p.error('attach counters only after the run finishes')
            record = dict(schema=1, scope=a.scope, source=a.source, start=a.start,
                          end=a.end, used=a.end-a.start, report_sha256=report_hash)
            with token_file.open('x') as stream:
                json.dump(record, stream, indent=2)
                stream.write('\n')
            print(f'Recorded {record["used"]:,} externally measured tokens: {token_file}')
        else:
            if a.limit < 1 or a.costs < 0:
                p.error('--limit must be positive and --costs nonnegative')
            print(summarize(report, a.limit, a.costs))
            if report['status'] == 'failed':
                print(failure_excerpt(path.parent, report))
                if report.get('retry'):
                    import shlex
                    print('Retry this proof: '+shlex.join(['python3','tools/proof-dev.py','retry',str(path.parent)]))
            if token_file.exists():
                usage = json.loads(token_file.read_text())
                if usage['report_sha256'] != report_hash:
                    print('Token record belongs to a different report revision; not attributed.')
                else:
                    print(f"Tokens: {usage['used']:,}; scope={usage['scope']}; source={usage['source']}")
            else:
                print('Tokens: unmeasured (no external counter record)')
            print(f'Report: {path}')
    except (OSError, ValueError, KeyError) as error:
        p.error(str(error))
    return 0
