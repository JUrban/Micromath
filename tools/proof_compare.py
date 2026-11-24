"""Compare proof-dev reports, keeping incompatible starting points explicit."""
import argparse
import json
from pathlib import Path


def read_report(path):
    path = Path(path)
    if path.is_dir():
        path /= 'report.json'
    with path.open() as f:
        report = json.load(f)
    if report.get('schema') not in (1, 2) or not isinstance(report.get('results'), list):
        raise ValueError(f'unsupported proof report: {path}')
    return report


def delta(before, after):
    return {'before': before, 'after': after, 'delta': after-before,
            'percent': 100*(after-before)/before if before else None}


def compare(before, after):
    def runs(report):
        return {(r['challenge'], mode): r[mode] for r in report['results']
                for mode in ('continuation', 'fresh', 'reuse') if mode in r}
    left, right = runs(before), runs(after)
    comparisons = []
    for name, mode in sorted(left.keys() & right.keys()):
        a, b = left[name, mode], right[name, mode]
        warnings = []
        if before.get('status') != 'passed' or after.get('status') != 'passed':
            warnings.append('at least one report did not pass all requested checks')
        if not a.get('independently_checked') or not b.get('independently_checked'):
            warnings.append('independent checking is not recorded for both runs')
        if before.get('family') != after.get('family'):
            warnings.append('different proof families')
        if not a.get('input_sha256') or a.get('input_sha256') != b.get('input_sha256'):
            warnings.append('different or unknown input dumps; prerequisite availability may differ')
        if before.get('proof_options') is None or after.get('proof_options') is None:
            warnings.append('proof options are not fully recorded in an older report')
        elif before['proof_options'] != after['proof_options']:
            warnings.append('different proof options')
        timing_warnings = []
        config_a, config_b = before.get('compile_configuration'), after.get('compile_configuration')
        if not config_a or not config_b:
            timing_warnings.append('compiler flags unknown (--no-build or older report)')
        elif config_a != config_b:
            timing_warnings.append('different compiler configurations')
        if before.get('proof_options', {}).get('profile', 'profile' in a) != after.get('proof_options', {}).get('profile', 'profile' in b):
            timing_warnings.append('profiling differs')
        metrics = {k: delta(a[k], b[k]) for k in ('exported', 'generated', 'bytes')}
        def timing(report, result):
            # Read schema-1 timings from command records too.
            command = next((c for c in report.get('commands', []) if c.get('log') == result.get('log')), {})
            return {k: result.get(k, command.get(k)) for k in ('wall_seconds', 'cpu_seconds')}
        ta, tb = timing(before, a), timing(after, b)
        for k in ta:
            if ta[k] is not None and tb[k] is not None:
                metrics[k] = delta(ta[k], tb[k])
        phases = []
        if 'profile' in a and 'profile' in b:
            pa = {r['name']: r for r in a['profile']}
            pb = {r['name']: r for r in b['profile']}
            for label in pa.keys() | pb.keys():
                values = {k: delta(pa.get(label, {}).get(k, 0), pb.get(label, {}).get(k, 0))
                          for k in ('calls', 'inclusive', 'exclusive')}
                if any(v['delta'] for v in values.values()):
                    phases.append(dict(name=label, **values))
            phases.sort(key=lambda r: (-abs(r['exclusive']['delta']), r['name']))
        costs, lemmas = {}, []
        if 'named_costs' in a and 'named_costs' in b:
            costs = {k: delta(a['named_costs'][k], b['named_costs'][k])
                     for k in ('preparation', 'target', 'outside')}
            have_details = 'lemmas' in a['named_costs'] and 'lemmas' in b['named_costs']
            la = {r['key']: r for r in a['named_costs'].get('lemmas', [])} if have_details else {}
            lb = {r['key']: r for r in b['named_costs'].get('lemmas', [])} if have_details else {}
            for key in la.keys() | lb.keys():
                values = {k: delta(la.get(key, {}).get(k, 0), lb.get(key, {}).get(k, 0))
                          for k in ('built', 'loaded', 'reused', 'inclusive', 'own')}
                if any(v['delta'] for v in values.values()):
                    lemmas.append(dict(key=key, **values))
            lemmas.sort(key=lambda r: (-abs(r['own']['delta']), r['key']))
        comparisons.append(dict(challenge=name, mode=mode, comparable=not warnings,
            warnings=warnings, timing_warnings=timing_warnings, metrics=metrics,
            profile=phases, named_costs=costs, lemmas=lemmas,
            details_pruned=any(r.get('retention', {}).get('details_pruned', False) for r in (before, after))))
    return dict(comparisons=comparisons,
        only_before=[dict(challenge=n, mode=m) for n,m in sorted(left.keys()-right.keys())],
        only_after=[dict(challenge=n, mode=m) for n,m in sorted(right.keys()-left.keys())],
        binaries_changed=before.get('binaries') != after.get('binaries'))


def number(value):
    return str(value) if isinstance(value, int) else f'{value:.4f}'


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('before', type=Path, help='report.json or its directory')
    p.add_argument('after', type=Path, help='report.json or its directory')
    p.add_argument('--json', action='store_true')
    p.add_argument('--limit', type=int, default=10, help='changed profile phases per run (0: all)')
    a = p.parse_args(argv)
    if a.limit < 0:
        p.error('limit must be nonnegative')
    try:
        result = compare(read_report(a.before), read_report(a.after))
    except (OSError, ValueError, KeyError, TypeError) as error:
        p.error(str(error))
    if a.json:
        print(json.dumps(result, indent=2))
        return 0
    for r in result['comparisons']:
        print(f"{r['challenge']} [{r['mode']}]: " + ('comparable' if r['comparable'] else 'CAUTION: unmatched conditions'))
        if r['details_pruned']:
            print('  Historical details retired; comparing retained aggregate measurements.')
        for warning in r['warnings']:
            print('  warning: ' + warning)
        for warning in r['timing_warnings']:
            print('  timing caution: ' + warning)
        for k, v in r['metrics'].items():
            percent = f" ({v['percent']:+.1f}%)" if v['percent'] is not None else ''
            sign = '+' if v['delta'] >= 0 else ''
            print(f"  {k}: {number(v['before'])} -> {number(v['after'])}; {sign}{number(v['delta'])}{percent}")
        for k, v in r['named_costs'].items():
            print(f"  named {k}: {v['before']} -> {v['after']}; {v['delta']:+d} generated calls")
        if r['lemmas']:
            print('  changed named lemmas: own delta / inclusive delta; built, loaded, reused deltas')
            for row in r['lemmas'][:a.limit or None]:
                counts = ', '.join(f"{row[k]['delta']:+d}" for k in ('built', 'loaded', 'reused'))
                print(f"    {row['own']['delta']:+d} / {row['inclusive']['delta']:+d}; {counts}  {row['key']}")
        if r['profile']:
            print('  changed phases: own delta / inclusive delta (inclusive counts overlap)')
            for row in r['profile'][:a.limit or None]:
                print(f"    {row['exclusive']['delta']:+d} / {row['inclusive']['delta']:+d}  {row['name']}")
    for side in ('only_before', 'only_after'):
        for r in result[side]:
            print(f"{side}: {r['challenge']} [{r['mode']}]")
    if not result['comparisons']:
        print('No matching challenge/mode pairs.')
    if result['binaries_changed']:
        print('Program hashes differ (expected when comparing implementations).')
    print('Times are individual measurements; CPU load and machine differences are not controlled.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
