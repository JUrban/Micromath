#!/usr/bin/env python3
"""Measure every catalog structure and encoding, with both checkers.

These certificates validate concrete witnesses against fixed admitted global
schemas. They exclude coloring, reducibility and presentation unavoidability.
Large artifacts are removed per graph, including after failures.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
spec = importlib.util.spec_from_file_location('structure', HERE / 'structure-input.py')
source = importlib.util.module_from_spec(spec)
spec.loader.exec_module(source)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--catalog', type=Path, default=ROOT / 'build/four-color/reference/configurations.v')
    parser.add_argument('--jobs', type=int, choices=range(1, 5), default=1, help='Bounded independent checker processes (1..4)')
    parser.add_argument('--keep-details', action='store_true', help='retain per-graph diagnostics (dumps and proofs are still deleted)')
    parser.add_argument('--binary', type=Path, default=ROOT / 'build/four-color/structure-certificate')
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    names = [row[0] for row in source.source.inputs.read_catalog(args.catalog)]
    start = time.monotonic()
    report = dict(scope=__doc__, catalog_sha256=hashlib.sha256(args.catalog.read_bytes()).hexdigest(),
                  selected=len(names), jobs=args.jobs, completed=0, generated=0, exported=0,
                  certificate_bytes=0, reports=[], failures=[])
    inventory = None

    def save():
        report['complete'] = report['completed'] == len(names)
        report['wall_seconds'] = time.monotonic() - start
        (out / 'summary.json').write_text(json.dumps(report, indent=2) + '\n')

    save()
    def check_case(item):
        index, name = item
        if index % 16 == 0 and int(subprocess.check_output(['du', '-s', ROOT], text=True).split()[0])*1024 > 4*1024**3:
            raise RuntimeError('prune workspace before next bounded graph')
        directory = out / name
        log_path = out / (name + '.log')
        try:
            with log_path.open('w') as log:
                result = subprocess.run(['python3', str(HERE / 'structure-replay.py'), name,
                    '--catalog', str(args.catalog), '--binary', str(args.binary.resolve()), '--indexed-orbits', '--with-encoding',
                    '--output', str(directory)], stdout=log, stderr=subprocess.STDOUT)
            if result.returncode:
                return None, None, dict(name=name, exit=result.returncode, reason=log_path.read_text()[-2000:])
            r = json.loads((directory / 'summary.json').read_text())
            schema = (directory / 'certificate.assumptions').read_bytes()
            if not args.keep_details:
                r.pop('direct_recipes', None)
                (directory / 'summary.json').write_text(json.dumps(r, indent=2) + '\n')
                log_path.unlink()
            return r, schema, None
        finally:
            for path in directory.glob('*'):
                if path.is_file() and (path.suffix in ('.umd', '.ump') or
                        (not args.keep_details and path.name != 'summary.json')):
                    path.unlink()

    # Each worker writes only its own case; inventory and totals are checked
    # by this thread in catalog order. Child replay keeps its resource limits.
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for r, schema, failure in pool.map(check_case, enumerate(names)):
            if failure:
                report['failures'].append(failure)
                save()
                continue
            if inventory is None:
                inventory = schema
            if inventory != schema:
                raise RuntimeError('input-dependent schema inventory')
            report['reports'].append(r)
            report['completed'] += 1
            for key in ('generated', 'exported'):
                report[key] += r[key]
            report['certificate_bytes'] += r['proof_bytes']
            save()
            if report['completed'] % 25 == 0:
                print(f'{report["completed"]}/{len(names)} graphs checked', flush=True)
    print(f'{report["completed"]}/{len(names)}: {report["exported"]:,} steps / '
          f'{report["certificate_bytes"]:,} bytes; {len(report["failures"])} failures', flush=True)
    if report['failures']:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
