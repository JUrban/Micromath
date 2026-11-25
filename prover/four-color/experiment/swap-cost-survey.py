#!/usr/bin/env python3
"""Reproduce cf219's layered closure from the reference configuration program.

Only the cost table and small reports survive; raw trace sets are temporary.
The default starts from initial sets only, without loading any closure ranks.
It counts one whole matching-family recoloring as one step.
"""
import argparse
import csv
import hashlib
import importlib.util
import json
from pathlib import Path
import resource
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BASE = ROOT / 'build/four-color'


def load(name):
    spec = importlib.util.spec_from_file_location(name, HERE / (name + '.py'))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def memory_limit(memory_mib):
    cap = memory_mib * 1024 * 1024
    resource.setrlimit(resource.RLIMIT_AS, (cap, cap))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--configuration', default='cf219')
    parser.add_argument('--catalog', type=Path, default=BASE / 'reference/configurations.v')
    parser.add_argument('--output', type=Path)
    parser.add_argument('--algorithm', choices=('layered', 'segments', 'segments-single', 'ranked'), default='layered')
    parser.add_argument('--cost', choices=('family', 'components'), default='family')
    parser.add_argument('--seconds', type=float, default=120)
    parser.add_argument('--memory-mib', type=int, default=1536)
    args = parser.parse_args()
    if args.memory_mib<=0 or args.seconds<=0:
        parser.error('memory and time limits must be positive')
    def limits():memory_limit(args.memory_mib)
    if args.algorithm != 'ranked' and args.cost != 'family':
        parser.error('layered unit-cost search requires --cost family')
    if args.output is None:
        args.output = BASE / (args.configuration + {'layered': '-layered-cost', 'segments': '-segments-first', 'segments-single': '-segments-single', 'ranked': '-swap-cost'}[args.algorithm])
    inputs = load('bulk-input')
    catalog = inputs.read_catalog(args.catalog)
    selected = [(p, ix) for name, p, ix in catalog if name == args.configuration]
    if len(selected) != 1:
        parser.error('configuration not found uniquely in reference catalog')
    program, indices = selected[0]
    contraction = inputs.contraction(program, indices)
    line = args.configuration + ' ' + ' '.join(program) + ' | ' + ' '.join(contraction) + '\n'
    args.output.mkdir(parents=True, exist_ok=False)
    started = time.monotonic()
    n = 2 + program.count('Y')
    convert = load('enumerated-diagram').canonical_vertices
    with tempfile.TemporaryDirectory(prefix='cost-survey-', dir=BASE) as temp:
        directory = Path(temp)
        prefix = directory / 'bulk'
        depth_file = directory / 'depths'
        bulk_args = [BASE / 'bulk', '--audit', '--limit', '16000000', '--dump', prefix]
        bulk_args += ['--initial'] if args.algorithm != 'ranked' else ['--depths', depth_file]
        result = subprocess.run(bulk_args,
                                input=line, text=True, capture_output=True, check=True,
                                timeout=args.seconds, preexec_fn=limits)
        bulk_seconds = time.monotonic() - started
        (args.output / 'bulk.csv').write_text(result.stdout)
        ranks = {}
        if args.algorithm != 'ranked':
            with prefix.with_suffix('.initial').open() as stream:
                for code in stream:
                    ranks[''.join(map(str, convert(int(code), n)))] = 0
        else:
            with depth_file.open() as stream:
                for entry in stream:
                    depth, code = map(int, entry.split())
                    word = ''.join(map(str, convert(code, n)))
                    if word in ranks and ranks[word] != depth:
                        raise ValueError('palette variants have inconsistent ranks')
                    ranks[word] = depth
        targets = {''.join(map(str, convert(int(code), n)))
                   for code in prefix.with_suffix('.contract').read_text().split()}
        if args.algorithm == 'ranked' and not targets <= ranks.keys():
            raise ValueError('bulk calculation left unresolved targets')
        rank_file = directory / 'ranks'
        target_file = directory / 'targets'
        rank_file.write_text(''.join((word if args.algorithm != 'ranked' else f'{depth} {word}') + '\n'
                                    for word, depth in sorted(ranks.items())))
        target_file.write_text(''.join(word + '\n' for word in sorted(targets)))
        with (args.output / 'cost.log').open('w') as log:
            command = ([BASE / 'swap-cost', {'segments': '--segments', 'segments-single': '--segments-single', 'layered': '--layers'}[args.algorithm], rank_file, target_file,
                        args.output / 'cost', str(args.seconds)] if args.algorithm != 'ranked' else
                       [BASE / 'swap-cost', rank_file, target_file,
                        args.output / 'cost', str(args.seconds), '100', args.cost])
            subprocess.run(command,
                           stdout=log, stderr=log, check=True, timeout=args.seconds + 5,
                           preexec_fn=limits)
        report = json.loads((args.output / 'cost.json').read_text())
        with (args.output / 'cost.tsv').open() as stream:
            rows = list(csv.DictReader(stream, delimiter='\t'))
        if args.algorithm == 'ranked' and args.cost == 'family' and report['stable']:
            assert all(row['rank'] == row['guaranteed_swaps'] for row in rows), 'unit costs disagree with breadth-first closure ranks'
        with (args.output / 'targets.tsv').open('w') as stream:
            writer = csv.DictWriter(stream, fieldnames=['boundary', 'rank', 'guaranteed_swaps'] + (['segments', 'direction', 'maximum_segments'] if args.algorithm in ('segments', 'segments-single') else []), delimiter='\t')
            writer.writeheader()
            writer.writerows({key: row[key] for key in writer.fieldnames}
                             for row in rows if row['target'] == '1')
        report.update(configuration=args.configuration,memory_mib=args.memory_mib,
                      input_mode='direct_extension_seeds_only' if args.algorithm != 'ranked' else 'bulk_closure_ranks',
                      catalog_sha256=hashlib.sha256(args.catalog.read_bytes()).hexdigest(),
                      program=line.strip(), bulk_seconds=bulk_seconds,
                      total_seconds=time.monotonic() - started,
                      table_sha256=hashlib.sha256((args.output / 'cost.tsv').read_bytes()).hexdigest())
        (args.output / 'cost.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
