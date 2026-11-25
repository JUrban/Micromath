#!/usr/bin/env python3
"""Sequential cf219 Kempe optimization comparisons with both certificate checkers.

Uses the isolated admitted-lemma experiment, not the standard four-color theory.
Large proof artifacts and search witnesses are deleted after successful checks.
"""
import argparse
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BASE = ROOT / 'build/four-color'
spec = importlib.util.spec_from_file_location('flip_survey', HERE / 'flip-survey.py')
helper = importlib.util.module_from_spec(spec)
spec.loader.exec_module(helper)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output', type=Path, default=BASE / 'cf219-optimization-survey')
    p.add_argument('--witness', type=Path, default=BASE / 'flip-trial/cf219.witness')
    p.add_argument('--table', type=Path, default=BASE / 'cf219-segments-single/cost.tsv')
    p.add_argument('--graph', type=Path, default=ROOT / 'prover/four-color/figures/cf219-exterior-argument.json')
    p.add_argument('--modes', nargs='+', help='select named comparisons; default: all')
    p.add_argument('--encodings', nargs='+', choices=['vertices', 'edges'], default=['vertices'])
    p.add_argument('--raw', action='store_true', help='stream the certificate without dependency pruning')
    p.add_argument('--block-size', type=int, choices=range(1, 5), default=1)
    p.add_argument('--count-cache', type=int, metavar='N', default=0)
    p.add_argument('--cover-shapes', action='store_true', help='also count reusable matching-cover shapes')
    args = p.parse_args()
    if not 0 <= args.count_cache <= 1048576:
        p.error('--count-cache must be between 0 and 1048576')
    directory = args.output.resolve()
    directory.mkdir(parents=True, exist_ok=False)
    graph = json.loads(args.graph.read_text())['graph']
    g = directory / 'graph.txt'
    g.write_text(f'{graph["vertices"]} {len(graph["ring"])} {len(graph["edges"])}\n' +
                 ' '.join(map(str, graph['ring'])) + '\n' + ''.join(f'{a} {b}\n' for a, b in graph['edges']))
    result = {'scope': 'cf219, all targets; generic Kempe interfaces admitted as in ListFlips.md. No ordinary axioms changed.',
              'input_hashes': {str(f): helper.digest(f) for f in (args.graph, args.witness, args.table)}, 'runs': []}
    searches = [('baseline', []), ('directions', ['--all-directions']),
                ('seed-bias', ['--all-directions', '--seed-bias']),
                ('short-flips', ['--all-directions', '--short-flips']),
                ('short-seed', ['--all-directions', '--short-flips', '--seed-bias']),
                ('target-bias', ['--all-directions', '--short-flips', '--target-bias']),
                ('reuse-bias', ['--all-directions', '--short-flips', '--target-bias', '--reuse-bias']),
                ('exchange', ['--all-directions', '--short-flips', '--seed-bias', '--exchange-cover']),
                ('reuse-exchange', ['--all-directions', '--short-flips', '--target-bias', '--reuse-bias', '--exchange-cover']),
                ('reuse-original', ['--short-flips', '--target-bias', '--reuse-bias', '--exchange-cover']),
                ('reuse-four', ['--short-flips', '--target-bias', '--reuse-bias', '--exchange-cover', '--dependency-weight', 4]),
                ('edge-cost', ['--edge-cost', '--target-bias', '--reuse-bias', '--exchange-cover', '--dependency-weight', 4])]
    common = ['--short-flips', '--target-bias', '--reuse-bias', '--exchange-cover', '--dependency-weight', 4]
    searches.extend([('dag', common + ['--dag-passes', 1]),
                     ('shared-dag', common + ['--dag-passes', 1, '--shared-evaluations']),
                     ('shared-dag-three', common + ['--dag-passes', 3, '--shared-evaluations'])])
    if args.modes:
        if set(args.modes) - {name for name, _ in searches}:
            p.error('unknown comparison mode')
        searches = [(name, options) for name, options in searches if name in args.modes]
    for name, options in searches:
        prefix = directory / name
        witness = prefix.with_suffix('.witness')
        usage = helper.timed([BASE / 'family-blocks', g, args.witness.resolve(), args.table.resolve(), prefix.with_suffix('.json'),
                              '--synthesize', '--singleton-output', '--export-singletons', witness, *options, *(['--cover-shapes'] if args.cover_shapes else [])], prefix, 1536, 125)
        search = json.loads(prefix.with_suffix('.json').read_text())
        search['resources'] = usage
        print(name, search['all_targets_shared'], flush=True)
        for encoding, tails in [(e, t) for e in args.encodings for t in ([False, True] if name == 'baseline' else [True])]:
            occupied = int(subprocess.check_output(['du', '-s', str(ROOT)], text=True).split()[0]) * 1024
            if occupied > 4 * 1024**3 or shutil.disk_usage(ROOT).free < 1024**3:
                raise RuntimeError('need 1 GiB of temporary certificate headroom')
            proof = directory / (name + ('-edges' if encoding == 'edges' else '') + ('-tails' if tails else '-plain'))
            usage = helper.timed([BASE / 'flip-certificate', witness, proof, '--cache', 65536, '--block-size', args.block_size, '--count-cache', args.count_cache] + (['--tail-sharing'] if tails else []) + (['--edge-traces'] if encoding == 'edges' else []) + (['--raw'] if args.raw else []), proof, 4096, 180)
            report = json.loads(proof.with_suffix('.json').read_text())
            report.update(name=proof.name, raw=args.raw, search=search, resources=usage,
                          certificate_bytes=proof.with_suffix('.ump').stat().st_size, snapshot_bytes=proof.with_suffix('.umd').stat().st_size)
            report['kernel_check'] = helper.timed([ROOT / 'check-solution', proof.with_suffix('.umd'), proof.with_suffix('.ump')],
                                                 Path(str(proof) + '.check'), 1536, 60)
            assert 'challenge proven' in Path(str(proof) + '.check.log').read_text()
            with tempfile.TemporaryDirectory(dir=directory) as td:
                Path(td, 'challenge.umd').symlink_to(proof.with_suffix('.umd'))
                with proof.with_suffix('.ump').open('rb') as stream:
                    report['independent_check'] = helper.timed([BASE / 'independent-check'], Path(str(proof) + '.independent'),
                                                               1536, 60, cwd=td, stdin=stream)
            assert 'challenge proven' in Path(str(proof) + '.independent.log').read_text()
            result['runs'].append(report)
            (directory / 'summary.json').write_text(json.dumps(result, indent=2) + '\n')
            print(proof.name, report['generated'], report['exported'], report['certificate_bytes'], 'both checkers passed', flush=True)
            for suffix in ('.umd', '.ump', '.assumptions'):
                proof.with_suffix(suffix).unlink()
        witness.unlink()


if __name__ == '__main__':
    main()
