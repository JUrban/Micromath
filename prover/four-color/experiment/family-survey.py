#!/usr/bin/env python3
"""Bounded cf219 family experiment, with optional existing kernel cost replay.

No new mathematical assumptions are introduced by the family search. The
optional kernel replay uses the previously admitted list-flip interfaces.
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
flips = importlib.util.module_from_spec(spec)
spec.loader.exec_module(flips)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--graph', type=Path, default=ROOT / 'prover/four-color/figures/cf219-exterior-argument.json')
    p.add_argument('--witness', type=Path, default=BASE / 'flip-trial/cf219.witness')
    p.add_argument('--table', type=Path, default=BASE / 'cf219-segments-single/cost.tsv')
    p.add_argument('--output', type=Path, default=BASE / 'cf219-families')
    p.add_argument('--kernel', action='store_true', help='replay the reselected singleton cover in the existing admitted-lemma experiment')
    args = p.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    graph = json.loads(args.graph.read_text())['graph']
    # Figure data uses explicit vertex IDs and cyclic ring order.
    g = out / 'graph.txt'
    g.write_text(f'{graph["vertices"]} {len(graph["ring"])} {len(graph["edges"])}\n' +
                 ' '.join(map(str, graph['ring'])) + '\n' +
                 ''.join(f'{a} {b}\n' for a, b in graph['edges']))
    summary = {'scope': 'Host-validated whole-family Kempe arguments; family operations are NOT kernel steps.',
               'graph_sha256': flips.digest(args.graph), 'witness_sha256': flips.digest(args.witness),
               'table_sha256': flips.digest(args.table), 'runs': []}
    witness = out / 'reselected.witness'
    modes = [('fixed-cover', []), ('reselected-singletons', ['--synthesize', '--singleton-output']),
             ('families', ['--synthesize']), ('families-with-unions', ['--synthesize', '--merge']),
             ('original-seeds-control', ['--synthesize', '--singleton-output', '--witness-seeds'])]
    for name, options in modes:
        if args.kernel and name == 'reselected-singletons':
            options += ['--export-singletons', witness]
        prefix = out / name
        usage = flips.timed([BASE / 'family-blocks', g, args.witness.resolve(), args.table.resolve(),
                             prefix.with_suffix('.json'), *options], prefix, 1536, 125)
        result = json.loads(prefix.with_suffix('.json').read_text())
        result.update(name=name, resources=usage)
        summary['runs'].append(result)
        (out / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
        print(name, result['all_targets_shared'], flush=True)
    if args.kernel:
        summary['kernel_reselected_singletons'] = []
        for name, options in [('raw', ['--raw', '--cache', 0]), ('pruned', ['--cache', 65536])]:
            occupied = int(subprocess.check_output(['du', '-s', str(ROOT)], text=True).split()[0]) * 1024
            if occupied > 4 * 1024**3 or shutil.disk_usage(ROOT).free < 1024**3:
                raise RuntimeError('need 1 GiB headroom for temporary certificates')
            prefix = out / name
            usage = flips.timed([BASE / 'flip-certificate', witness, prefix, *options], prefix, 4096, 180)
            result = json.loads(prefix.with_suffix('.json').read_text())
            result.update(name=name, resources=usage, certificate_bytes=prefix.with_suffix('.ump').stat().st_size,
                          snapshot_bytes=prefix.with_suffix('.umd').stat().st_size)
            result['kernel_check'] = flips.timed([ROOT / 'check-solution', prefix.with_suffix('.umd'), prefix.with_suffix('.ump')],
                                                 Path(str(prefix) + '.check'), 1536, 60)
            assert 'challenge proven' in Path(str(prefix) + '.check.log').read_text()
            with tempfile.TemporaryDirectory(dir=out) as td:
                Path(td, 'challenge.umd').symlink_to(prefix.with_suffix('.umd'))
                with prefix.with_suffix('.ump').open('rb') as stream:
                    result['independent_check'] = flips.timed([BASE / 'independent-check'], Path(str(prefix) + '.independent'),
                                                              1536, 60, cwd=td, stdin=stream)
            assert 'challenge proven' in Path(str(prefix) + '.independent.log').read_text()
            summary['kernel_reselected_singletons'].append(result)
            (out / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
            print(name, result['generated'], result['exported'], result['certificate_bytes'], 'both checkers passed', flush=True)
            for suffix in ('.ump', '.umd', '.assumptions'):
                prefix.with_suffix(suffix).unlink()
        witness.unlink()


if __name__ == '__main__':
    main()
