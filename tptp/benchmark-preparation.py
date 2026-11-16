#!/usr/bin/env python3
"""Measure unused-input preparation without external provers.

Every run uses the saved resolution refutation against a larger balanced
challenge with distinct unused predicates and constants. Successful outputs
are independently kernel checked. Use --prover to compare saved executables.
"""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location('audit', Path(__file__).with_name('audit-pipeline.py'))
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output', type=Path, required=True)
    ap.add_argument('--counts', type=int, nargs='+', default=[0, 256, 1024, 4096, 16384])
    ap.add_argument('--prover', type=Path, default=ROOT / 'tptp/prove-ir')
    ap.add_argument('--sliced', action='store_true', help='use sliced export; default is --raw')
    ap.add_argument('--timeout', type=float, default=300)
    args = ap.parse_args()
    if min(args.counts) < 0 or args.timeout <= 0:
        ap.error('counts must be nonnegative and timeout positive')
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    axioms = out / 'axioms.umd'
    subprocess.run([ROOT / 'build-axioms', '--fragment', 'quantifiers', axioms], check=True)
    source = (ROOT / 'tptp/examples/local/resolution.p').read_text()
    ir = ROOT / 'tptp/examples/ir/resolution.mir'
    rows = []
    for count in args.counts:
        d = out / str(count)
        d.mkdir(exist_ok=True)
        problem, challenge, certificate = d / 'input.p', d / 'challenge.umd', d / 'solution.ump'
        problem.write_text(''.join(f'cnf(extra{i},axiom,unused{i}(constant{i})).\n'
                                   for i in range(count)) + source)
        row = dict(unused_statements=count, artifacts=str(d))
        commands = [
            ('import', [ROOT / 'tptp/build-challenge', axioms, problem, challenge]),
            ('replay', [args.prover.resolve(), challenge, ir, certificate, '--costs',
                        *([] if args.sliced else ['--raw'])]),
            ('check', [ROOT / 'check-solution', challenge, certificate]),
        ]
        for stage, command in commands:
            row[stage] = audit.run(command, d / stage, args.timeout, os.environ.copy(),
                                   8192, output_mib=8192)
            if row[stage]['exit']:
                break
        if 'check' in row and row['check']['exit'] == 0:
            row['kernel_steps'] = {k.lower(): int(v) for k, v in re.findall(
                r'(Preparation|Replay|Certificate): (\d+)', (d / 'replay.err').read_text())}
            row['certificate_bytes'] = certificate.stat().st_size
        rows.append(row)
        (out / 'report.json').write_text(json.dumps(rows, indent=2) + '\n')
        print(count, row.get('kernel_steps', {}), row.get('replay', {}).get('seconds'), flush=True)
    if any(row.get('check', {}).get('exit') != 0 for row in rows):
        raise SystemExit('Some runs did not produce a checked certificate; see report.json')


if __name__ == '__main__':
    main()
