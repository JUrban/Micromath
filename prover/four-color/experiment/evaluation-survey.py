#!/usr/bin/env python3
"""Compare derived block recipes and bounded counter caching on one witness."""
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
spec = importlib.util.spec_from_file_location('runner', HERE / 'flip-survey.py')
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('witness', type=Path)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--blocks', nargs='+', type=int, default=[1, 2, 3, 4])
    p.add_argument('--count-caches', nargs='+', type=int, default=[0])
    p.add_argument('--raw', action='store_true')
    args = p.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    summary = {'scope': 'Existing admitted single-label/cover interfaces; block recipes are derived inside the recorded proof, never admitted.',
               'witness_sha256': runner.digest(args.witness), 'runs': []}
    for size in args.blocks:
        for capacity in args.count_caches:
            occupied = int(subprocess.check_output(['du', '-s', str(ROOT)], text=True).split()[0]) * 1024
            if occupied > 4*1024**3 or shutil.disk_usage(ROOT).free < 1024**3:
                raise RuntimeError('need 1 GiB temporary headroom')
            prefix = out / f'block-{size}-count-{capacity}'
            usage = runner.timed([BASE / 'flip-certificate', args.witness.resolve(), prefix,
                                  '--edge-traces', '--tail-sharing', '--cache', 65536, '--block-size', size,
                                  '--count-cache', capacity, *(['--raw'] if args.raw else [])], prefix, 4096, 180)
            row = json.loads(prefix.with_suffix('.json').read_text())
            row.update(resources=usage, certificate_bytes=prefix.with_suffix('.ump').stat().st_size,
                       snapshot_bytes=prefix.with_suffix('.umd').stat().st_size,
                       certificate_sha256=runner.digest(prefix.with_suffix('.ump')))
            row['kernel_check'] = runner.timed([ROOT / 'check-solution', prefix.with_suffix('.umd'), prefix.with_suffix('.ump')],
                                               Path(str(prefix)+'.check'), 1536, 60)
            assert 'challenge proven' in Path(str(prefix)+'.check.log').read_text()
            with tempfile.TemporaryDirectory(dir=out) as temp:
                Path(temp, 'challenge.umd').symlink_to(prefix.with_suffix('.umd'))
                with prefix.with_suffix('.ump').open('rb') as stream:
                    row['independent_check'] = runner.timed([BASE / 'independent-check'], Path(str(prefix)+'.independent'),
                                                            1536, 60, cwd=temp, stdin=stream)
            assert 'challenge proven' in Path(str(prefix)+'.independent.log').read_text()
            summary['runs'].append(row)
            (out/'summary.json').write_text(json.dumps(summary, indent=2)+'\n')
            print(size, capacity, row['generated'], row['exported'], row['certificate_bytes'],
                  'recipe preparation', row['block_preparation'], row['count_preparation'], 'both checkers passed', flush=True)
            for suffix in ('.umd', '.ump', '.assumptions'):
                prefix.with_suffix(suffix).unlink()


if __name__ == '__main__':
    main()
