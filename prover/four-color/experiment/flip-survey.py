#!/usr/bin/env python3
"""Measure the isolated assumed-lemma list-flip certificate on a saved closure.

All completed proofs are checked by both implementations. Large generated dumps
and certificates are removed after checking unless --keep-artifacts is given.
"""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import resource
import signal
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[3]
BASE = ROOT / 'build/four-color'


def timed(args, prefix, memory_mib, seconds, cwd=ROOT, stdin=None, env=None, expected=0):
    def limits():
        cap = memory_mib * 1024 * 1024
        resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
        resource.setrlimit(resource.RLIMIT_FSIZE, (1024**3, 1024**3))
    start = time.monotonic()
    with Path(str(prefix) + '.log').open('w') as log:
        child = subprocess.Popen(['timeout', str(seconds) + 's', *map(str, args)],
                                 cwd=cwd, stdin=stdin, stdout=log, stderr=log, env=env,
                                 preexec_fn=limits,start_new_session=True)
        try:
            _, status, usage = os.wait4(child.pid, 0)
            child.returncode = os.waitstatus_to_exitcode(status)
        except BaseException:
            try:os.killpg(child.pid,signal.SIGKILL)
            except ProcessLookupError:pass
            child.wait()
            raise
    result = {'exit': child.returncode, 'wall_seconds': time.monotonic() - start,
              'cpu_seconds': usage.ru_utime + usage.ru_stime,
              'peak_rss_kib': usage.ru_maxrss}
    Path(str(prefix) + '.resources.json').write_text(json.dumps(result, indent=2) + '\n')
    if child.returncode!=expected:
        raise RuntimeError(f'{args[0]} failed ({child.returncode}); see {prefix}.log')
    return result


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--table', type=Path, default=BASE / 'cf219-segments-single/cost.tsv')
    parser.add_argument('--output', type=Path, default=BASE / 'cf219-list-flips')
    parser.add_argument('--cache-sizes', type=int, nargs='+', default=[0, 65536])
    parser.add_argument('--memory-mib', type=int, default=4096)
    parser.add_argument('--seconds', type=int, default=180)
    parser.add_argument('--keep-artifacts', action='store_true')
    args = parser.parse_args()
    args.output = args.output.resolve()
    args.output.mkdir(parents=True, exist_ok=False)
    witness = args.output / 'input'
    timed([BASE / 'swap-cost', '--certificate-input', args.table.resolve(), witness],
          args.output / 'extract', 1536, args.seconds)
    summary = {'scope': 'EXPERIMENTAL generic schemas admitted before recording. Seed-goodness is a hypothesis, not an admitted fact. Both checkers verify the conditional target conjunction.',
               'table_sha256': digest(args.table), 'runs': []}
    snapshot_hash = None
    for name, capacity, raw in [('raw-no-cache', 0, True)] + [(f'cache-{c}', c, False) for c in args.cache_sizes]:
        occupied = int(subprocess.check_output(['du', '-s', str(ROOT)], text=True).split()[0]) * 1024
        if occupied > 4 * 1024**3 or shutil.disk_usage(ROOT).free < 1024**3:
            raise RuntimeError('prune generated artifacts before running this experiment (requires 1 GiB headroom)')
        prefix = args.output / name
        command = [BASE / 'flip-certificate', witness.with_suffix('.witness'), prefix, '--cache', capacity]
        if raw:
            command.append('--raw')
        generation = timed(command, prefix, args.memory_mib, args.seconds)
        row = json.loads(prefix.with_suffix('.json').read_text())
        row.update(name=name, resources=generation,
                   certificate_bytes=prefix.with_suffix('.ump').stat().st_size,
                   snapshot_bytes=prefix.with_suffix('.umd').stat().st_size,
                   certificate_sha256=digest(prefix.with_suffix('.ump')),
                   snapshot_sha256=digest(prefix.with_suffix('.umd')))
        snapshot_hash = snapshot_hash or row['snapshot_sha256']
        assert row['snapshot_sha256'] == snapshot_hash, 'cache/export option changed challenge'
        row['kernel_check'] = timed([ROOT / 'check-solution', prefix.with_suffix('.umd'), prefix.with_suffix('.ump')],
                                    Path(str(prefix) + '.check'), 1536, args.seconds)
        assert 'challenge proven' in Path(str(prefix) + '.check.log').read_text()
        with tempfile.TemporaryDirectory(dir=args.output, prefix='independent-') as temp:
            Path(temp, 'challenge.umd').symlink_to(prefix.with_suffix('.umd'))
            with prefix.with_suffix('.ump').open('rb') as proof:
                row['independent_check'] = timed([BASE / 'independent-check'], Path(str(prefix) + '.independent'),
                                                1536, args.seconds, cwd=temp, stdin=proof)
        assert 'challenge proven' in Path(str(prefix) + '.independent.log').read_text()
        summary['runs'].append(row)
        (args.output / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
        print(f'{name}: generated={row["generated"]:,} exported={row["exported"]:,} bytes={row["certificate_bytes"]:,}; both checkers passed', flush=True)
        if not args.keep_artifacts:
            with prefix.with_suffix('.assumptions').open('rb') as src, gzip.open(str(prefix) + '.assumptions.gz', 'wb') as dst:
                shutil.copyfileobj(src, dst)
            for suffix in ('.ump', '.umd', '.assumptions'):
                prefix.with_suffix(suffix).unlink()
    if not args.keep_artifacts:
        witness.with_suffix('.witness').unlink()


if __name__ == '__main__':
    main()
