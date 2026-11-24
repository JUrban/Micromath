"""Bound generated proof-dev artifacts across runs, without touching source/input trees."""
import argparse
from contextlib import contextmanager
import fcntl
import gzip
import json
from pathlib import Path
import shutil
import time

DEFAULT_ROOT = Path(__file__).resolve().parents[1] / 'build' / 'proof-dev'


@contextmanager
def retention_lock(root):
    root.mkdir(parents=True, exist_ok=True)
    path = root / '.retention.lock'
    if path.is_symlink():
        raise ValueError(f'refusing symlink lock: {path}')
    with path.open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        yield


def run_lease(directory):
    """Caller keeps this descriptor open until all outputs and reports are closed."""
    lock = (directory / '.active.lock').open('a')
    fcntl.flock(lock, fcntl.LOCK_EX)
    return lock


def active(directory, report):
    path = directory / '.active.lock'
    if path.is_symlink():
        return True
    if not path.exists():
        # Old runners did not publish leases. Do not guess whether one is alive.
        return report.get('status') == 'running'
    with path.open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return True
    return False


def read_runs(root):
    runs = []
    for directory in root.iterdir():
        if directory.is_symlink() or not directory.is_dir():
            continue
        path = directory / 'report.json'
        if path.is_symlink():
            continue
        try:
            report = json.loads(path.read_text())
        except (OSError, ValueError):
            continue
        # Unknown files/directories are never cleanup targets.
        if (not isinstance(report, dict) or report.get('schema') not in (1, 2)
                or not isinstance(report.get('family'), str)
                or not isinstance(report.get('commands'), list)
                or not isinstance(report.get('results'), list)
                or report.get('status') not in ('passed', 'failed', 'running')):
            continue
        stamp = report.get('finished_unix', report.get('started_unix', path.stat().st_mtime))
        if not isinstance(stamp, (int, float)):
            stamp = path.stat().st_mtime
        runs.append((stamp, directory, report))
    return sorted(runs, key=lambda r: (r[0], str(r[1])), reverse=True)


def inside_file(directory, value):
    """A report cannot authorize deleting or retaining some other run's output."""
    if not isinstance(value, str):
        return None
    path = Path(value)
    if not path.is_absolute():
        path = directory / path
    if path.is_symlink() or path.parent.resolve() != directory.resolve():
        return None
    return path.resolve()


def compact(report):
    """Keep verdicts, hashes, counters, timings, commands and aggregate attribution."""
    changed = False
    for result in report['results']:
        for mode in ('continuation', 'fresh', 'reuse'):
            row = result.get(mode, {})
            changed |= row.pop('profile', None) is not None
            changed |= row.get('named_costs', {}).pop('lemmas', None) is not None
    if changed:
        report.setdefault('retention', {})['details_pruned'] = True
    return changed


def prune(root=DEFAULT_ROOT, *, keep=(), checkpoints=2, diagnostics=5, failures=1, dry_run=False):
    """Only immediate child directories with recognized reports are managed.

    Successful checkpoint retention is per family (not per challenge); a
    continuation checkpoint already contains its prerequisites. Recent failures
    retain their local inputs for diagnosis. Base axioms remain inexpensive and
    useful for rebuilding. Locks protect active runs AND their supplied inputs.
    """
    root = Path(root).resolve()
    stats = dict(files=0, bytes=0, summaries=0, compressed=0, protected_runs=0)
    with retention_lock(root):
        runs = read_runs(root)
        protected = {Path(p).resolve() for p in keep}
        pinned, live = set(), set()
        for _, directory, report in runs:
            if (directory / '.keep-artifacts').exists():
                pinned.add(directory)
            if active(directory, report):
                live.add(directory)
                for field in ('initial_state', 'base'):
                    value = report.get(field, {}).get('path')
                    if value:
                        protected.add(Path(value).resolve())
        stats['protected_runs'] = len(pinned | live)
        successes, bad, detailed = {}, {}, {}
        keep_states, keep_failures, keep_details = set(), set(), set()
        for _, directory, report in runs:
            family = report['family']
            if directory in pinned or (directory in live and report['status'] != 'passed'):
                continue
            detailed[family] = detailed.get(family, 0) + 1
            if detailed[family] <= diagnostics:
                keep_details.add(directory)
            if report['status'] == 'passed':
                state = inside_file(directory, report.get('final_state'))
                # Retired summaries must not consume a checkpoint allowance.
                if state and state.is_file():
                    successes[family] = successes.get(family, 0) + 1
                    if successes[family] <= checkpoints:
                        keep_states.add(state)
            else:
                bad[family] = bad.get(family, 0) + 1
                if bad[family] <= failures:
                    keep_failures.add(directory)
                    keep_details.add(directory)

        def remove(path):
            if path.is_symlink() or not path.is_file() or path.resolve() in protected:
                return
            stats['files'] += 1
            stats['bytes'] += path.stat().st_size
            if not dry_run:
                path.unlink()

        for _, directory, report in runs:
            if directory in pinned or directory in live:
                continue
            base = inside_file(directory, report.get('base', {}).get('path'))
            for path in directory.iterdir():
                if path.is_symlink() or not path.is_file():
                    continue
                artifact = path.suffix in ('.umd', '.ump') or path.name.endswith('.ump.zst')
                if artifact and directory not in keep_failures and path.resolve() not in keep_states and path.resolve() != base:
                    remove(path)
                if path.name.endswith(('.log', '.log.gz')):
                    if directory not in keep_details:
                        remove(path)
                    elif path.suffix == '.log' and not dry_run:
                        zipped = path.with_name(path.name + '.gz')
                        if zipped.exists() or zipped.is_symlink():
                            continue
                        tmp = zipped.with_name(zipped.name + '.tmp')
                        if tmp.exists() or tmp.is_symlink():
                            continue
                        try:
                            with path.open('rb') as source, gzip.open(tmp, 'wb', compresslevel=6) as target:
                                shutil.copyfileobj(source, target)
                            before = path.stat().st_size
                            tmp.replace(zipped)
                            path.unlink()
                            stats['bytes'] += before - zipped.stat().st_size
                            stats['compressed'] += 1
                        finally:
                            if tmp.exists():
                                tmp.unlink()
            # Do not invalidate externally attached token telemetry's report hash.
            if directory not in keep_details and not (directory / 'tokens.json').exists():
                if compact(report):
                    stats['summaries'] += 1
                    if not dry_run:
                        path = directory / 'report.json'
                        before = path.stat().st_size
                        report.setdefault('retention', {})['compacted_unix'] = time.time()
                        tmp = directory / '.retention-report.tmp'
                        with tmp.open('x') as stream:
                            json.dump(report, stream, separators=(',', ':'))
                            stream.write('\n')
                        tmp.replace(path)
                        stats['bytes'] += before - path.stat().st_size
    return stats


def latest(argv=None):
    p = argparse.ArgumentParser(description='Print the latest existing checked checkpoint for a proof family.')
    p.add_argument('family')
    p.add_argument('--root', type=Path, default=DEFAULT_ROOT)
    a = p.parse_args(argv)
    for _, directory, report in read_runs(a.root):
        if report['family'] != a.family or report['status'] != 'passed':
            continue
        path = inside_file(directory, report.get('final_state'))
        if path and path.is_file():
            print(path)
            return 0
    p.error(f'no retained successful checkpoint for {a.family}')


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('root', nargs='?', type=Path, default=DEFAULT_ROOT)
    p.add_argument('--keep', action='append', type=Path, default=[], help='protect a particular file this time; .keep-artifacts in a run pins it permanently')
    p.add_argument('--checkpoints', type=int, default=2, help='successful checkpoints per family (default 2)')
    p.add_argument('--diagnostics', type=int, default=5, help='runs per family retaining detailed profiles and compressed logs (default 5)')
    p.add_argument('--failures', type=int, default=1, help='failed runs per family retaining artifacts (default 1)')
    p.add_argument('--dry-run', action='store_true')
    a = p.parse_args(argv)
    if min(a.checkpoints, a.diagnostics, a.failures) < 0:
        p.error('retention counts must be nonnegative')
    result = prune(a.root, keep=a.keep, checkpoints=a.checkpoints, diagnostics=a.diagnostics,
                   failures=a.failures, dry_run=a.dry_run)
    print(('Would remove' if a.dry_run else 'Pruned') + f" {result['files']} files; {result['bytes']/2**20:.1f} MiB reclaimed; "
          f"{result['summaries']} reports compacted, {result['compressed']} logs compressed; "
          f"{result['protected_runs']} active/pinned runs protected")
    return 0
