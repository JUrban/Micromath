#!/usr/bin/env python3
"""Resumable full CNF/FOF campaign: single-core CASC, checked Isinglass, raw UM.

A basic Vampire strategy is attempted ONLY after Isinglass fails on a CASC
refutation. Individual results/stages are atomic; events are append-only.
Executables and Isinglass sources are frozen in the output directory. Successful
raw certificates and challenge dumps are deleted after independent checking;
proof/IR, commands, hashes, sizes, counts and diagnostics remain reproducible.
"""
import argparse
from collections import Counter, deque
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import threading
import time

ROOT = Path(__file__).resolve().parent.parent
REFUTATIONS = {'Theorem', 'Unsatisfiable', 'ContradictoryAxioms'}
STOP = threading.Event()
LOCAL = threading.local()


def atomic(path, value):
    temporary = path.with_suffix(path.suffix + '.tmp')
    temporary.write_text(json.dumps(value, indent=2) + '\n')
    temporary.replace(path)


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def tail(path, size=6000):
    if not path.exists():
        return ''
    with path.open('rb') as stream:
        stream.seek(max(0, path.stat().st_size-size))
        return stream.read().decode(errors='replace')


def catalog(root):
    rows = []
    for path in sorted((root/'Problems').glob('*/*.p')):
        if path.name[6:7] not in ('+', '-'):
            continue
        with path.open(errors='replace') as stream:
            header = stream.read(65536)
        language = re.search(r'^%\s*SPC\s*:\s*(CNF|FOF)_', header, re.M)
        if not language:
            continue
        status = re.search(r'^%\s*Status\s*:\s*(\w+)', header, re.M)
        rows.append(dict(name=path.stem, path=str(path), language=language[1],
                         status=status[1] if status else None, domain=path.parent.name,
                         bytes=path.stat().st_size))
    # Interleave domains and languages so partial coverage is representative.
    groups = {}
    for row in rows:
        groups.setdefault((row['language'], row['domain']), deque()).append(row)
    result = []
    while groups:
        for key in sorted(list(groups)):
            result.append(groups[key].popleft())
            if not groups[key]:
                del groups[key]
    return result


def scan_proof(path):
    status = None
    steps = 0
    with path.open('rb') as stream:
        for line in iter(lambda: stream.readline(1 << 20), b''):
            match = re.search(rb'SZS status (\w+)', line) if line.startswith(b'%') else None
            if match:
                status = match[1].decode()
            steps += bool(re.match(rb'^(cnf|fof|tff)\(', line))
    return dict(status=status, proof_records=steps, bytes=path.stat().st_size)


def failure_stage(stage, data):
    if data['exit'] == 'timeout':
        return stage + '-timeout'
    diagnostic = data.get('diagnostic', '').lower()
    if data['exit'] in (-signal.SIGXFSZ, 128+signal.SIGXFSZ) or 'file size limit' in diagnostic:
        return stage + '-output-limit'
    if any(x in diagnostic for x in ['bad_alloc', 'cannot allocate memory', 'out of memory',
                                      'memory limit', 'not enough memory', 'stack limit']):
        return stage + '-resource-limit'
    return stage + '-failed'


class Campaign:
    def __init__(self, args, tools):
        self.args, self.tools = args, tools
        self.env = dict(os.environ, LD_LIBRARY_PATH=str(args.vampire.parent.parent/'z3/build') + ':' + os.environ.get('LD_LIBRARY_PATH', ''),
                        OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1')

    def stage(self, directory, name, command, seconds, memory, source=None):
        path = directory/(name+'.json')
        if path.exists():
            saved = json.loads(path.read_text())
            if saved['command'] != list(map(str, command)):
                raise RuntimeError('Stage command changed: '+str(path))
            return saved
        if STOP.is_set():
            raise InterruptedError('campaign stopping')
        output, error = directory/(name+'.out'), directory/(name+'.err')
        usage = directory/(name+'.usage')
        command = list(map(str, command))
        measured = ['/usr/bin/time', '-f', '%U %S %M', '-o', str(usage),
                    'taskset', '-c', str(LOCAL.cpu), 'nice', '-n', '10',
                    'prlimit', '--core=0', f'--as={memory*1024**2}',
                    f'--fsize={self.args.output_mib*1024**2}', '--', *command]
        start = time.monotonic()
        temporary = directory/'tmp'
        temporary.mkdir(exist_ok=True)
        env = dict(self.env, TMPDIR=str(temporary))
        with output.open('wb') as out, error.open('wb') as err:
            stdin = source.open('rb') if source else None
            try:
                process = subprocess.Popen(measured, stdin=stdin, stdout=out, stderr=err,
                                           env=env, cwd=ROOT, start_new_session=True)
                try:
                    while True:
                        if STOP.is_set():
                            raise InterruptedError('campaign stopping')
                        remaining = seconds-(time.monotonic()-start)
                        if remaining <= 0:
                            code = 'timeout'
                            break
                        try:
                            code = process.wait(timeout=min(remaining, .5))
                            break
                        except subprocess.TimeoutExpired:
                            pass
                finally:
                    # Also clean descendants if a portfolio driver exits early.
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    process.wait()
            finally:
                if stdin:
                    stdin.close()
        data = dict(command=command, exit=code, seconds=round(time.monotonic()-start, 4),
                    cpu=LOCAL.cpu, memory_mib=memory, timeout_seconds=seconds,
                    stdout_bytes=output.stat().st_size, stderr_bytes=error.stat().st_size)
        if usage.exists():
            match = re.search(r'^([\d.]+) ([\d.]+) (\d+)$', usage.read_text(), re.M)
            if match:
                data.update(user_seconds=float(match[1]), system_seconds=float(match[2]), max_rss_kib=int(match[3]))
        if code:
            data['diagnostic'] = tail(error) or tail(output)
        atomic(path, data)
        return data

    def attempt(self, row, directory, mode):
        directory.mkdir(parents=True, exist_ok=True)
        a, t = self.args, self.tools
        command = [t/'vampire', '--mode', 'casc' if mode=='casc' else 'vampire', '--cores', '1',
                   '--proof', 'tptp', '--include', a.tptp, '-t', str(a.solver_timeout),
                   '--memory_limit', str(max(20, a.vampire_memory_mib-128))]
        if mode=='basic':
            command += ['--newcnf', 'off', '--avatar', 'off']
        command.append(row['path'])
        solver = self.stage(directory, 'vampire', command, a.solver_timeout+5, a.vampire_memory_mib)
        info = scan_proof(directory/'vampire.out')
        result = dict(mode=mode, vampire=solver, **info)
        if info['status'] not in REFUTATIONS:
            if info['status']=='Timeout' or solver['exit']=='timeout':
                result['outcome'] = 'vampire-timeout'
            elif info['status'] in ('MemoryOut', 'ResourceOut'):
                result['outcome'] = 'vampire-resource-limit'
            elif info['status'] in ('Satisfiable', 'CounterSatisfiable', 'GaveUp', 'Unknown'):
                result['outcome'] = 'vampire-no-refutation'
            else:
                result['outcome'] = failure_stage('vampire', solver) if solver['exit'] else 'vampire-no-refutation'
            return result
        exporter = self.stage(directory, 'isinglass', ['swipl', '-q', '-s', t/'export-ir.pl', '--', t/'isinglass'],
                              a.isinglass_timeout, a.memory_mib, directory/'vampire.out')
        result['isinglass'] = exporter
        if exporter['exit']:
            result['outcome'] = failure_stage('isinglass', exporter)
            return result
        result['outcome'] = 'translated'
        return result

    def case(self, row):
        a, t = self.args, self.tools
        directory = a.output/'cases'/row['name']
        directory.mkdir(parents=True, exist_ok=True)
        result = dict(row, attempts=[], artifacts=str(directory))
        primary = self.attempt(row, directory/'casc', 'casc')
        result['attempts'].append(primary)
        selected = primary
        # Neither a solver timeout nor a Micromath failure triggers this retry.
        if primary['outcome'].startswith('isinglass-'):
            selected = self.attempt(row, directory/'basic', 'basic')
            result['attempts'].append(selected)
        result['primary_outcome'] = primary['outcome']
        result['selected_mode'] = selected['mode']
        if selected['outcome'] != 'translated':
            result['outcome'] = selected['outcome']
            return result
        proofdir = directory/selected['mode']
        challenge, certificate = directory/'challenge.umd', directory/'solution.ump'
        imported = self.stage(directory, 'import', [t/'build-challenge', '--include', a.tptp,
                             a.output/'axioms.umd', row['path'], challenge], a.replay_timeout, a.memory_mib)
        result['import'] = imported
        if imported['exit']:
            result['outcome'] = failure_stage('micromath-import', imported)
            return result
        replay = self.stage(directory, 'replay', [t/'prove-ir', challenge, proofdir/'isinglass.out',
                            certificate, '--raw', '--costs'], a.replay_timeout, a.memory_mib)
        result['replay'] = replay
        result['kernel_steps'] = {k.lower(): int(v) for k, v in re.findall(
            r'(Preparation|Replay|Certificate): (\d+)', tail(directory/'replay.err', 40000))}
        if replay['exit']:
            result['outcome'] = failure_stage('micromath-replay', replay)
            return result
        checked = self.stage(directory, 'check', [t/'check-solution', challenge, certificate],
                             a.replay_timeout, a.memory_mib)
        result['check'] = checked
        if checked['exit'] or tail(directory/'check.out').strip() != 'challenge proven':
            result['outcome'] = failure_stage('kernel-check', checked)
            return result
        result['outcome'] = 'checked'
        result['certificate'] = dict(bytes=certificate.stat().st_size, sha256=digest(certificate))
        result['challenge'] = dict(bytes=challenge.stat().st_size, sha256=digest(challenge))
        atomic(directory/'result.json', result)
        # Only our newly generated, independently verified reproducible outputs.
        if not a.keep_certificates:
            certificate.unlink()
            challenge.unlink()
            result['checked_dumps_retained'] = False
        else:
            result['checked_dumps_retained'] = True
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--tptp', type=Path, default=Path.home()/'TPTP')
    parser.add_argument('--vampire', type=Path, default=Path.home()/'vampire/build/vampire')
    parser.add_argument('--isinglass', type=Path, default=Path.home()/'isinglass')
    parser.add_argument('--jobs', type=int, default=56)
    parser.add_argument('--memory-budget-mib', type=int, default=122880)
    parser.add_argument('--memory-mib', type=int, default=2048)
    parser.add_argument('--vampire-memory-mib', type=int, default=1024)
    parser.add_argument('--output-mib', type=int, default=2048)
    parser.add_argument('--solver-timeout', type=float, default=60)
    parser.add_argument('--isinglass-timeout', type=float, default=60)
    parser.add_argument('--replay-timeout', type=float, default=120)
    parser.add_argument('--resume', action='store_true')
    parser.add_argument('--keep-certificates', action='store_true')
    parser.add_argument('--limit', type=int, help='smoke run of the first N catalog entries')
    args = parser.parse_args()
    args.output, args.tptp = args.output.resolve(), args.tptp.resolve()
    cpus = sorted(os.sched_getaffinity(0))
    if not 0 < args.jobs <= min(56, len(cpus)):
        parser.error('jobs must be positive and at most 56 and the available CPUs')
    if min(args.memory_mib, args.vampire_memory_mib, args.output_mib, args.solver_timeout,
           args.isinglass_timeout, args.replay_timeout) <= 0:
        parser.error('resource limits must be positive')
    # CASC has one resident portfolio parent and at most one worker process.
    reservation = args.jobs*max(args.memory_mib, 2*args.vampire_memory_mib)
    if reservation > args.memory_budget_mib or args.memory_budget_mib > 122880:
        parser.error('worst-case child address-space reservations exceed the 120 GiB campaign budget')
    args.output.mkdir(parents=True, exist_ok=True)
    lock = (args.output/'campaign.lock').open('w')
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    tools = args.output/'tools'
    config = {k: str(v) if isinstance(v, Path) else v for k, v in vars(args).items() if k!='resume'}
    if (args.output/'campaign.json').exists():
        if not args.resume:
            parser.error('existing campaign requires --resume')
        metadata = json.loads((args.output/'campaign.json').read_text())
        if metadata['config'] != config:
            parser.error('resume configuration differs from the frozen campaign')
        for path, sha in metadata['sha256'].items():
            if digest(Path(path)) != sha:
                parser.error('frozen tool changed: '+path)
        rows = json.loads((args.output/'selection.json').read_text())
    else:
        if args.resume:
            parser.error('no campaign to resume')
        tools.mkdir()
        for name in ['build-axioms', 'tptp/build-challenge', 'tptp/prove-ir', 'check-solution', 'tptp/export-ir.pl']:
            shutil.copy2(ROOT/name, tools/Path(name).name)
        shutil.copy2(__file__, tools/'campaign-driver.py')
        shutil.copy2(args.vampire, tools/'vampire')
        shutil.copytree(args.isinglass/'src', tools/'isinglass/src')
        rows = catalog(args.tptp)
        if args.limit:
            rows = rows[:args.limit]
        atomic(args.output/'selection.json', rows)
        subprocess.run([tools/'build-axioms', '--fragment', 'quantifiers', args.output/'axioms.umd'], check=True, capture_output=True)
        metadata = dict(config=config, created=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),
                        sha256={str(p): digest(p) for p in tools.rglob('*') if p.is_file()},
                        cases=len(rows), languages=dict(Counter(r['language'] for r in rows)),
                        statuses=dict(Counter(r['status'] for r in rows)), memory_reservation_mib=reservation,
                        parallelism='one pinned CPU per case, CASC --cores 1; at most 56 cases',
                        basic_fallback='only after CASC Isinglass export/check failure')
        atomic(args.output/'campaign.json', metadata)
    os.sched_setaffinity(0, cpus[:args.jobs])
    assignment, assignment_lock = iter(cpus[:args.jobs]), threading.Lock()

    def initialize():
        with assignment_lock:
            LOCAL.cpu = next(assignment)

    def stop(signum, frame):
        STOP.set()
    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGINT, stop)
    campaign = Campaign(args, tools)
    completed = []
    pending = []
    for row in rows:
        result = args.output/'cases'/row['name']/'result.json'
        if result.exists():
            completed.append(json.loads(result.read_text()))
        else:
            pending.append(row)
    started = time.monotonic()
    last_report = 0

    def report(final=False):
        summary = dict(completed=len(completed), total=len(rows), elapsed_seconds=round(time.monotonic()-started, 1),
                       outcomes=dict(Counter(r['outcome'] for r in completed)),
                       casc=dict(Counter(r['primary_outcome'] for r in completed)),
                       basic_retries=sum(len(r['attempts'])>1 for r in completed),
                       checked_casc=sum(r['outcome']=='checked' and r['selected_mode']=='casc' for r in completed),
                       checked_basic=sum(r['outcome']=='checked' and r['selected_mode']=='basic' for r in completed),
                       status='complete' if len(completed)==len(rows) else 'stopped' if STOP.is_set() else 'running')
        atomic(args.output/'summary.json', summary)
        print(json.dumps(summary), flush=True)
        if final:
            atomic(args.output/'report.json', dict(metadata=metadata, summary=summary, cases=completed))

    with (args.output/'events.jsonl').open('a', buffering=1) as events, ThreadPoolExecutor(max_workers=args.jobs, initializer=initialize) as pool:
        futures = {pool.submit(campaign.case, row): row for row in pending}
        report()
        while futures:
            done, _ = wait(futures, timeout=1, return_when=FIRST_COMPLETED)
            for future in done:
                row = futures.pop(future)
                if future.cancelled():
                    continue
                try:
                    result = future.result()
                except InterruptedError:
                    continue
                except Exception as error:
                    STOP.set()
                    events.write(json.dumps(dict(name=row['name'], runner_error=repr(error)))+'\n')
                    print('Runner error:', row['name'], repr(error), flush=True)
                    continue
                atomic(args.output/'cases'/row['name']/'result.json', result)
                completed.append(result)
                events.write(json.dumps(result)+'\n')
            if STOP.is_set():
                for future in futures:
                    future.cancel()
            if time.monotonic()-last_report >= 30:
                report()
                last_report = time.monotonic()
                if shutil.disk_usage(args.output).free < 100*1024**3:
                    print('Stopping: less than 100 GiB of disk remains', flush=True)
                    STOP.set()
        report(final=True)


if __name__ == '__main__':
    main()
