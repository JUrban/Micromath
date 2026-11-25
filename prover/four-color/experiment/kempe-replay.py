#!/usr/bin/env python3
"""Certify an LRAT core's Kempe blocks with explicitly assumed interfaces.

Streams the raw kernel proof simultaneously to the independent checker and
zstd -1 (counting its output, not saving it). Large certificates never occupy
disk. Keeps input, assumption inventory, logs and a compact JSON report only.
The initial graph/extension envelope and generic Kempe laws remain provisional.
"""
import argparse
import csv
import importlib.util
import json
import os
from pathlib import Path
import resource
import subprocess
import threading
import time

ROOT = Path(__file__).resolve().parents[3]
BASE = ROOT / 'build/four-color'


def make_input(core, report_path, output, all_blocks=False):
    spec = importlib.util.spec_from_file_location('bulk_input', Path(__file__).with_name('bulk-input.py'))
    module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    catalog = {name: program for name, program, _ in module.read_catalog(BASE / 'reference/configurations.v')}
    report = json.loads(report_path.read_text()); report = report.get('report', report)
    name = report['configuration']; program = catalog[name]
    metadata = json.loads((core / 'problem.json').read_text())
    # The trace integrates in the reverse of the graph export's ring order.
    ring = metadata['ring'][::-1]
    with (core / 'blocks.csv').open() as f:
        rows = [row for row in csv.DictReader(f) if all_blocks or row['needed'] == '1']
    lines = [f'FC-KEMPE 1 {len(ring)} {report["theory"]["rounds"]} {len(rows)} {len(program)}', ' '.join(program)]
    for row in rows:
        colors = {int(v.split('=')[0][1:]): int(v.split('=')[1]) for v in row['vertex_colors'].split()}
        lines.append(row['clause_id'] + ' ' + ' '.join(str(colors.get(v, -1)) for v in ring))
    output.write_text('\n'.join(lines) + '\n')
    return name, len(rows), report['theory']['remaining']


def run(args):
    args.output.mkdir(parents=True, exist_ok=False)
    directory = args.output.resolve(); prefix = directory / 'certificate'
    source = directory / 'input'
    name, blocks, remaining = make_input(args.core, args.report, source, args.all_blocks)
    fifo = prefix.with_suffix('.ump'); os.mkfifo(fifo)
    processes = []; done = threading.Event(); expired = []; peak = [0]; compressed = [0]; errors = []
    started = time.monotonic()

    def restrict():
        resource.setrlimit(resource.RLIMIT_AS, (args.memory_mib * 1024**2,) * 2)
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        resource.setrlimit(resource.RLIMIT_FSIZE, (1024**3,) * 2)

    def monitor():
        while not done.wait(.2):
            rss = 0
            for proc in list(processes):
                try: rss += int(Path(f'/proc/{proc.pid}/statm').read_text().split()[1]) * os.sysconf('SC_PAGE_SIZE')
                except (FileNotFoundError, ProcessLookupError): pass
            peak[0] = max(peak[0], rss)
            if time.monotonic() - started > args.seconds:
                expired.append('wall time limit')
                for proc in list(processes):
                    if proc.poll() is None: proc.kill()
                return

    worker = threading.Thread(target=monitor, daemon=True); worker.start()
    raw_bytes = 0; statuses = []
    try:
        with (directory / 'generation.log').open('wb') as log, (directory / 'check.log').open('wb') as check_log:
            env = dict(os.environ, MICROMATH_SLOT_STATS='1')
            generator = subprocess.Popen([BASE / 'kempe-certificate', source, prefix, '--stream'], stdout=log, stderr=log, env=env, preexec_fn=restrict)
            processes.append(generator)
            # Nonblocking open avoids hanging if generation fails before opening
            # the FIFO. Wait for a completed snapshot before starting the checker.
            fd = os.open(fifo, os.O_RDONLY | os.O_NONBLOCK)
            while not prefix.with_suffix('.umd').exists() and generator.poll() is None:
                time.sleep(.05)
            checker = subprocess.Popen([ROOT / 'check-solution', prefix.with_suffix('.umd'), '-'], stdin=subprocess.PIPE, stdout=check_log, stderr=check_log, preexec_fn=restrict)
            compressor = subprocess.Popen(['zstd', '-q', '-1', '-c'], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=log)
            processes.extend([checker, compressor])

            def drain():
                while chunk := compressor.stdout.read(1024**2): compressed[0] += len(chunk)
            drain_thread = threading.Thread(target=drain); drain_thread.start()
            with os.fdopen(fd, 'rb', buffering=0) as stream:
                # A FIFO can report EOF before the writer has opened it.
                while True:
                    try: chunk = stream.read(256 * 1024)
                    except BlockingIOError: chunk = None
                    if chunk:
                        raw_bytes += len(chunk)
                        checker.stdin.write(chunk); compressor.stdin.write(chunk)
                    elif generator.poll() is not None:
                        break
                    else: time.sleep(.002)
            checker.stdin.close(); compressor.stdin.close()
            statuses = [generator.wait(), checker.wait(), compressor.wait()]
            drain_thread.join()
    except (BrokenPipeError, OSError) as error:
        errors.append(str(error))
    finally:
        done.set(); worker.join()
        for proc in processes:
            if proc.poll() is None: proc.kill()
            proc.wait()
        fifo.unlink()
    text = (directory / 'generation.log').read_text(errors='replace')
    metrics = next((json.loads(line[6:]) for line in text.splitlines() if line.startswith('KEMPE ')), {})
    slots = [json.loads(line[6:]) for line in text.splitlines() if line.startswith('SLOTS ')]
    checked = 'challenge proven' in (directory / 'check.log').read_text(errors='replace')
    result = dict(configuration=name, requested_blocks=blocks, all_blocks=args.all_blocks,
                  scope='ASSUMED generic Kempe/tree interfaces; conditional on the initial graph/exterior envelope. Not reducibility from standard axioms.',
                  status='checked' if statuses == [0, 0, 0] and checked else 'failed',
                  kernel=metrics, raw_certificate_bytes=raw_bytes, zstd1_certificate_bytes=compressed[0],
                  wall_seconds=time.monotonic() - started, peak_process_rss_bytes=peak[0],
                  slots=slots, statuses=statuses, errors=errors + expired,
                  expected_canonical_survivors=remaining)
    (directory / 'report.json').write_text(json.dumps(result, indent=2) + '\n')
    # Snapshot is reproducible; keep the input/inventory and compact evidence.
    prefix.with_suffix('.umd').unlink(missing_ok=True)
    print(json.dumps(result, indent=2))
    return 0 if result['status'] == 'checked' else 1


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('core', type=Path); parser.add_argument('report', type=Path)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--all-blocks', action='store_true')
    parser.add_argument('--seconds', type=float, default=600)
    parser.add_argument('--memory-mib', type=int, default=6144)
    raise SystemExit(run(parser.parse_args()))
