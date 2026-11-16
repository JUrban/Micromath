#!/usr/bin/env python3
"""Measure the full Vampire -> Isinglass -> Micromath -> kernel pipeline.

All artifacts, exact commands, resource usage and failures are retained. A
successful Isinglass export includes its checker and rejects unresolved steps.
Sampling is deterministic and balanced by language and domain; it is not an
estimate of the success rate on all TPTP problems. Requires GNU time/prlimit.
Output files are overwritten when reusing an output directory. Examples:

  python3 tptp/audit-pipeline.py --library-path ~/vampire/z3/build \
      --output build/tptp/audit/corpus --count 160
  python3 tptp/audit-pipeline.py --library-path ~/vampire/z3/build \
      --output build/tptp/audit/stress --synthetic --avatar off --jobs 2 \
      --replay-timeout 45 --isinglass-timeout 30
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import random
import re
import signal
import subprocess
import time

ROOT = Path(__file__).resolve().parent.parent


def run(command, stem, timeout, env, memory, stdin=None, output_mib=256):
    command = list(map(str, command))
    measured = ['/usr/bin/time', '-f', '%U %S %M', '-o', str(stem) + '.usage',
                'prlimit', f'--as={memory * 1024**2}', '--core=0',
                f'--fsize={output_mib * 1024**2}', '--'] + command
    start = time.monotonic()
    with Path(str(stem) + '.out').open('wb') as out, Path(str(stem) + '.err').open('wb') as err:
        p = subprocess.Popen(measured, stdin=stdin, stdout=out, stderr=err, env=env,
                             cwd=ROOT, start_new_session=True)
        try:
            code = p.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, signal.SIGKILL)
            p.wait()
            code = 'timeout'
    result = dict(command=command, exit=code, seconds=round(time.monotonic()-start, 4))
    usage = Path(str(stem) + '.usage').read_text().splitlines()
    if usage:
        m = re.fullmatch(r'([\d.]+) ([\d.]+) (\d+)', usage[-1])
        if m:
            result.update(user_seconds=float(m[1]), system_seconds=float(m[2]),
                          max_rss_kib=int(m[3]))
    if code:
        result['diagnostic'] = Path(str(stem) + '.err').read_text(errors='replace')[-6000:]
    return result


def catalog(root):
    rows = []
    for path in sorted((root/'Problems').glob('*/*.p')):
        if not any(c in path.name for c in '+-'):
            continue
        with path.open(errors='replace') as f:
            header = f.read(16000)
        spc = re.search(r'^% SPC\s*:\s*(CNF|FOF)_(\S+)', header, re.M)
        status = re.search(r'^%\s*Status\s*:\s*(\w+)', header, re.M)
        rating = re.search(r'^%\s*Rating\s*:\s*([\d.]+)', header, re.M)
        if spc and status and status[1] in ('Theorem', 'Unsatisfiable', 'ContradictoryAxioms'):
            rows.append(dict(path=str(path), language=spc[1], spc=spc[0],
                             status=status[1], domain=path.parent.name,
                             rating=float(rating[1]) if rating else None,
                             bytes=path.stat().st_size))
    return rows


def sample(rows, count, seed):
    rng = random.Random(seed)
    groups = defaultdict(list)
    for row in rows:
        groups[(row['language'], row['domain'])].append(row)
    for group in groups.values():
        rng.shuffle(group)
    keys = sorted(groups)
    chosen = []
    while keys and len(chosen) < count:
        for key in keys[:]:
            if len(chosen) >= count:
                break
            chosen.append(groups[key].pop())
            if not groups[key]:
                keys.remove(key)
    return chosen


def synthetic(directory):
    """Regenerate the small counterexample and independent scaling axes."""
    directory.mkdir(exist_ok=True)
    rows = []

    def save(name, text, language, axis, n):
        p = directory/(name+'.p')
        p.write_text(text)
        rows.append(dict(path=str(p), language=language, domain='synthetic',
                         axis=axis, n=n, bytes=p.stat().st_size))

    save('nimp-minimal+1', 'fof(a,axiom,~((p & q) => r)).\nfof(b,axiom,~p).\n',
         'FOF', 'negative-implication', 1)
    for n in [1, 8, 32, 128, 512, 2048, 4096, 8192, 16384]:
        save(f'premises-{n}-1', 'cnf(pos,axiom,p(a)).\ncnf(neg,axiom,~p(a)).\n' +
             ''.join(f'cnf(extra{i},axiom,q{i}(a)).\n' for i in range(n)),
             'CNF', 'premises', n)
    for n in [1, 4, 16, 64, 128, 256]:
        left, right = ('f('*n + x + ')'*n for x in ['a', 'b'])
        save(f'depth-{n}-1', f'cnf(eq,axiom,a=b).\ncnf(pos,axiom,p({left})).\n'
             f'cnf(neg,axiom,~p({right})).\n', 'CNF', 'depth', n)
    for n in [1, 4, 16, 64, 128, 256, 512, 1024]:
        save(f'width-{n}-1', 'cnf(pos,axiom,(' +
             '|'.join(f'p{i}(a)' for i in range(n)) + ')).\n' +
             ''.join(f'cnf(neg{i},axiom,~p{i}(a)).\n' for i in range(n)),
             'CNF', 'width', n)
    for n in [1, 4, 16, 17, 24, 31, 32, 33, 48, 64, 128, 256]:
        xs, aa = ','.join(f'X{i}' for i in range(n)), ','.join('a' for _ in range(n))
        save(f'arity-{n}-1', f'cnf(pos,axiom,p({xs})).\ncnf(neg,axiom,~p({aa})).\n',
             'CNF', 'arity', n)
    for n in [32, 64]:
        aa = ','.join('a' for _ in range(n))
        save(f'ground-arity-{n}-1', f'cnf(pos,axiom,p({aa})).\ncnf(neg,axiom,~p({aa})).\n',
             'CNF', 'ground-arity', n)
    for n in [1, 2, 3, 4, 8, 16, 32, 64]:
        vs = ','.join(v+str(i) for i in range(n) for v in ['X', 'Y'])
        quant = ''.join(f'! [X{i}] : ? [Y{i}] : ' for i in range(n))
        save(f'alternation-{n}+1', f'fof(pos,axiom,({quant}p({vs}))).\n'
             f'fof(neg,axiom,(! [{vs}] : ~p({vs}))).\n', 'FOF', 'alternation', n)
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('files', type=Path, nargs='*')
    ap.add_argument('--tptp', type=Path, default=Path.home()/'TPTP')
    ap.add_argument('--vampire', type=Path, default=Path.home()/'vampire/build/vampire')
    ap.add_argument('--isinglass', type=Path, default=Path.home()/'isinglass')
    ap.add_argument('--library-path', help='additional Vampire shared-library directory')
    ap.add_argument('--output', type=Path, required=True)
    ap.add_argument('--manifest', type=Path, help='reuse a saved selection.json')
    ap.add_argument('--synthetic', action='store_true', help='generate counterexample and scaling cases')
    ap.add_argument('--count', type=int, default=120)
    ap.add_argument('--seed', type=int, default=20261108)
    ap.add_argument('--max-rating', type=float, default=0.5)
    ap.add_argument('--max-bytes', type=int, default=40000)
    ap.add_argument('--avatar', choices=['on', 'off', 'both'], default='both')
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--solver-timeout', type=float, default=5)
    ap.add_argument('--isinglass-timeout', type=float, default=15)
    ap.add_argument('--replay-timeout', type=float, default=30)
    ap.add_argument('--memory-mib', type=int, default=2048)
    ap.add_argument('--output-mib', type=int, default=256,
                    help='maximum size of each output file; raw certificates may need more')
    ap.add_argument('--prover-option', action='append', default=[],
                    help='append a reconstruction option, e.g. --prover-option=--match-budget=67108864')
    args = ap.parse_args()
    if min(args.jobs, args.count, args.memory_mib, args.output_mib, args.solver_timeout,
           args.isinglass_timeout, args.replay_timeout) <= 0:
        ap.error('counts, memory, output allowance and timeouts must be positive')
    args.output = args.output.resolve()
    args.output.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    if args.library_path:
        env['LD_LIBRARY_PATH'] = args.library_path + ':' + env.get('LD_LIBRARY_PATH', '')
    if args.manifest:
        selected = json.loads(args.manifest.read_text())
    elif args.synthetic:
        selected = synthetic(args.output/'inputs')
    elif args.files:
        selected = [dict(path=str(p.resolve()), language='CNF' if '-' in p.name else 'FOF',
                         domain=p.parent.name, bytes=p.stat().st_size) for p in args.files]
    else:
        rows = catalog(args.tptp)
        eligible = [r for r in rows if r['bytes'] <= args.max_bytes and
                    r['rating'] is not None and r['rating'] <= args.max_rating]
        selected = sample(eligible, args.count, args.seed)
        (args.output/'catalog-summary.json').write_text(json.dumps(dict(
            refutations=len(rows), eligible=len(eligible),
            languages=dict(Counter(r['language'] for r in rows)),
            selected_languages=dict(Counter(r['language'] for r in selected)),
            selected_domains=dict(Counter(r['domain'] for r in selected))), indent=2)+'\n')
    names = [Path(row['path']).stem for row in selected]
    if len(names) != len(set(names)):
        ap.error('input basenames must be distinct (used as artifact directories)')
    (args.output/'selection.json').write_text(json.dumps(selected, indent=2)+'\n')
    axioms = args.output/'axioms.umd'
    subprocess.run([ROOT/'build-axioms', '--fragment', 'quantifiers', axioms], check=True,
                   capture_output=True)
    versions = {}
    for name, command in [('vampire', [str(args.vampire), '--version']),
                          ('prolog', ['swipl', '--version']),
                          ('isinglass', ['git', '-C', str(args.isinglass), 'rev-parse', 'HEAD']),
                          ('micromath', ['git', 'rev-parse', 'HEAD'])]:
        versions[name] = subprocess.check_output(command, env=env, text=True).strip()
    modes = ['off', 'on'] if args.avatar == 'both' else [args.avatar]

    def case(row, avatar):
        path = Path(row['path'])
        directory = args.output/(path.stem + '-avatar-' + avatar)
        directory.mkdir(exist_ok=True)
        result = dict(row, avatar=avatar, artifacts=str(directory))

        def stage(name, command, timeout, stdin=None):
            data = run(command, directory/name, timeout, env, args.memory_mib, stdin,
                       output_mib=args.output_mib)
            result[name] = data
            return data['exit'] == 0

        challenge = directory/'challenge.umd'
        # Import independently so a source restriction does not mask Isinglass coverage.
        imported = stage('import', [ROOT/'tptp/build-challenge', '--include', args.tptp,
                                   axioms, path, challenge], args.replay_timeout)
        stage('vampire', [args.vampire, '--proof', 'tptp', '--newcnf', 'off',
                         '--avatar', avatar, '--include', args.tptp,
                         '-t', str(args.solver_timeout), path], args.solver_timeout+2)
        tstp = directory/'vampire.out'
        text = tstp.read_text(errors='replace')
        statuses = re.findall(r'^% SZS status (\w+)', text, re.M)
        result['status'] = statuses[-1] if statuses else None
        result['tstp_bytes'] = tstp.stat().st_size
        result['vampire_steps'] = len(re.findall(r'^(?:cnf|fof|tff)\(', text, re.M))
        if result['status'] not in ('Theorem', 'Unsatisfiable', 'ContradictoryAxioms'):
            result['outcome'] = 'vampire-no-refutation'
            return result
        with tstp.open('rb') as source:
            exported = stage('isinglass', ['swipl', '-q', '-s', ROOT/'tptp/export-ir.pl',
                                          '--', args.isinglass], args.isinglass_timeout, source)
        if not exported:
            result['outcome'] = 'isinglass-timeout' if result['isinglass']['exit'] == 'timeout' else 'isinglass-failed'
            return result
        mir = directory/'isinglass.out'
        result['ir_steps'] = mir.read_text().count('\nir_step(')
        result['mir_bytes'] = mir.stat().st_size
        if not imported:
            result['outcome'] = 'micromath-import-failed'
            return result
        certificate = directory/'solution.ump'
        if not stage('replay', [ROOT/'tptp/prove-ir', challenge, mir, certificate, '--costs', *args.prover_option],
                     args.replay_timeout):
            result['outcome'] = 'micromath-timeout' if result['replay']['exit'] == 'timeout' else 'micromath-replay-failed'
            return result
        costs = (directory/'replay.err').read_text()
        result['kernel_steps'] = {key.lower(): int(value) for key, value in
                                  re.findall(r'(Preparation|Replay|Certificate): (\d+)', costs)}
        result['certificate_bytes'] = certificate.stat().st_size
        checked = stage('check', [ROOT/'check-solution', challenge, certificate], args.replay_timeout)
        result['outcome'] = 'checked' if checked and (directory/'check.out').read_text().strip() == 'challenge proven' else 'kernel-check-failed'
        return result

    report = dict(versions=versions,
                  options=json.loads(json.dumps(vars(args), default=str)), cases=[])
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures = [pool.submit(case, row, mode) for row in selected for mode in modes]
        for future in as_completed(futures):
            row = future.result()
            report['cases'].append(row)
            (Path(row['artifacts'])/'result.json').write_text(json.dumps(row, indent=2)+'\n')
            report['summary'] = dict(Counter(r['outcome'] for r in report['cases']))
            (args.output/'report.json').write_text(json.dumps(report, indent=2)+'\n')
            print(f"{len(report['cases']):4} {Path(row['path']).stem:20} AVATAR {row['avatar']:3} {row['outcome']}", flush=True)
    print(json.dumps(report['summary'], sort_keys=True))


if __name__ == '__main__':
    main()
