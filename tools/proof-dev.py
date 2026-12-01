#!/usr/bin/env python3
"""Build, replay and measure selected library challenges without temporary scripts."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shlex
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
FAMILIES = {
    'four-color-finitary': ('four-color-finitary', 'four-color-finitary'),
    'lists': ('list', 'lists'),
    'topology': ('jordan', 'topology'),
    'cardinals': ('cardinal', 'cardinals'),
    'arithmetic': ('arithmetic', 'arithmetic'),
    'sets': ('set-theory', 'set-theory'),
    'reals': ('real', 'reals'),
    'complex': ('complex', 'complex'),
    'rationals': ('rational', 'rationals'),
    'universes': ('universe', 'universes'),
}

def digest(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for block in iter(lambda: f.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()

def profile_rows(log):
    """Read generated-call accounting, never infer exported costs from scopes.

    Inclusive counts overlap (including recursive calls); exclusive counts
    partition the recorded operations. Keep labels intact, even with '|'.
    """
    rows = []
    for line in log.splitlines():
        match = re.fullmatch(r'PROFILE (.*) \| ' + r'(\d+) ' * 8 + r'(\d+)', line)
        if match:
            values = list(map(int, match.groups()[1:]))
            rows.append(dict(zip(['name', 'calls', 'inclusive', 'exclusive',
                                  'define', 'proj1', 'proj2', 'refl', 'sub1', 'sub2'],
                                 [match[1]] + values)))
    return rows


def named_costs(log, generated):
    """Disjoint generated-call accounting at named getter build boundaries."""
    rows, totals = [], []
    for line in log.splitlines():
        m = re.fullmatch(r'LEMMA ([0-9a-f]+) \| (\d+) (\d+) (\d+) (\d+) (\d+) ([01])', line)
        if m:
            rows.append(dict(zip(['key', 'built', 'loaded', 'reused', 'inclusive', 'own', 'target'],
                [bytes.fromhex(m[1]).decode('utf-8', errors='replace')] + list(map(int, m.groups()[1:])))))
        m = re.fullmatch(r'NAMED-COST (\d+) (\d+) (\d+)', line)
        if m:
            totals.append(dict(zip(['preparation', 'target', 'outside'], map(int, m.groups()))))
    if len(totals) != 1:
        raise RuntimeError('missing or repeated named-lemma accounting (rebuild the prover)')
    total = totals[0]
    if (sum(total.values()) != generated or
        sum(r['own'] for r in rows if r['target']) != total['target'] or
        sum(r['own'] for r in rows if not r['target']) != total['preparation'] or
        any(r['own'] > r['inclusive'] for r in rows)):
        raise RuntimeError('inconsistent named-lemma kernel-call accounting')
    return dict(total, lemmas=rows)


def main():
    if len(sys.argv)>1 and sys.argv[1]=='inspect':
        from proof_inspect import main as inspect_main
        return inspect_main(sys.argv[2:], FAMILIES)
    if len(sys.argv)>1 and sys.argv[1]=='retry':
        from proof_retry import main as retry_main
        return retry_main(sys.argv[2:])
    if len(sys.argv)>1 and sys.argv[1] in ('report', 'tokens'):
        from proof_report import main as report_main
        return report_main(sys.argv[2:], tokens=sys.argv[1]=='tokens')
    if len(sys.argv)>1 and sys.argv[1]=='latest':
        from proof_retention import latest
        return latest(sys.argv[2:])
    if len(sys.argv)>1 and sys.argv[1]=='prune':
        from proof_retention import main as prune_main
        return prune_main(sys.argv[2:])
    if len(sys.argv)>1 and sys.argv[1]=='compare':
        from proof_compare import main as compare_main
        return compare_main(sys.argv[2:])
    p = argparse.ArgumentParser(description=__doc__, epilog='Inspect one theorem: proof-dev.py inspect FAMILY CHALLENGE; retention: proof-dev.py prune [ROOT]; saved runs: proof-dev.py report DIR; proof-dev.py compare BEFORE AFTER [--json]; proof-dev.py tokens DIR --help')
    p.add_argument('family', choices=FAMILIES)
    p.add_argument('challenges', nargs='+')
    p.add_argument('--state', type=Path, help='initial developed theory; each result extends it')
    p.add_argument('--base', type=Path, help='axioms used for fresh verification')
    p.add_argument('--fragment', choices=['bool','context','equality','quantifiers','finitary','universes'])
    p.add_argument('--universes', default='1')
    p.add_argument('--mode', choices=['quick','verify'], default='quick', help='quick: checked continuation; verify: also fresh and saved-result reuse')
    p.add_argument('--output', type=Path, help='new artifact directory (must not already exist)')
    p.add_argument('--jobs', type=int, default=2)
    p.add_argument('--timeout', type=float, default=300, help='seconds per command')
    p.add_argument('--debug', action='store_true', help='build selected proof family with -O0 -g3; core libraries remain optimized')
    p.add_argument('--no-build', action='store_true', help='use existing binaries; compiler flags then unknown')
    p.add_argument('--profile', action='store_true')
    p.add_argument('--no-cache', action='store_true', help='disable temporary proof caches for the selected proofs')
    p.add_argument('--no-recipes', action='store_true', help='disable proof recipes for the selected proofs')
    p.add_argument('--prepare', action='append', default=[], metavar='FAMILY:CHALLENGE',
                   help='prove and check a prerequisite first, with normal caches; repeat in dependency order')
    p.add_argument('--keep-artifacts', action='store_true', help='pin this run against automatic cleanup; otherwise retain two checkpoints per family in build/proof-dev')
    p.add_argument('--verbose', action='store_true', help='show each command and detailed named costs; default prints checked results only')
    a = p.parse_args()
    if a.jobs < 1 or a.timeout <= 0:
        p.error('jobs and timeout must be positive')
    if a.debug and a.no_build:
        p.error('--debug requires a build')
    if any(not re.fullmatch(r'[a-z0-9][a-z0-9-]*', n) for n in a.challenges):
        p.error('challenge identifiers must contain lowercase letters, digits and hyphens')
    if len(set(a.challenges)) != len(a.challenges):
        p.error('duplicate challenge identifiers')
    preparations=[]
    for item in a.prepare:
        family, sep, name=item.partition(':')
        if not sep or family not in FAMILIES or not re.fullmatch(r'[a-z0-9][a-z0-9-]*',name):
            p.error('--prepare requires a known FAMILY:CHALLENGE')
        preparations.append((family,name))
    for name in ('state','base'):
        value = getattr(a, name)
        if value:
            value = value.resolve()
            if not value.is_file(): p.error(f'{name} file not found: {value}')
            setattr(a, name, value)
    out = (a.output or ROOT / 'build' / 'proof-dev' / str(time.time_ns())).resolve()
    from proof_retention import DEFAULT_ROOT, retention_lock, run_lease, prune
    # Register input protection atomically with respect to other runners' pruning.
    registration = retention_lock(out.parent)
    registration.__enter__()
    try:
        out.mkdir(parents=True, exist_ok=False)
        lease = run_lease(out)
        if a.keep_artifacts:
            (out / '.keep-artifacts').touch()
    except OSError as error:
        registration.__exit__(None, None, None)
        p.error(str(error))
    report = {'schema': 2, 'proof_options': {'profile': a.profile}, 'family': a.family, 'mode': a.mode, 'status': 'running',
              'challenges': a.challenges,
              'commands': [], 'results': [], 'started_unix': time.time(),
              'build': 'existing binaries' if a.no_build else ('debug selected proof family' if a.debug else 'optimized incremental build')}
    report['artifacts'] = {'policy': 'all' if a.keep_artifacts else 'final-state', 'removed': []}
    proof_flags=[flag for flag,on in [('--no-cache',a.no_cache),('--no-recipes',a.no_recipes)] if on]
    report['proof_options']['flags']=proof_flags
    report['preparations']=[]
    for key in ('MICROMATH_FOL_STEP_LIMIT', 'MICROMATH_FOL_UNFOLD_LIMIT'):
        if key in os.environ:
            report['proof_options'][key] = os.environ[key]
    def save():
        tmp = out / 'report.json.tmp'
        tmp.write_text(json.dumps(report, indent=2) + '\n')
        tmp.replace(out / 'report.json')
    def retire(*paths):
        # Only outputs explicitly produced by this run, never supplied inputs.
        if a.keep_artifacts:
            return
        for path in paths:
            if path.parent != out or path.suffix not in ('.umd', '.ump'):
                raise RuntimeError(f'refusing to prune an external artifact: {path}')
            if path.exists():
                size = path.stat().st_size
                path.unlink()
                report['artifacts']['removed'].append({'path': path.name, 'bytes': size})
        save()
    def run(label, argv):
        record = {'label': label, 'argv': list(map(str,argv))}
        report['commands'].append(record)
        index = len(report['commands'])
        log = out / f'{index:03}-{label}.log'
        record['log'] = log.name
        start = time.monotonic(); before = resource.getrusage(resource.RUSAGE_CHILDREN)
        if a.verbose: print(label, flush=True)
        save()  # Expose the active command even during a long compilation.
        try:
            with log.open('wb') as stream:
                # A new session lets timeout cleanup include compiler grandchildren.
                proc = subprocess.Popen(record['argv'], cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT,
                                        start_new_session=True)
                try: code = proc.wait(timeout=a.timeout)
                except (subprocess.TimeoutExpired, KeyboardInterrupt):
                    import signal
                    os.killpg(proc.pid, signal.SIGKILL); proc.wait()
                    raise
            record['returncode'] = code
            if code: raise RuntimeError(f'{label} failed ({code}); see {log}')
        finally:
            after = resource.getrusage(resource.RUSAGE_CHILDREN)
            record['wall_seconds'] = time.monotonic() - start
            record['cpu_seconds'] = after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime
            save()
        return log
    def prove(label, source, proof, saved=None, *, executable=None, flags=None, family=None, challenge_name=None):
        executable=executable or prover
        flags=proof_flags if flags is None else flags
        args = [str(ROOT / executable), source, proof, *flags]
        if saved: args += ['--save-state', saved]
        if a.profile: args += ['--profile']
        report['retry']={'family':family or a.family,'challenge':challenge_name or label,
                         'state':str(source),'input_sha256':digest(source),
                         'base':report['base']['path'],'flags':flags,'profile':a.profile}
        log = run(label, args)
        timing = {k: report['commands'][-1][k] for k in ('wall_seconds', 'cpu_seconds')}
        contents = log.read_text(errors='replace')
        match = re.search(r'Exported (\d+) of (\d+) kernel steps', contents)
        if not match: raise RuntimeError(f'missing proof counters: {log}')
        checked = run(label + '-check', [str(ROOT/'check-solution'), source, proof])
        if checked.read_text().strip() != 'challenge proven':
            raise RuntimeError(f'checker did not report challenge proven: {checked}')
        print(f'{label}: checked; {match[1]} exported / {match[2]} generated; {proof.stat().st_size} bytes', flush=True)
        result = {'exported': int(match[1]), 'generated': int(match[2]), 'bytes': proof.stat().st_size,
                'input_sha256': digest(source), 'proof_sha256': digest(proof), 'log': log.name,
                'independently_checked': True, **timing}
        if a.profile:
            result['profile'] = profile_rows(contents)
            if not result['profile'] or sum(r['exclusive'] for r in result['profile']) != result['generated']:
                raise RuntimeError(f'profile does not account for generated kernel calls: {log}')
            result['named_costs'] = named_costs(contents, result['generated'])
            costs = result['named_costs']
            if a.verbose: print(f"  generated calls: {costs['preparation']} named prerequisite preparation / "
                  f"{costs['target']} selected theorem (excluding nested named builds) / "
                  f"{costs['outside']} outside named builds", flush=True)
            rows = costs['lemmas']
            if a.verbose: print(f"  named lemmas: {sum(r['built']>0 for r in rows)} built, "
                  f"{sum(r['loaded']>0 for r in rows)} retrieved from state, "
                  f"{sum(r['reused']>0 for r in rows)} reused in this run", flush=True)
            for row in sorted((r for r in rows if not r['target'] and r['own']),
                              key=lambda r: (-r['own'], r['key']))[:5]:
                if a.verbose: print(f"    {row['own']} own / {row['inclusive']} inclusive: {row['key']}", flush=True)
        report.pop('retry',None)
        return result
    if a.state:
        report['initial_state'] = {'path': str(a.state)}
    if a.base:
        report['base'] = {'path': str(a.base)}
    try:
        save()
    finally:
        registration.__exit__(None, None, None)
    builder_name, prover_name = FAMILIES[a.family]
    builder = 'definitions/build-' + builder_name + '-challenge'
    prover = 'prover/prove-' + prover_name
    try:
        if not a.no_build:
            # Make tracks configuration changes; unchanged runs do not rebuild.
            run('build', ['make', f'-j{a.jobs}', 'CFLAGS=-O2 -g -Wall -Wextra',
                          'PROOF_DEBUG=' + (a.family if a.debug else ''),
                          'build-axioms', builder, prover, 'check-solution',
                          *dict.fromkeys(target for f,_ in preparations for target in
                            ('definitions/build-'+FAMILIES[f][0]+'-challenge','prover/prove-'+FAMILIES[f][1]))])
        if not a.no_build:
            # Also record flags on no-op builds, whose logs contain no compiler command.
            report['compile_configuration'] = {
                key: dict(zip(['compiler', 'cppflags', 'cflags'],
                              (ROOT / 'build' / stamp).read_text().splitlines()))
                for key, stamp in [('base', '.compile-flags'),
                                   ('proof_family', '.proof-flags-' + a.family)]}
        report['binaries'] = {n: digest(ROOT/n) for n in [builder,prover,'check-solution']}
        base = a.base
        if base is None:
            base = out/'base.umd'
            fragment = a.fragment or ('universes' if a.family in ['topology','reals','complex','universes'] else 'finitary')
            args = [str(ROOT/'build-axioms'), '--fragment', fragment]
            if fragment == 'universes': args += ['--universes', a.universes]
            run('axioms', args + [base])
        report['base'] = {'path': str(base), 'sha256': digest(base)}
        state = a.state or base
        report['initial_state'] = {'path': str(state), 'sha256': digest(state)}
        for i,(family,name) in enumerate(preparations):
            label=f'prepare-{i+1}-{family}-{name}'
            challenge,proof,saved=[out/(label+s) for s in ['.umd','.ump','-theory.umd']]
            pb,pp=FAMILIES[family]
            run(label+'-build',[str(ROOT/'definitions'/('build-'+pb+'-challenge')),name,state,challenge])
            result=prove(label,challenge,proof,saved,executable='prover/prove-'+pp,
                         flags=[],family=family,challenge_name=name)
            report['preparations'].append({'family':family,'challenge':name,'proof':result})
            previous=state;state=saved;report['latest_checked_state']=str(state);save()
            retire(challenge,proof)
            if previous.parent==out and previous!=base:retire(previous)
        for n in a.challenges:
            challenge, proof, saved = [out/(n+s) for s in ['.umd','.ump','-theory.umd']]
            run(n+'-build', [str(ROOT/builder), n, state, challenge])
            result = {'challenge': n, 'continuation': prove(n, challenge, proof, saved,challenge_name=n)}
            report['results'].append(result); save()
            retire(challenge, proof)
            if a.mode == 'verify':
                result['reuse'] = prove(n+'-reuse', saved, out/(n+'-reuse.ump'),challenge_name=n)
                retire(out/(n+'-reuse.ump'))
                fresh = out/(n+'-fresh.umd')
                run(n+'-fresh-build', [str(ROOT/builder), n, base, fresh])
                result['fresh'] = prove(n+'-fresh', fresh, out/(n+'-fresh.ump'),challenge_name=n)
                retire(fresh, out/(n+'-fresh.ump'))
            previous = state
            state = saved
            report['latest_checked_state'] = str(state)
            save()
            if previous.parent == out and previous != base:
                retire(previous)
        report['status'] = 'passed'; report['final_state'] = str(state)
    except (OSError, RuntimeError, subprocess.TimeoutExpired, KeyboardInterrupt) as error:
        report['status'] = 'failed'; report['error'] = str(error) or 'interrupted'
        print(report['error'], file=sys.stderr)
        from proof_report import failure_excerpt
        print(failure_excerpt(out, report), file=sys.stderr)
        if report.get('retry'):
            print('Retry this proof: '+shlex.join(['python3','tools/proof-dev.py','retry',str(out)]),file=sys.stderr)
    finally:
        report['finished_unix'] = time.time(); save()
        lease.close()
        if out.parent == DEFAULT_ROOT.resolve():
            stats = prune(keep=[v for v in (a.state, a.base) if v])
            if a.verbose:
                print(f"Retention reclaimed {stats['bytes']/2**20:.1f} MiB", flush=True)
        print(f'Report: {out / "report.json"}', flush=True)
    return 0 if report['status'] == 'passed' else 1

if __name__ == '__main__':
    sys.exit(main())
