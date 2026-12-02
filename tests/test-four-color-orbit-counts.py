#!/usr/bin/env python3
"""Bounded orbit counts from checked indexed tables and a proved adapter."""
import copy
import importlib.util
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'build/four-color'


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


catalog = module('catalog_test', ROOT/'tests/test-four-color-catalog-extraction.py')
probe = catalog.probe
source = module('source_input', ROOT/'prover/four-color/experiment/structure-input.py')

SECONDS = int(os.getenv('UM4CT_PROOF_SECONDS', '180'))
MEMORY_MIB = int(os.getenv('UM4CT_PROOF_MEMORY_MIB', '2800'))

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_MIB*1024**2,)*2)
    resource.setrlimit(resource.RLIMIT_FSIZE, (1024**3,)*2)
    resource.setrlimit(resource.RLIMIT_CORE, (0,0))

def checked_run(command, **kwargs):
    result = subprocess.run(list(map(str, command)), capture_output=True, timeout=SECONDS,
                            preexec_fn=limits, **kwargs)
    if result.returncode:
        raise RuntimeError((command[0], result.returncode, result.stdout[-1000:], result.stderr[-2500:]))
    return result

def main():
    env = dict(os.environ)
    for name in (*catalog.archive.FLAGS, *('INTERVAL_FACTS QUIZ_KEYS PREDICATE_GUARDS '
            'RUN_BOXES ROOT_FACTS BLOCK_PRUNING MODEL_GEOMETRY REFLEXIVE_BOXES '
            'PARAMETRIC_COUNTS ROOT_CREDIT SPARSE_SUBSETS SIGNED_COUNTS '
            'GUARDED_SCALAR FACE_RADIUS ALIGNMENT_READERS FUSED_PRUNING').split()):
        env['UM4CT_'+name] = '1'
    for key in ('UM4CT_ORBIT_COUNTS', 'UM4CT_VERIFY_ORBIT_COUNTS', 'UM4CT_SORTED_INDEX_COUNTS'):
        env.pop(key, None)
    env['UM4CT_KERNEL_CALL_BUDGET'] = '6000000'
    env['UM4CT_ORBIT_COUNTS'] = '0'
    first = catalog.read('scalar-degree7-branch-credit.txt')
    second = catalog.read('scalar-degree7-table-second.txt')
    reports = {}
    with tempfile.TemporaryDirectory(prefix='orbit-count-', dir=BASE) as tmp:
        d = Path(tmp)

        def checked(prefix, raw=False):
            dump, proof = prefix.with_suffix('.umd'), prefix.with_suffix('.ump')
            shutil.copyfile(dump, d/'challenge.umd')
            for command in ([ROOT/'check-solution', dump, '-'], [BASE/'independent-check']):
                if raw:
                    unzip = subprocess.Popen(['gzip', '-dc', str(proof)+'.gz'], stdout=subprocess.PIPE,
                                             stderr=subprocess.PIPE, preexec_fn=limits)
                    stream = unzip.stdout
                else:
                    stream = proof.open('rb')
                try:
                    assert b'challenge proven' in checked_run(command, stdin=stream, cwd=d).stdout
                    stream.close()
                    if raw:
                        _, error = unzip.communicate(timeout=SECONDS)
                        assert unzip.returncode == 0, error
                finally:
                    stream.close()
                    if raw and unzip.poll() is None:
                        unzip.kill()
                        unzip.communicate()

        def run(name, cases, prime=None, raw=False):
            inp, prefix = d/'input', d/name
            probe.gb.write(inp, cases)
            command = [BASE/'guarded-bound-certificate', '--semantic', '--indexed-sources']
            if prime is not None:
                probe.gb.write(d/'prime', [prime])
                command += ['--reuse-bound', d/'prime']
            if raw:
                command += ['--raw']
                os.mkfifo(prefix.with_suffix('.ump'))
                with Path(str(prefix)+'.ump.gz').open('wb') as stream:
                    zipper = subprocess.Popen(['sh', '-c', 'exec gzip -1c < "$1"',
                        'read-proof', str(prefix.with_suffix('.ump'))], stdout=stream,
                        stderr=subprocess.PIPE, preexec_fn=limits)
                    try:
                        checked_run([*command, inp, prefix], env=env)
                        _, error = zipper.communicate(timeout=SECONDS)
                        assert zipper.returncode == 0, error
                    finally:
                        if zipper.poll() is None:
                            zipper.kill()
                            zipper.communicate()
            else:
                checked_run([*command, inp, prefix], env=env)
            checked(prefix, raw)
            report = json.loads(prefix.with_suffix('.json').read_text())
            report.update(json.loads(prefix.with_suffix('.resources.json').read_text()))
            if raw:
                report['compressed_bytes'] = Path(str(prefix)+'.ump.gz').stat().st_size
                assert report['exported'] == report['generated'] + 6
            else:
                report['bytes'] = prefix.with_suffix('.ump').stat().st_size
            for suffix, key in (('.sources.json', 'sources'), ('.orbit-counts.json', 'orbit_counts'),
                                ('.reuse.json', 'recording')):
                path = prefix.with_suffix(suffix)
                if path.exists():
                    report[key] = json.loads(path.read_text())
            reports[name] = report
            prefix.with_suffix('.umd').unlink()
            prefix.with_suffix('.ump').unlink()
            if raw:
                Path(str(prefix)+'.ump.gz').unlink()
            return report

        before = run('control-single', [first])
        pair_before = run('control-two', [first, second])
        env['UM4CT_ORBIT_COUNTS'] = '1'
        after = run('orbit-single', [first])
        pair_after = run('orbit-two', [first, second])
        for a, b in ((before, after), (pair_before, pair_after)):
            a_calls=a['generated']-a['schema_preparation']
            b_calls=b['generated']-b['schema_preparation']
            assert b_calls < a_calls, (a_calls,b_calls)
            assert b['sources']['structural_calls'] < a['sources']['structural_calls']
            assert b['orbit_counts']['queries'] > 0
            assert b['admissions'] == a['admissions']
            assert b['proved_schemas'] == a['proved_schemas'] + 1
        del env['UM4CT_ORBIT_COUNTS']
        default = run('default-single', [first])
        for key in ('generated', 'exported', 'bytes'):
            assert default[key] == after[key]
        env['UM4CT_ORBIT_COUNTS'] = '1'
        run('new-evaluator', [second], prime=first)
        env['UM4CT_VERIFY_ORBIT_COUNTS'] = '1'
        diagnostic = run('raw-reference', [first], raw=True)
        assert diagnostic['orbit_counts']['verified'] == diagnostic['orbit_counts']['queries'] > 0
        del env['UM4CT_VERIFY_ORBIT_COUNTS']

        # The native shortcut must not trust an incorrect position certificate.
        words = (ROOT/'prover/four-color/data/cf001.config').read_text().split()
        n = int(words[2])
        graph = source.source.maps.configuration(words[3+n:-1], list(map(int, words[3:3+n])), with_map=True)
        fields = source.orbit_witnesses(source.witnesses(graph))
        for field in (20, 21):
            bad = copy.deepcopy(fields)
            bad[field][0] = len(fields[0]) + 1
            source.write(d/'bad', bad)
            rejected = subprocess.run([BASE/'structure-certificate', d/'bad', d/'rejected',
                '--indexed-orbits'], env=env, capture_output=True, timeout=SECONDS, preexec_fn=limits)
            assert rejected.returncode and b'orbit count table prerequisite rejected' in rejected.stderr
        # Full sorted encodings retain their old query route automatically.
        del env['UM4CT_ORBIT_COUNTS']
        source.write(d/'input', fields)
        prefix = d/'sorted-default'
        checked_run([BASE/'structure-certificate', d/'input', prefix, '--indexed-orbits'], env=env)
        checked(prefix)
        assert not prefix.with_suffix('.orbit-counts.json').exists()
        assert 'orbit-count ' not in prefix.with_suffix('.assumptions').read_text()
    path = BASE/'orbit-count-regression.json'
    path.write_text(json.dumps(dict(scope=__doc__, reports=reports,
        rejected=['invalid node position', 'invalid face position']), indent=2)+'\n')
    print(path)


if __name__ == '__main__':
    main()
