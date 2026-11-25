#!/usr/bin/env python3
"""Bounded, independently replayed count-preserving sorted-view experiment."""
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / 'prover/four-color/experiment'


def module(name):
    spec = importlib.util.spec_from_file_location(name, HERE / (name + '.py'))
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


source = module('structure-input')
probe = module('bound-sat-probe')  # 20 seconds, 1 GiB, 32 MiB per subprocess


def main():
    reports = []
    base = ROOT / 'build/four-color'
    report_path = Path(os.environ.get('MM4CT_TEST_REPORT', str(base / 'rearrangement-regression.json')))
    with tempfile.TemporaryDirectory(prefix='rearrangement-', dir=base) as tmp:
        d = Path(tmp)
        for name in ('cf001', 'cf110', 'cf328'):
            words = (ROOT / 'prover/four-color/data' / (name + '.config')).read_text().split()
            n = int(words[2])
            graph = source.source.maps.configuration(
                words[3+n:-1], list(map(int, words[3:3+n])), with_map=True)
            fields = source.orbit_witnesses(source.sparse_witnesses(source.witnesses(graph)))
            source.write(d / 'input', fields)
            for mode in ('permutation', 'rearranged', 'indexed-cover'):
                print(name, mode, flush=True)
                env = dict(os.environ, MM4CT_KERNEL_CALL_BUDGET='6000000')
                for key in ('MM4CT_REARRANGED_VIEWS', 'MM4CT_INDEXED_COVER', 'MM4CT_NO_SORTED_VIEWS',
                            'MM4CT_SCAN_SORTED', 'MM4CT_SCAN_ORDERED'):
                    env.pop(key, None)
                if mode == 'rearranged':
                    env['MM4CT_REARRANGED_VIEWS'] = '1'
                if mode == 'indexed-cover':
                    env['MM4CT_INDEXED_COVER'] = '1'
                prefix = d / 'case'
                command = [base / 'structure-certificate', d / 'input', prefix,
                           '--indexed-orbits']
                probe.run(command, env=env)
                dump, proof = prefix.with_suffix('.umd'), prefix.with_suffix('.ump')
                assert b'challenge proven' in probe.run(
                    [ROOT / 'check-solution', dump, proof]).stdout
                shutil.copyfile(dump, d / 'challenge.umd')
                with proof.open('rb') as stream:
                    assert b'challenge proven' in probe.run(
                        [base / 'independent-check'], stdin=stream, cwd=d).stdout
                report = json.loads(prefix.with_suffix('.json').read_text())
                reports.append(dict(name=name, mode=mode,
                                    generated=report['generated'],
                                    exported=report['exported'], bytes=proof.stat().st_size,
                                    preparation=report['schema_preparation'],
                                    evaluation=report['evaluation_calls'],
                                    seconds=report['seconds'], slots=report['slots'],
                                    sorting=json.loads(prefix.with_suffix('.direct.json').read_text())['sorted_view_preparation']))
                proof.unlink()
                dump.unlink()
        report_path.write_text(json.dumps(reports, indent=2) + '\n')
        # Raw replay retains every diagnostic fact, including unused ones:
        # multiplicities, both intersection orientations, numeric/edge/name
        # keys, cons/concat layouts, cache hits, range ends and uneven trees.
        # The shared library alone makes raw output exceed the artifact limit;
        # stream it into gzip, never accumulating the uncompressed certificate.
        env.pop('MM4CT_REARRANGED_VIEWS', None)
        env['MM4CT_INDEXED_COVER'] = '1'
        command += ['--with-encoding', '--lookup-benchmark', '16']
        os.mkfifo(proof)
        compressed = d / 'diagnostic.ump.gz'
        with compressed.open('wb') as stream:
            zipper = subprocess.Popen(['sh', '-c', 'exec gzip -1c < "$1"',
                                       'read-proof', str(proof)], stdout=stream,
                                      stderr=subprocess.PIPE, preexec_fn=probe.limits)
            try:
                probe.run(command, env=env)
                _, error = zipper.communicate(timeout=20)
                assert zipper.returncode == 0, error
            finally:
                if zipper.poll() is None:
                    zipper.kill()
                    zipper.communicate()
        shutil.copyfile(dump, d / 'challenge.umd')
        for checker in ([ROOT / 'check-solution', dump, '-'],
                        [base / 'independent-check']):
            unzip = subprocess.Popen(['gzip', '-dc', str(compressed)], stdout=subprocess.PIPE,
                                     stderr=subprocess.PIPE, preexec_fn=probe.limits)
            try:
                assert b'challenge proven' in probe.run(checker, stdin=unzip.stdout, cwd=d).stdout
                unzip.stdout.close()
                _, error = unzip.communicate(timeout=20)
                assert unzip.returncode == 0, error
            finally:
                if unzip.poll() is None:
                    unzip.kill()
                    unzip.communicate()
        report = json.loads(prefix.with_suffix('.json').read_text())
        assert report['exported'] == report['generated'] + 6
        reports.append(dict(name='raw-diagnostics-cf328', mode='indexed-cover',
                            generated=report['generated'], exported=report['exported'],
                            compressed_bytes=compressed.stat().st_size))
    report_path.write_text(json.dumps(reports, indent=2) + '\n')
    print(json.dumps(reports, indent=2))


if __name__ == '__main__':
    main()
