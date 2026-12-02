"""Check the ordinary topological base and a bounded checkpointed application."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'build/four-color'
EXPERIMENT = ROOT / 'prover/four-color/experiment'


def module(name):
    spec = importlib.util.spec_from_file_location(name, EXPERIMENT / (name + '.py'))
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def run(*args, check=True):
    return subprocess.run(args, check=check, capture_output=True, timeout=60, cwd=ROOT)


def checked_base(root):
    fixtures = ROOT / 'definitions/build-jordan-challenge'
    builder = ROOT / 'definitions/four-color/build-challenge'
    axioms = root / 'one.umd'
    public = root / 'public.umd'
    conditional = root / 'conditional.umd'
    run(ROOT / 'build-axioms', '--universes', '1', axioms)
    run(builder, 'four-color', axioms, public)
    run(builder, '--audit-topological', public)
    run(fixtures, 'four-color-from-combinatorial', axioms, conditional)
    count = len([line for line in run(ROOT / 'print-dump', '--named', public).stdout.splitlines()
                 if line.startswith(b'axiom ')])
    assert count == 52

    two = root / 'two.umd'
    wrong_fragment = root / 'wrong-fragment.umd'
    run(ROOT / 'build-axioms', '--universes', '2', two)
    run(builder, 'four-color', two, wrong_fragment)
    raw = public.read_bytes()
    assert raw[:8] == b'MiMATH\x00\x04'
    slots, = struct.unpack_from('<Q', raw, 16)
    end = 24 + 32 * slots
    truth, _, selected = struct.unpack_from('<3Q', raw, end)
    extra = struct.pack('<4Q', truth, selected, 0, 1)
    augmented = root / 'augmented.umd'
    augmented.write_bytes(raw[:16] + struct.pack('<Q', slots + 1) + raw[24:end] + extra + raw[end:])
    for rejected in (conditional, wrong_fragment, augmented):
        assert run(builder, '--audit-topological', rejected, check=False).returncode
        assert run(BASE / 'flip-certificate', '--batch-exclusions', '/dev/null', root / 'reject',
                   '--target', 'topological', '--challenge', rejected, '--prefix-only', check=False).returncode
    run(BASE / 'flip-certificate', '--batch-exclusions', '/dev/null', root / 'prefix',
        '--target', 'topological', '--challenge', public, '--prefix-only')
    assert (root / 'prefix.umd').read_bytes() == raw
    return conditional


def reject_stage_prefix(directory, snapshot, identity, root):
    link = root / 'challenge.umd'
    if not link.exists():
        link.symlink_to(snapshot)
    for command in ([ROOT / 'check-solution', snapshot, '-'], [BASE / 'independent-check']):
        journal = module('checkpoint-journal').Journal(directory, resume=True, identity=identity)
        try:
            with subprocess.Popen(command, cwd=root, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT) as checker:
                try:
                    for block in journal.replay():
                        checker.stdin.write(block)
                    checker.stdin.close()
                except BrokenPipeError:
                    pass
                message = checker.stdout.read()
                assert checker.wait(timeout=60) and b'challenge proven' not in message
        finally:
            journal.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inputs', type=Path, help='existing prepared cf001 cache entry')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='m9-topological-replay-') as name:
        root = Path(name)
        conditional = checked_base(root)
        if args.inputs:
            inputs = args.inputs.resolve()
        else:
            cache = root / 'inputs'
            run(sys.executable, EXPERIMENT / 'diagram-batch.py', '--prepare-inputs-only',
                '--configurations', 'cf001', '--input-cache', cache, '--output', root / 'prepare')
            inputs = next(cache.glob('*/cf001'))
            assert not (root / 'prepare/challenge.umd').exists()
        manifest = root / 'manifest'
        manifest.write_text(' '.join(str(inputs / part) for part in ('witness', 'diagram', 'lrat', 'structure')) + '\n')
        stream = module('stream-check')
        journal = root / 'journal'
        exporter = BASE / 'flip-certificate'
        env = dict(module('bound-options').signed_environment(integrated=True, native_only=True),
                   MM4CT_COLLECT_TEMPORARIES='1', MICROMATH_PROOF_WINDOW_STEPS='262144',
                   MICROMATH_PROOF_WINDOW_FACTS='262144')
        digest = module('input-cache').digest
        identity = dict(target='topological-fixture', fragment='universes:1', challenge_sha256=digest(conditional),
                        producer_sha256=digest(exporter), manifest_sha256=hashlib.sha256(manifest.read_bytes()).hexdigest(),
                        window=262144, facts='262144')
        phases = {}

        def replay(label, *, resume=False, stop=None):
            output = root / label
            output.mkdir()
            prefix = output / 'proof'
            command = [exporter, '--batch-exclusions', manifest, prefix, '--raw', '--target', 'topological',
                       '--challenge', conditional, '--exclusion-fixture', inputs / 'structure']
            settings = env if stop is None else dict(env, MM4CT_STOP_AFTER_CHECKPOINT=str(stop))
            try:
                result = stream.run(command, prefix, output, 4096, 180, env=settings,
                                    checkpoint_dir=journal, resume=resume, identity=identity)
            except RuntimeError as error:
                if stop is not None and 'batch failed (75)' in str(error):
                    resources = json.loads((output / 'stream-resources.json').read_text())
                    phases[label] = resources['processes']['batch']
                    return
                print((output / 'batch.log').read_text()[-5000:], file=sys.stderr)
                raise
            assert stop is None, 'checkpoint stop was ignored'
            producer = json.loads(prefix.with_suffix('.json').read_text())
            assert producer['admissions'] == 0 and not Path(str(prefix) + '.fixed-assumptions').read_bytes()
            assert prefix.with_suffix('.umd').read_bytes() == conditional.read_bytes()
            return dict(result, generated=producer['generated'], exported=producer['exported'], slots=producer['slots'])

        replay('stop', stop=1)
        assert json.loads((journal / 'latest.json').read_text())['stage'] == 1
        replay('resume-to-final', resume=True, stop=10)
        assert json.loads((journal / 'latest.json').read_text())['stage'] == 10
        reject_stage_prefix(journal, conditional, identity, root)
        result = replay('resume', resume=True)
        assert result['resumed_stage'] == 10 and result['certificate_bytes'] > result['replayed_certificate_bytes'] > 0
        proof = root / 'four-color.ump'
        extracted = module('extract-proof').extract(journal, proof)
        assert extracted['sha256'] == result['certificate_sha256']
        assert proof.stat().st_size == result['certificate_bytes']
        assert b'challenge proven' in run(ROOT / 'check-solution', conditional, proof).stdout
        with proof.open('rb') as stream:
            independent = subprocess.run([BASE / 'independent-check'], cwd=root, stdin=stream,
                                         capture_output=True, check=True, timeout=60)
        assert b'challenge proven' in independent.stdout
        result['producer_phases'] = dict(phases, resume=result['resources'])
        (BASE / 'm9-topological-fixture.json').write_text(json.dumps(result, indent=2) + '\n')
    print('Both C checkers accepted the resumed stream and standalone .ump and rejected the missing tail.')


if __name__ == '__main__':
    main()
