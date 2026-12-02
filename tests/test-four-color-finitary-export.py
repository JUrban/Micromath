"""Replay a real configuration from a clean finitary challenge, with restarts."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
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


def require_rejection(check, text):
    try:
        check()
    except (ValueError, RuntimeError) as error:
        assert text in str(error), error
    else:
        raise AssertionError('expected rejection: ' + text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inputs', type=Path, help='existing cache entry for cf001')
    parser.add_argument('--degree-inputs', type=Path, help='cache directory containing cf001, cf002, cf003 and cf005')
    parser.add_argument('--uniform-inputs', type=Path, help='check the uniform cap using the prepared cache for its seven configurations')
    args = parser.parse_args()
    stream, journal = module('stream-check'), module('checkpoint-journal')
    signed = module('bound-options').signed_environment(integrated=True, native_only=True)
    exporter = BASE / 'flip-certificate'
    with tempfile.TemporaryDirectory(prefix='m8-export-', dir=BASE) as temp:
        root = Path(temp)
        if args.uniform_inputs:
            uniform_cap(root, exporter, stream, journal, signed, args.uniform_inputs.resolve())
            return
        if args.inputs:
            inputs = args.inputs.resolve()
        else:
            cache = root / 'inputs'
            subprocess.run([sys.executable, EXPERIMENT / 'diagram-batch.py', '--shared-only',
                            '--prefix-only', '--configurations', 'cf001', 'cf002', 'cf003', 'cf005', '--input-cache', cache,
                            '--output', root / 'prepare'], check=True, timeout=90)
            inputs = next(cache.glob('*/cf001'))
        degree_inputs = args.degree_inputs or inputs.parent
        structure = inputs / 'structure'
        challenge = root / 'clean.umd'
        manifest = root / 'manifest'
        manifest.write_text(' '.join(str(inputs / part) for part in ('witness', 'diagram', 'lrat', 'structure')) + '\n')
        structural, quiz = module('structure-input'), module('quiz-input')
        _, program, indices = next(row for row in structural.source.inputs.read_catalog(BASE / 'reference/configurations.v')
                                   if row[0] == 'cf001')
        graph = structural.source.maps.configuration(program, indices, with_map=True)
        real = structural.source_tuple(structural.witnesses(graph))
        mirrored = structural.source_tuple(structural.witnesses(quiz.reflect_graph(graph)))
        reflection = root / 'reflection'
        reflection.write_text('UM4CT-REFLECTION-1 1\n' + structural.encode((real, mirrored)) + '\n')
        subprocess.run([exporter, '--build-exclusion-challenge', structure, challenge, '--reflections', reflection],
                       check=True, env=signed)
        identity = dict(target='configuration-exclusion', fragment='finitary',
                        challenge_sha256=journal.digest(challenge),
                        producer_sha256=journal.digest(exporter))
        checkpoint = root / 'journal'

        def run(label, *, resume=False, stop=None, checkpoint_dir=checkpoint, missing=False,
                selected_challenge=challenge, consumer=('--reflections', reflection)):
            output = root / label
            output.mkdir()
            prefix = output / 'proof'
            env = dict(signed, UM4CT_COLLECT_TEMPORARIES='1',
                       MICROMATH_PROOF_WINDOW_STEPS='8192', MICROMATH_PROOF_WINDOW_FACTS='4096')
            if stop is not None:
                env['UM4CT_STOP_AFTER_CHECKPOINT'] = str(stop)
            use_manifest = manifest
            if missing:
                use_manifest = root / 'no-sources'
                use_manifest.touch()
            cmd = [exporter, '--batch-exclusions', use_manifest, prefix, '--raw',
                   '--challenge', selected_challenge, '--exclusion-fixture', structure, *consumer]
            try:
                result = stream.run(cmd, prefix, output, 2048, 90, env=env,
                                    checkpoint_dir=checkpoint_dir, resume=resume, identity=identity)
            except RuntimeError as error:
                if missing:
                    assert 'missing proved configuration exclusion' in (output / 'batch.log').read_text()
                elif 'batch failed (75)' not in str(error):
                    print((output / 'batch.log').read_text()[-4000:], file=sys.stderr)
                raise
            assert prefix.with_suffix('.umd').read_bytes() == selected_challenge.read_bytes()
            producer = json.loads(prefix.with_suffix('.json').read_text())
            assert producer['admissions'] == 0
            assert not prefix.with_suffix('.fixed-assumptions').read_text()
            result.update({k:producer[k] for k in ('generated', 'exported', 'slots', 'admissions')})
            return result

        full = run('continuous', checkpoint_dir=None)
        require_rejection(lambda: run('stop-preparation', stop=0), 'batch failed (75)')
        require_rejection(lambda: run('stop-after-color', resume=True, stop=1), 'batch failed (75)')
        complete = run('resume', resume=True)
        assert complete['resumed_stage'] == 1
        assert complete['certificate_bytes'] > complete['replayed_certificate_bytes'] > 0
        reconstructed = root / 'reconstructed.ump'
        extracted = module('extract-proof').extract(checkpoint, reconstructed)
        assert extracted['sha256'] == complete['certificate_sha256']
        reconstructed.unlink()
        reflected = run('resume-reflected', resume=True)
        assert reflected['resumed_stage'] == 2
        assert reflected['replayed_certificate_bytes'] > complete['replayed_certificate_bytes']
        require_rejection(lambda: run('missing-source', checkpoint_dir=None, missing=True), 'batch failed')

        path = checkpoint / 'latest.json'
        original = path.read_text()
        latest = json.loads(original)
        assert latest['stage'] == 2 and len(latest['chunks']) >= 2
        latest['chunks'].reverse()
        path.write_text(json.dumps(latest))
        require_rejection(lambda: journal.Journal(checkpoint, True, identity), 'order or offset')
        path.write_text(original)
        latest = json.loads(original)
        require_rejection(lambda: journal.Journal(checkpoint, True,
                          dict(identity, producer_sha256='0' * 64)), 'export settings changed')

        chunk = checkpoint / latest['chunks'][0]['name']
        saved = chunk.with_suffix('.saved')
        chunk.rename(saved)
        require_rejection(lambda: journal.Journal(checkpoint, True, identity), 'missing or changed')
        with saved.open('rb') as intact:
            chunk.write_bytes(intact.read(64))
        require_rejection(lambda: journal.Journal(checkpoint, True, identity), 'missing or changed')
        saved.replace(chunk)

        prefix = checkpoint / 'prefix.umd'
        base = prefix.read_bytes()
        prefix.write_bytes(base + b'changed challenge')
        require_rejection(lambda: journal.Journal(checkpoint, True, identity), 'challenge changed')
        prefix.write_bytes(base)

        # A previous stage's offset must fail against the restored recorder state
        # even if the outer journal has already supplied a valid state directory.
        resume_env = dict(signed, UM4CT_COLLECT_TEMPORARIES='1', MICROMATH_PROOF_WINDOW_STEPS='8192',
                          MICROMATH_PROOF_WINDOW_FACTS='4096', UM4CT_CHECKPOINT_DIR=str(checkpoint),
                          UM4CT_RESUME_STATE=str(checkpoint / latest['directory']),
                          UM4CT_RESUME_STAGE=str(latest['stage']),
                          UM4CT_RESUME_BYTES=str(json.loads((checkpoint / 'previous.json').read_text())['bytes']))
        stale = subprocess.run([exporter, '--batch-exclusions', manifest, root / 'stale', '--raw',
                                '--challenge', challenge, '--exclusion-fixture', structure,
                                '--reflections', reflection], env=resume_env, capture_output=True, timeout=90)
        assert stale.returncode and b'exact committed checkpoint stage and proof offset' in stale.stderr, stale.stderr

        state = checkpoint / latest['state_files'][0]['name']
        with state.open('ab') as changed:
            changed.write(b'changed state')
        require_rejection(lambda: journal.Journal(checkpoint, True, identity), 'missing or changed')

        guarded = module('guarded-bound-input')
        bound = root / 'guarded'
        case, _ = guarded.first_case()
        guarded.write(bound, [case])
        bound_challenge = root / 'bound.umd'
        subprocess.run([exporter, '--build-exclusion-challenge', structure, bound_challenge,
                        '--bound-fixture', bound], check=True, env=signed)
        source = run('guarded-source', checkpoint_dir=None, selected_challenge=bound_challenge,
                     consumer=('--bound-fixture', bound))
        bound_report = json.loads((root / 'guarded-source/proof.bound.exclusions.json').read_text())
        assert bound_report['queries'] > 0
        result = dict(continuous=full, resumed=complete, resumed_reflection=reflected,
                      guarded_source=source, source_closure=bound_report, identity=identity)
        if args.degree_inputs or not args.inputs:
            result['degree5'] = degree_five(root, exporter, stream, signed, degree_inputs)
        print('Finitary coloring, reflection and guarded source checked. Restarts replayed the clean prefix.')
        (BASE / 'm8-exclusion-checks.json').write_text(json.dumps(
            result, indent=2) + '\n')


def degree_five(root, exporter, stream, signed, inputs):
    output = root / 'degree5'
    output.mkdir()
    prefix, challenge = output / 'proof', output / 'clean.umd'
    presentation, manifest = output / 'presentation', output / 'manifest'
    archive = module('proposal-archive')
    plan = archive.load(BASE / 'degree5-archive', 5, presentation)
    assert plan['configuration_sources'] == ['cf001', 'cf002', 'cf005']
    # cf003 needs a mixed-argument unary bulk child after cf002 is retired.
    cases = ['cf001', 'cf002', 'cf003', 'cf005']
    manifest.write_text(''.join(' '.join(str(inputs / case / part)
                                       for part in ('witness', 'diagram', 'lrat', 'structure')) + '\n'
                                for case in cases))
    env = dict(signed, UM4CT_COLLECT_TEMPORARIES='1',
               MICROMATH_PROOF_WINDOW_STEPS='65536', MICROMATH_PROOF_WINDOW_FACTS='262144')
    subprocess.run([exporter, '--build-degree-challenge', presentation, challenge], check=True, env=env)
    command = [exporter, '--batch-exclusions', manifest, prefix, '--raw',
               '--challenge', challenge, '--degree-fixture', presentation]
    try:
        result = stream.run(command, prefix, output, 2500, 150, env=env)
    except RuntimeError:
        print((output / 'batch.log').read_text()[-4000:], file=sys.stderr)
        raise
    assert prefix.with_suffix('.umd').read_bytes() == challenge.read_bytes()
    proof = json.loads(prefix.with_suffix('.json').read_text())
    assert proof['graphs'] == len(cases) and proof['admissions'] == 0
    assembly = json.loads(prefix.with_suffix('.assembly.json').read_text())
    assert assembly['catalog_sources'] == len(cases) and assembly['fixed_assumptions'] == 0
    assert not (output / 'proof.presentation.assumptions').read_text()
    closure = json.loads((output / 'proof.presentation.exclusions.json').read_text())
    assert closure['queries'] >= 3
    result.update(producer=proof, assembly=assembly, closure=closure)
    print('Finitary degree 5 checked from three live configuration exclusions.')
    return result


def uniform_cap(root, exporter, stream, journal, signed, inputs):
    source = module('source-bound-input')
    cases, search = source.cases(BASE / 'reference/configurations.v')
    names = {name for row in search for name in row['source_configs']}
    configurations = sorted({name.split('/')[0] for name in names})
    mirrors = {name.split('/')[0] for name in names if name.endswith('/mirror')}
    assert configurations == ['cf001', 'cf003', 'cf006', 'cf009', 'cf025', 'cf139', 'cf182']
    assert mirrors == {'cf006'}
    uniform, manifest, reflection, challenge = (root / name for name in ('uniform', 'manifest', 'reflection', 'clean.umd'))
    source.write_uniform(uniform, source.g.p.tup(5, 9, 5, cases))
    manifest.write_text(''.join(' '.join(str(inputs / name / part) for part in ('witness', 'diagram', 'lrat', 'structure')) + '\n'
                                for name in configurations))
    structural, quiz = module('structure-input'), module('quiz-input')
    _, program, indices = next(row for row in structural.source.inputs.read_catalog(BASE / 'reference/configurations.v')
                               if row[0] == 'cf006')
    graph = structural.source.maps.configuration(program, indices, with_map=True)
    original = structural.source_tuple(structural.witnesses(graph))
    mirrored = structural.source_tuple(structural.witnesses(quiz.reflect_graph(graph)))
    reflection.write_text('UM4CT-REFLECTION-1 1\n' + structural.encode((original, mirrored)) + '\n')
    env = dict(signed, UM4CT_COLLECT_TEMPORARIES='1', MICROMATH_PROOF_WINDOW_STEPS='65536',
               MICROMATH_PROOF_WINDOW_FACTS='262144')
    subprocess.run([exporter, '--build-uniform-challenge', uniform, challenge], check=True, env=env)
    identity = dict(target='uniform-fixture', fragment='finitary', challenge_sha256=journal.digest(challenge),
                    producer_sha256=journal.digest(exporter))
    checkpoint = root / 'journal'

    def run(label, *, resume=False):
        output = root / label
        output.mkdir()
        prefix = output / 'proof'
        command = [exporter, '--batch-exclusions', manifest, prefix, '--raw', '--challenge', challenge,
                   '--uniform-fixture', uniform, '--reflections', reflection]
        result = stream.run(command, prefix, output, 2500, 180, checkpoint_dir=checkpoint,
                            resume=resume, identity=identity,
                            env=env if resume else dict(env, UM4CT_STOP_AFTER_CHECKPOINT='2'))
        assert prefix.with_suffix('.umd').read_bytes() == challenge.read_bytes()
        result.update(producer=json.loads(prefix.with_suffix('.json').read_text()),
                      closure=json.loads((output / 'proof.uniform.exclusions.json').read_text()))
        return result

    require_rejection(lambda: run('stop-after-reflection'), 'batch failed (75)')
    result = run('resume-uniform', resume=True)
    assert result['resumed_stage'] == 2 and result['producer']['admissions'] == 0
    assert result['closure']['queries'] == 8
    assert json.loads((checkpoint / 'latest.json').read_text())['stage'] == 3
    (BASE / 'm8-uniform-checks.json').write_text(json.dumps(result, indent=2) + '\n')
    print('Finitary uniform cap checked with both C checkers after restarting at stage 2.')


if __name__ == '__main__':
    main()
