"""Relocated server inputs and concise, nonduplicated CLI errors; no proof search."""
import importlib.util
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / 'prover/four-color/experiment'


def module(name):
    spec = importlib.util.spec_from_file_location(name, HERE / (name + '.py'))
    value = importlib.util.module_from_spec(spec); spec.loader.exec_module(value)
    return value


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value))


def rejected(call, *messages):
    try:
        call()
    except ValueError as error:
        for message in messages:
            assert message in str(error), error
    else:
        raise AssertionError('invalid server setup accepted')


preflight = module('server-preflight')
checkpoints = module('checkpoint-journal')
producer = 'a' * 64
stage2 = dict(version=2, stage=2, identity=dict(producer_sha256=producer))
native_before = {name: dict(sha256=pair[0]) for name, pair in checkpoints.STAGE2_SOURCE_EDITS.items()}
native_after = {name: dict(sha256=pair[1]) for name, pair in checkpoints.STAGE2_SOURCE_EDITS.items()}
previous = dict(sources=native_before, binaries={'build/four-color/flip-certificate': {'sha256': producer}})
assert checkpoints.stage2_provider_predecessor(stage2, previous, native_after) == producer
rejected(lambda: checkpoints.stage2_provider_predecessor(dict(stage2, stage=1), previous, native_after), 'stage-2 checkpoint')
rejected(lambda: checkpoints.stage2_provider_predecessor(dict(stage2, identity={}), previous, native_after), 'run inventory')
rejected(lambda: checkpoints.stage2_provider_predecessor(stage2, previous,
         dict(native_after, **{'kernel.c': {'sha256': 'changed'}})), 'kernel.c')

with tempfile.TemporaryDirectory(prefix='four-color-server-setup-') as temporary:
    root = Path(temporary); base = root / 'build/four-color'
    pins = root / 'prover/four-color/data/reference.sha256'
    pins.parent.mkdir(parents=True)
    pins.write_text('pinned configurations.v\n')
    rejected(lambda: preflight.check(root, 'prove'), 'reference/', 'degree5-archive', 'Rebuild')
    assert not base.exists(), 'preflight must not create run directories'
    (base / 'reference').mkdir(parents=True)
    (base / 'reference/configurations.v').touch()
    for n in range(5, 12):
        directory = base / f'degree{n}-archive'; directory.mkdir()
        (directory / 'plan.json').write_text('{}')
        (directory / 'presentation.gz').touch()
    for name in ('check-solution', 'sat/cadical/build/cadical',
                 *(f'build/four-color/{s}' for s in
                   ('flip-certificate', 'bulk', 'swap-cost', 'family-blocks', 'independent-check'))):
        path = root / name; path.parent.mkdir(parents=True, exist_ok=True)
        path.touch(); path.chmod(0o755)
    pins.write_text(f'{hashlib.sha256(b"").hexdigest()} configurations.v\n')
    assert preflight.check(root, 'prepare') == 0  # Archive search comes after this preflight.
    pins.write_text('pinned configurations.v\n')
    old = base / 'old-run'; cache = base / 'copied-cache'
    rejected(lambda: preflight.check(root, 'prove', reuse=old, cache=cache),
             'run-inventory.json', 'prepared-inputs.json')
    identity = 'a' * 64
    inputs = {name: {'bytes': 1, 'sha256': 'unused-by-size-preflight'}
              for name in ('witness', 'diagram', 'lrat', 'structure')}
    rows = [dict(configuration=f'cf{n:03}', cache_identity=identity, inputs=inputs)
            for n in range(1, 634)]
    write(old / 'run-inventory.json', dict(reference={'configurations.v': 'pinned'}, sources={}, binaries={}))
    write(old / 'prepared-inputs.json', rows)
    rejected(lambda: preflight.check(root, 'prove', reuse=old, cache=cache),
             '--input-cache', 'cf001', 'more files')
    for row in rows:
        entry = cache / identity / row['configuration']; entry.mkdir(parents=True)
        (entry / 'entry.json').write_text('{}')
        for name in inputs:
            (entry / name).write_text('x')
    assert preflight.check(root, 'prove', reuse=old, cache=cache) == 633
    pins.write_text(pins.read_text()+'audit-pin hypermap.v\n')
    (base / 'reference/hypermap.v').touch()
    assert preflight.check(root, 'prove', reuse=old, cache=cache) == 633
    folders = [cache / identity / 'cf001' / name for name in ('witness', 'diagram', 'lrat', 'structure')]
    witness, diagram, _, structure = folders
    witness.write_text('MMFLIP1 6 14\n')
    diagram.write_text('MMDIAGRAM5 10 6 18 2 3 2\n')
    structure.write_text('MM4CT-STRUCTURE-1\n')
    assert preflight.native_layout(folders) == (6, 10, 18, 2)
    witness.write_text('MMFLIP1 7 14\n')
    rejected(lambda: preflight.native_layout(folders), 'incompatible')
    witness.write_text('MMFLIP1 6 14\n')
    structure.write_text('MM4CT-STRUCTURE-ORBITS-1\n')
    rejected(lambda: preflight.native_layout(folders), 'unsupported native structural layout')
    (cache / identity / 'cf633/lrat').write_text('wrong')
    rejected(lambda: preflight.check(root, 'prove', reuse=old, cache=cache), 'wrong sizes', 'cf633/lrat')
    journal = base / 'relocated-checkpoint'
    write(journal / 'latest.json', dict(chunks=[], state_files=[{'name': 'stage-4/kernel.zst'}]))
    rejected(lambda: preflight.check(root, 'prove', checkpoint=journal, resume=True),
             'prefix.umd', 'stage-4/kernel.zst')
    prefix = b'audited input snapshot'
    (journal / 'prefix.umd').write_bytes(prefix)
    digest = hashlib.sha256(prefix).hexdigest()
    latest = dict(version=2, prefix_sha256=digest, identity=dict(
        target='combinatorial', fragment='finitary', challenge_sha256=digest,
        producer_sha256=producer, window=65536, facts='262144'))
    preflight.check_resume_profile(journal, latest, digest, producer, 65536, 262144)
    rejected(lambda: preflight.check_resume_profile(journal, latest, digest, producer, 65536, 262144, 'topological'),
             'Checkpoint target')
    one_universe = dict(latest, identity=dict(latest['identity'], target='topological', fragment='universes:1'))
    preflight.check_resume_profile(journal, one_universe, digest, producer, 65536, 262144, 'topological')
    rejected(lambda: preflight.check_resume_profile(journal, latest, digest, producer, 1, 262144),
             '--proof-window-steps', '65536')
    rejected(lambda: preflight.check_resume_profile(journal, latest, digest, producer, 65536, 1),
             '--proof-window-facts', '262144')
    rejected(lambda: preflight.check_resume_profile(journal, latest, 'wrong', producer, 65536, 262144),
             'clean challenge')
    (journal / 'prefix.umd').write_bytes(prefix.replace(b'input', b'other'))
    rejected(lambda: preflight.check_resume_profile(journal, latest, digest, producer, 65536, 262144),
             'original challenge changed')

    # Deep subprocess wrappers must print the cause once, never thousands of
    # arguments or repeated CalledProcessError tracebacks.
    script = root / 'failure.py'
    script.write_text('''import importlib.util, sys
from pathlib import Path
s=importlib.util.spec_from_file_location('cli',sys.argv[1]);cli=importlib.util.module_from_spec(s);s.loader.exec_module(cli)
def main():
    depth=int(sys.argv[2])
    if depth:cli.run([sys.executable,__file__,sys.argv[1],str(depth-1),*['cf001']*1000])
    else:raise FileNotFoundError('missing example input: /copied/reference/configurations.v')
cli.main(main)
''')
    env = dict(os.environ); env.pop('MM4CT_DEBUG', None)
    result = subprocess.run([sys.executable, script, HERE / 'cli-errors.py', '3'],
                            capture_output=True, text=True, env=env, timeout=10)
    assert result.returncode == 1
    assert result.stderr.count('missing example input') == 1, result.stderr
    assert 'Traceback' not in result.stderr and 'cf001' not in result.stderr
    assert len(result.stderr) < 500
    log = root / 'batch.log'; log.write_text('noise\n' * 100 + 'Logic failure: example\n')
    script.write_text(script.read_text().replace(
        "raise FileNotFoundError('missing example input: /copied/reference/configurations.v')",
        f"raise RuntimeError('batch failed (2); see {log}')"))
    result = subprocess.run([sys.executable, script, HERE / 'cli-errors.py', '2', '--output', root],
                            capture_output=True, text=True, env=env, timeout=10)
    assert result.returncode == 1 and 'Logic failure: example' in result.stderr
    # The deepest wrapper has no --output; the parent does not repeat its error.
    assert result.stderr.count('error:') == 1 and len(result.stderr) < 1000
    result = subprocess.run([sys.executable, script, HERE / 'cli-errors.py', '0', '--output', root],
                            capture_output=True, text=True, env=env, timeout=10)
    assert result.returncode == 1 and 'Details:' in result.stderr
    assert 'Traceback' in (root / 'error-details.txt').read_text()
    assert 'Traceback' not in result.stderr

    # The actual server entry point also rejects a missing reuse directory
    # without creating output or invoking the expensive nested drivers.
    result = subprocess.run([sys.executable, HERE / 'server-run.py', 'prove',
                             '--target', 'geometric',
                             '--reuse-inputs', root / 'absent-run',
                             '--output', root / 'unused-output', '--check-inputs'],
                            capture_output=True, text=True, env=env, timeout=10)
    assert result.returncode != 0 and 'prepared-inputs.json' in result.stderr
    assert 'Traceback' not in result.stderr
    assert not (root / 'unused-output').exists()

print('Server setup: missing/relocated inputs, all 633 cache entries, checkpoint files and nested CLI diagnostics passed.')
