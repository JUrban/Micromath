"""Check a relocated server's inputs before any search or proof generation.

This checks presence, manifests and cached sizes. Replay still verifies hashes
and both kernels; this is a usability check, never proof evidence.
"""
import importlib.util
import json
import os
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent


def module(name):
    spec = importlib.util.spec_from_file_location(name, HERE / (name + '.py'))
    value = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(value)
    return value


def read_json(path):
    try:
        return json.loads(path.read_text())
    except json.JSONDecodeError as error:
        raise ValueError(f'invalid JSON in {path}: {error.msg} (line {error.lineno})') from None


def check(root, mode, *, reuse=None, cache=None, checkpoint=None, resume=False,
          load_prefix=None):
    root = Path(root)
    base = root / 'build/four-color'
    problems = []

    def require(paths, advice):
        missing = [str(path) for path in paths if not path.is_file()]
        if missing:
            shown = missing[:6]
            if len(missing) > len(shown):
                shown.append(f'... and {len(missing) - len(shown)} more files')
            problems.append(advice + '\n    ' + '\n    '.join(shown))
        return not missing

    pins = root / 'prover/four-color/data/reference.sha256'
    reference = {name: digest for digest, name in
                 (line.split() for line in pins.read_text().splitlines())}
    require([base / 'reference' / name for name in reference],
            'Copy build/four-color/reference/ from the old checkout. Missing:')
    require([base / f'degree{n}-archive' / name for n in range(5, 12)
             for name in ('plan.json', 'presentation.gz')],
            'Copy build/four-color/degree5-archive/ through degree11-archive/. Missing:')
    if mode != 'inventory':
        binaries = [root / 'check-solution', base / 'independent-check']
        if mode == 'bounds':
            binaries += [base / 'presentation-certificate']
        else:
            binaries += [base / name for name in ('flip-certificate', 'bulk', 'swap-cost', 'family-blocks')]
            binaries += [root / 'sat/cadical/build/cadical']
        require(binaries, 'Rebuild the replay tools (including CaDiCaL); missing executables:')
        not_executable = [str(path) for path in binaries if path.is_file() and not os.access(path, os.X_OK)]
        if not_executable:
            problems.append('Not executable: ' + ', '.join(not_executable))
    if load_prefix:
        require([Path(load_prefix)], '--load-prefix file is missing:')
    if checkpoint:
        if not shutil.which('zstd'):
            problems.append('Install zstd for checkpoint compression and replay.')
        if resume:
            latest = Path(checkpoint) / 'latest.json'
            if require([latest], 'No committed checkpoint here; copy the entire checkpoint directory or use --checkpoint-dir:'):
                value = read_json(latest)
                paths = [Path(checkpoint) / 'prefix.umd']
                for key in ('chunks', 'state_files', 'reports'):
                    paths += [Path(checkpoint) / row['name'] for row in value.get(key, [])]
                require(paths, 'Checkpoint is incomplete. Copy the entire directory; missing:')
    count = 0
    if reuse:
        reuse = Path(reuse)
        if require([reuse / name for name in ('run-inventory.json', 'prepared-inputs.json')],
                   'Copy these two manifests from the old run selected by --reuse-inputs:'):
            helper = module('input-cache')
            selected = helper.reuse_manifest(reuse, {'reference': reference},
                                             [f'cf{n:03}' for n in range(1, 634)])
            missing = []; wrong = []
            for name, row in selected.items():
                entry = Path(cache) / row['identity'] / name
                for label in ('entry.json', *helper.FILES):
                    path = entry / label
                    if not path.is_file():
                        missing.append(path)
                    elif label != 'entry.json' and path.stat().st_size != row['inputs'][label]['bytes']:
                        wrong.append(str(path))
                count += 1
            require(missing, 'Copy server-input-cache/ from the old checkout, or select its existing location with --input-cache. Missing:')
            if wrong:
                problems.append(f'{len(wrong)} cached inputs have wrong sizes:\n    ' + '\n    '.join(wrong[:6]))
    if problems:
        raise ValueError('server preflight failed:\n\n' + '\n\n'.join(problems) +
                         '\n\nNo search or proof generation was started. See prover/four-color/ServerRun.md.')
    return count
