"""Check relocated input hashes and native formats before proof generation."""
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess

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


def native_layout(paths):
    witness, diagram, _, structure = paths
    def head(path, fields):
        with path.open('rb') as stream:
            return stream.read(256).split()[:fields]
    witness_head = head(witness, 3)
    diagram_head = head(diagram, 7)
    if len(witness_head) != 3 or witness_head[0] != b'MMFLIP1':
        raise ValueError('unsupported flip witness layout')
    if len(diagram_head) != 7 or diagram_head[0] != b'MMDIAGRAM5':
        raise ValueError('unsupported native diagram layout')
    width, count = map(int, witness_head[1:])
    vertices, ring, edges, contractions, families, inputs = map(int, diagram_head[1:])
    if not (2 <= width == ring <= 14 and 1 <= count <= 200000 and
            width <= vertices <= 100 and 0 <= contractions <= edges and
            1 <= families <= 1000 and 0 <= inputs <= 100000):
        raise ValueError('diagram and witness dimensions are incompatible')
    # Production accepts dense inputs and can propose the sparse incidence
    # witness itself. The standalone sparse/indexed modes use other headers.
    if head(structure, 1) != [b'MM4CT-STRUCTURE-1']:
        raise ValueError('unsupported native structural layout')
    return width, vertices, edges, contractions


def catalog_layouts(catalog):
    parser = module('structure-input').source
    layouts = {}
    for name, program, indices in parser.inputs.read_catalog(Path(catalog)):
        graph = parser.maps.configuration(program, indices)
        width, vertices = len(graph['ring']), graph['vertices']
        edges, contracts = len(graph['edges']), len(graph['contract'])
        if not (2 <= width <= 14 and width <= vertices <= 100 and 0 <= contracts <= edges):
            raise ValueError(f'{name}: configuration dimensions lack a native coloring layout')
        layouts[name] = width, vertices, edges, contracts
    if set(layouts) != {f'cf{i:03}' for i in range(1, 634)}:
        raise ValueError('reference catalog does not have the 633 expected configurations')
    return layouts


def check_resume_profile(checkpoint, latest, challenge_sha256, producer_sha256, window_steps, window_facts,
                         target='combinatorial'):
    identity = latest.get('identity') or {}
    actual = (identity.get('target'), identity.get('fragment'),
              identity.get('challenge_sha256'), identity.get('producer_sha256'))
    fragment = 'universes:1' if target == 'topological' else 'finitary'
    if latest.get('version') != 2 or actual != (target, fragment, challenge_sha256, producer_sha256):
        raise ValueError('Checkpoint target, clean challenge or producer changed. Reuse its input cache for a fresh recording.')
    for flag, saved, selected in (
            ('--proof-window-steps', identity.get('window'), window_steps),
            ('--proof-window-facts', identity.get('facts'), str(window_facts) if window_facts is not None else None)):
        if selected is not None and saved != selected:
            raise ValueError(f'Checkpoint {flag} is {saved!r}; use the original proof window settings.')
    module('checkpoint-journal').verify_prefix(checkpoint, latest.get('prefix_sha256'), identity)


def check(root, mode, *, reuse=None, cache=None, checkpoint=None, resume=False,
          load_prefix=None, target=None, challenge=None, stage2_provider_fix=False,
          window_steps=None, window_facts=None):
    root = Path(root)
    base = root / 'build/four-color'
    problems = []
    ordinary = target in ('combinatorial', 'topological')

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
    ref_ok = require([base / 'reference' / name for name in reference],
            'Run prover/four-color/data/fetch-server-dependencies.py or copy build/four-color/reference/. Missing:')
    archive_ok = mode != 'prepare' and require(
        [base / f'degree{n}-archive' / name for n in range(5, 12)
         for name in ('plan.json', 'presentation.gz')],
        'Run server-run.py prepare or copy build/four-color/degree5-archive/ through degree11-archive/. Missing:')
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
    layouts = None
    if mode == 'prepare' and ref_ok:
        module('run-inventory').verify_reference(base / 'reference', pins)
    if ordinary:
        build, flag = (('definitions/four-color/build-challenge', '--audit-topological')
                       if target == 'topological' else
                       ('definitions/build-four-color-finitary-challenge', '--audit-combinatorial'))
        builder = root / build
        if challenge is None:
            problems.append('Supply the definitions-only ordinary --challenge FILE.')
        elif require([builder, Path(challenge)], 'Build the ordinary challenge builder and supply --challenge FILE. Missing:'):
            audit = subprocess.run([builder, flag, challenge],
                                   capture_output=True, text=True, timeout=30)
            if audit.returncode:
                problems.append(audit.stderr.strip())
        if ref_ok:
            module('run-inventory').verify_reference(base / 'reference', pins)
            layouts = catalog_layouts(base / 'reference/configurations.v')
        if archive_ok:
            archive = module('proposal-archive')
            remaining = 2048 * 1024**2
            for degree in range(5, 12):
                plan = archive.load(base / f'degree{degree}-archive', degree, None, max_bytes=remaining)
                remaining -= plan['input_bytes']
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
                complete = require(paths, 'Checkpoint is incomplete. Copy the entire directory; missing:')
                if complete and ordinary and challenge and Path(challenge).is_file() and (base / 'flip-certificate').is_file():
                    digest = module('input-cache').digest
                    producer = digest(base / 'flip-certificate')
                    if stage2_provider_fix:
                        old_inventory = read_json(Path(reuse) / 'run-inventory.json')
                        sources = module('run-inventory').source_inventory(root)
                        producer = module('checkpoint-journal').stage2_provider_predecessor(value, old_inventory, sources)
                    try:
                        check_resume_profile(Path(checkpoint), value, digest(challenge), producer, window_steps, window_facts, target)
                    except ValueError as error:
                        problems.append(str(error))
    count = 0
    if reuse:
        reuse = Path(reuse)
        if require([reuse / name for name in ('run-inventory.json', 'prepared-inputs.json')],
                   'Copy these two manifests from the old run selected by --reuse-inputs:'):
            helper = module('input-cache')
            selected = helper.reuse_manifest(reuse, {'reference': reference},
                                             [f'cf{n:03}' for n in range(1, 634)])
            missing = []; wrong = []; unsupported = []
            for number in range(1, 634):
                name = f'cf{number:03}'
                row = selected[name]
                entry = Path(cache) / row['identity'] / name
                available = True
                for label in ('entry.json', *helper.FILES):
                    path = entry / label
                    if not path.is_file():
                        missing.append(path)
                        available = False
                    elif label != 'entry.json' and path.stat().st_size != row['inputs'][label]['bytes']:
                        wrong.append(str(path))
                        available = False
                if ordinary and available:
                    try:
                        paths, _ = helper.validate(cache, row['identity'], name, expected=row['inputs'])
                        layout = native_layout(paths)
                        if layouts and layout != layouts[name]:
                            raise ValueError('prepared diagram dimensions differ from the pinned configuration')
                    except (ValueError, KeyError) as error:
                        unsupported.append(f'{name}: {error}')
                count += 1
            require(missing, 'Copy server-input-cache/ from the old checkout, or select its existing location with --input-cache. Missing:')
            if wrong:
                problems.append(f'{len(wrong)} cached inputs have wrong sizes:\n    ' + '\n    '.join(wrong[:6]))
            if unsupported:
                problems.append(f'{len(unsupported)} incompatible native configurations:\n    ' + '\n    '.join(unsupported[:6]))
    if problems:
        raise ValueError('server preflight failed:\n\n' + '\n\n'.join(problems) +
                         '\n\nNo search or proof generation was started. See prover/four-color/ServerRun.md.')
    return count
