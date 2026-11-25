#!/usr/bin/env python3
"""Bounded shared-session cost study using already prepared graph inputs.

Retains reports and logs, deletes certificates after both independent checks.
This never searches for colorings or runs a SAT solver.
"""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BASE = ROOT / 'build/four-color'


def module(name):
    spec = importlib.util.spec_from_file_location(name, HERE / (name + '.py'))
    value = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(value)
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input-root', type=Path, required=True,
                        help='directory with cfNNN/{witness,diagram,lrat,structure}')
    parser.add_argument('--configurations', nargs='+', default=['cf017', 'cf023'])
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--modes', nargs='+', choices=('full', 'window'), default=['full', 'window'])
    parser.add_argument('--seconds', type=int, default=30)
    parser.add_argument('--memory-mib', type=int, default=2048)
    parser.add_argument('--kernel-budget', type=int, default=12000000)
    parser.add_argument('--window-facts', type=int, default=0,
                        help='bounded exact-fact dictionary (0 disables sharing)')
    args = parser.parse_args()
    if args.window_facts < 0:
        parser.error('--window-facts must be nonnegative')
    runner, batch = module('flip-survey'), module('diagram-batch')
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    rows = []
    for name in args.configurations:
        paths = [(args.input_root / name / part).resolve()
                 for part in ('witness', 'diagram', 'lrat', 'structure')]
        if not all(p.is_file() and not any(c.isspace() for c in str(p)) for p in paths):
            raise ValueError('inputs must exist and their paths cannot contain whitespace')
        rows.append(' '.join(map(str, paths)))
    results = []
    with tempfile.TemporaryDirectory(prefix='phase-audit-', dir=BASE) as tmp:
        root = Path(tmp)
        manifest = root / 'manifest'
        manifest.write_text('\n'.join(rows) + '\n')
        for mode in args.modes:
            directory, logs = root / mode, output / mode
            directory.mkdir(); logs.mkdir()
            prefix = directory / 'batch'
            env = dict(os.environ, MM4CT_KERNEL_CALL_BUDGET=str(args.kernel_budget),
                       MM4CT_COLLECT_TEMPORARIES='1', MICROMATH_EXPORT_PROFILE='1',
                       MM4CT_PROFILE_GOODNESS='1')
            env.pop('MICROMATH_PROOF_WINDOW_STEPS', None)
            env['MICROMATH_PROOF_WINDOW_FACTS'] = str(args.window_facts)
            command = [BASE / 'flip-certificate', '--batch-exclusions', manifest, prefix]
            if mode == 'window':
                command += ['--raw']
                env['MICROMATH_PROOF_WINDOW_STEPS'] = '262144'
            resources = runner.timed(command, logs / 'producer', args.memory_mib, args.seconds, env=env)
            batch.check(prefix, logs, runner, args.memory_mib, args.seconds)
            graphs = []
            for i, name in enumerate(args.configurations):
                graph = dict(configuration=name)
                for key, suffix in (('summary', '.json'), ('phases', '.phases.json'),
                                    ('diagram', '.diagram.json'), ('candidate', '.candidate.json')):
                    graph[key] = json.loads(Path(str(prefix) + f'-{i}' + suffix).read_text())
                # Preserve compact structural attribution before deleting the
                # certificates. Detailed per-node tables stay temporary.
                structural = Path(str(prefix) + f'-{i}.structure.json')
                if structural.exists():
                    graph['structure'] = json.loads(structural.read_text())
                for suffix in ('components.tsv', 'consumers.tsv', 'queries.tsv',
                               'native-costs.tsv', 'equality-costs.tsv', 'direct.json'):
                    source = Path(str(prefix) + f'-{i}.structure.' + suffix)
                    if source.exists():
                        shutil.copyfile(source, logs / (name + '.structure.' + suffix))
                assert graph['phases']['total'] == graph['summary']['generated']
                graphs.append(graph)
            result = dict(mode=mode, window_facts=args.window_facts, graphs=graphs, resources=resources,
                          kernel_check=json.loads((logs / 'kernel-check.resources.json').read_text()),
                          independent_check=json.loads((logs / 'independent-check.resources.json').read_text()),
                          summary=json.loads(prefix.with_suffix('.json').read_text()),
                          bytes=prefix.with_suffix('.ump').stat().st_size,
                          challenge_sha256=runner.digest(prefix.with_suffix('.umd')),
                          proof_sha256=runner.digest(prefix.with_suffix('.ump')),
                          both_checkers=True)
            results.append(result)
            (output / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
            print(mode, result['summary']['generated'], result['summary']['exported'], result['bytes'], flush=True)
            for path in directory.iterdir():
                path.unlink()
    assert len({r['challenge_sha256'] for r in results}) == 1
    assert len({r['summary']['generated'] for r in results}) == 1


if __name__ == '__main__':
    main()
