"""Template applications: sharing, direct composition, and checked export cost.

All certificates are temporary. Shared graph interfaces survive compiler
destruction; local application frames and their scratch facts must not.
"""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / 'prover/four-color/experiment'
BASE = ROOT / 'build/four-color'


def module(name):
    spec = importlib.util.spec_from_file_location(name, HERE / (name + '.py'))
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


runner, batch = module('flip-survey'), module('diagram-batch')
env = dict(os.environ, UM4CT_KERNEL_CALL_BUDGET='6000000',
           UM4CT_COLLECT_TEMPORARIES='1')
for name in ('UM4CT_RULE_SHARING', 'UM4CT_MODEL_APPLICATION_CACHE',
             'UM4CT_COLOR_SPARSE',
             'UM4CT_PALETTE_COMPILE',
             'UM4CT_STRUCTURE_SHARING', 'UM4CT_RUNTIME_SHAPES', 'UM4CT_COMPAT_HEAD_ONLY',
             'UM4CT_PROFILE_GOODNESS',
             'UM4CT_SHARED_NATIVE', 'UM4CT_PROFILE_NATIVE_SHARING',
             'UM4CT_WITNESS_COMPILE', 'UM4CT_WITNESS_FACTS',
             'UM4CT_WITNESS_VALUE_CACHE',
             'UM4CT_NATIVE_TRANSITIONS', 'UM4CT_NATIVE_CACHE', 'MICROMATH_DIAGRAM_BLOCKS',
             'UM4CT_DIRECT_COVER_CONCAT', 'UM4CT_DIRECT_PRED_CONCAT', 'UM4CT_DIRECT_SOUND',
             'MICROMATH_PROOF_WINDOW_STEPS', 'MICROMATH_PROOF_WINDOW_FACTS'):
    env.pop(name, None)
results = {}
with tempfile.TemporaryDirectory(prefix='template-sharing-', dir=BASE) as tmp:
    root = Path(tmp)
    cache, prepared = root / 'cache', root / 'prepared'
    cmd = [sys.executable, HERE / 'diagram-batch.py', '--shared-only',
           '--prefix-only', '--configurations', 'cf001', 'cf004',
           '--input-cache', cache, '--output', prepared,
           '--seconds', '20', '--memory-mib', '1024']
    r = subprocess.run(list(map(str, cmd)), env=env, capture_output=True, timeout=60)
    assert r.returncode == 0, r.stderr[-3000:]
    rows = []
    for item in json.loads((prepared / 'prepared-inputs.json').read_text()):
        entry = cache / item['cache_identity'] / item['configuration']
        rows.append(' '.join(str(entry / n) for n in ('witness', 'diagram', 'lrat', 'structure')))
    manifest = root / 'manifest'
    manifest.write_text('\n'.join(rows * 2) + '\n')
    for mode in ('structure-dense', 'palette-legacy', 'disabled', 'runtime-shapes', 'tiny', 'legacy-composition',
                 'native-disabled', 'native-shadow', 'native-tiny',
                 'witness-legacy', 'witness-compile', 'witness-values-tiny',
                 'transition-legacy', 'transition-single', 'transition-tiny', 'default', 'full', 'native-disabled-full'):
        directory = root / mode
        directory.mkdir()
        prefix = directory / 'batch'
        options = dict(env)
        if mode == 'structure-dense':
            options['UM4CT_COLOR_SPARSE'] = '0'
        if mode == 'palette-legacy':
            options['UM4CT_PALETTE_COMPILE'] = '0'
        command = [BASE / 'flip-certificate', '--batch-exclusions', manifest, prefix]
        if mode not in ('full','native-disabled-full'):
            options['MICROMATH_PROOF_WINDOW_STEPS'] = '262144'
            command += ['--raw']
        if mode in ('disabled', 'tiny'):
            options['UM4CT_MODEL_APPLICATION_CACHE'] = '0' if mode == 'disabled' else '1'
        if mode == 'disabled':
            options['UM4CT_RULE_SHARING'] = '0'
            options['UM4CT_STRUCTURE_SHARING'] = '0'
        if mode == 'runtime-shapes':
            options['UM4CT_RUNTIME_SHAPES'] = '1'
            options['UM4CT_COMPAT_HEAD_ONLY'] = '1'
        if mode == 'legacy-composition':
            for key in ('UM4CT_DIRECT_COVER_CONCAT','UM4CT_DIRECT_PRED_CONCAT','UM4CT_DIRECT_SOUND'):
                options[key]='0'
            options['UM4CT_WITNESS_COMPILE'] = options['UM4CT_WITNESS_FACTS'] = '0'
        if mode.startswith('native-'):
            options['UM4CT_SHARED_NATIVE'] = '1' if mode == 'native-tiny' else '0'
        if mode == 'native-shadow':
            options['UM4CT_PROFILE_NATIVE_SHARING'] = '1'
        if mode in ('witness-legacy', 'witness-compile'):
            options['UM4CT_WITNESS_FACTS'] = '0'
        if mode == 'witness-legacy':
            options['UM4CT_WITNESS_COMPILE'] = '0'
        if mode == 'witness-values-tiny':
            options['UM4CT_WITNESS_VALUE_CACHE'] = '1'
        if mode == 'transition-legacy':
            options['UM4CT_NATIVE_TRANSITIONS'] = '0'
        if mode == 'transition-single':
            options['MICROMATH_DIAGRAM_BLOCKS'] = '0'
        if mode == 'transition-tiny':
            options['UM4CT_NATIVE_CACHE'] = '1'
        # Full dependency pruning keeps the entire proof recording. Its fixed
        # M3 theorem preparation now exceeds the 1 GiB comparison cap; windowed
        # modes retain that cap. This is a resource limit, not a step allowance.
        memory=1536 if mode in ('full','native-disabled-full') else 1024
        try:
            resources = runner.timed(command, directory / 'producer', memory, 20, env=options)
        except RuntimeError as error:
            log=directory/'producer.log'
            raise AssertionError((mode,str(error),log.read_text()[-4000:] if log.exists() else 'no producer log')) from error
        batch.check(prefix, directory, runner, 1024, 20)
        report = json.loads(prefix.with_suffix('.json').read_text())
        palette_reports = [json.loads(Path(str(prefix) + f'-{i}.candidate.json').read_text())
                           for i in range(4)]
        for candidate in palette_reports:
            compilation = candidate['palette_compilation']
            assert compilation['preparation'] + compilation['applications'] <= candidate['palette']
            if mode == 'palette-legacy':
                assert not any(compilation.values())
            else:
                assert compilation['instances'] > 0
        if mode != 'palette-legacy':
            # Both graph compilers have been destroyed; only retained checked
            # prefix templates may supply these repeated graph applications.
            for candidate in palette_reports[2:]:
                compilation = candidate['palette_compilation']
                assert compilation['builds'] == 0
                assert compilation['shared_hits'] == compilation['instances']
        assert report['admissions'] == (9 if mode == 'structure-dense' else 10)
        graphs = [json.loads(Path(str(prefix) + f'-{i}.json').read_text()) for i in range(4)]
        for i in range(4):
            diagram = json.loads(Path(str(prefix) + f'-{i}.diagram.json').read_text())
            assert diagram['native_head_entries'] <= diagram['native_cache_limit']
            assert diagram['native_value_entries'] <= diagram['native_cache_limit']
            if mode == 'transition-legacy':
                assert diagram['native_head_hits'] == diagram['native_value_hits'] == 0
            if mode == 'transition-single':
                assert not diagram['native_blocks_enabled']
            else:
                # The smallest layouts can consist entirely of single
                # constructors; those deliberately use the direct cell law.
                assert diagram['native_blocks_enabled']
            if mode == 'transition-tiny':
                assert diagram['native_cache_limit'] == diagram['native_head_entries'] == diagram['native_value_entries'] == 1
            witness = diagram['witness_compilation']
            assert witness['boolean_entries'] <= witness['boolean_limit']
            if mode in ('legacy-composition', 'witness-legacy', 'witness-compile'):
                assert witness['requests'] == 0
            else:
                assert witness['requests'] > 0
            if mode == 'witness-values-tiny':
                assert witness['boolean_entries'] == witness['boolean_limit'] == 1
        for graph in graphs:
            compiler = graph['sufficient']
            assert compiler['model_application_cache_entries'] <= compiler['model_application_cache_limit']
            assert compiler['model_goodness_calls'] == (
                compiler['model_goodness_preparation_calls'] + compiler['model_goodness_application_calls'])
            native = compiler['native_cache']
            assert native['entries'] <= native['capacity']
            if mode in ('native-disabled', 'native-shadow', 'native-disabled-full'):
                assert all(c['hits'] == 0 for c in native['operations'].values())
        if mode == 'native-tiny':
            assert graphs[-1]['sufficient']['native_cache']['capacity'] == 1
            assert graphs[-1]['sufficient']['native_cache']['evictions_total'] > 0
        if mode in ('default', 'native-shadow'):
            assert graphs[-1]['sufficient']['native_cache']['cross_hits_total'] > 0
        if mode!='legacy-composition':
            assert any(g['sufficient']['direct_coverage_instances'] for g in graphs)
            assert any(g['sufficient']['direct_predecessor_instances'] for g in graphs)
        results[mode] = dict(generated=report['generated'], exported=report['exported'],
                            bytes=prefix.with_suffix('.ump').stat().st_size,
                            challenge_sha256=runner.digest(prefix.with_suffix('.umd')),
                            proof_sha256=runner.digest(prefix.with_suffix('.ump')),
                            resources=resources)
        # No accumulating hundreds of megabytes during the four comparisons.
        prefix.with_suffix('.ump').unlink()
        prefix.with_suffix('.umd').unlink()
    (BASE / 'template-sharing-results.json').write_text(json.dumps(results, indent=2) + '\n')
    # Sparse validation adds the existing graph-independent soundness schema
    # to the prefix; it must not add per-graph admissions.
    assert len({r['challenge_sha256'] for k,r in results.items() if k!='structure-dense'}) == 1
    for field in ('generated', 'exported', 'bytes'):
        assert results['default'][field] < results['structure-dense'][field]
        assert results['default'][field] < results['palette-legacy'][field]
    assert results['default']['generated'] < results['disabled']['generated']
    assert results['default']['bytes'] < results['disabled']['bytes']
    # Direct composition has its own shared preparation. With proved
    # predecessor interfaces the intermediate control uses 73 more calls on
    # this fixture, but exports fewer steps/bytes. Compare certificate cost
    # here; the actual default must still improve all three metrics below.
    for field in ('exported','bytes'):
        assert results['witness-legacy'][field] < results['legacy-composition'][field]
    assert results['full']['generated'] == results['default']['generated']
    assert results['full']['bytes'] < results['default']['bytes']
    for field in ('generated', 'exported', 'bytes', 'proof_sha256'):
        assert results['native-shadow'][field] == results['native-disabled'][field]
    # Cached calls move fixed library proofs across the window boundaries.
    # Window-local pruning can therefore retain different preparation steps;
    # compare whole-proof dependency pruning to measure sharing's net saving.
    assert results['default']['generated'] < results['native-disabled']['generated']
    assert results['native-disabled-full']['generated'] == results['native-disabled']['generated']
    for field in ('generated', 'exported', 'bytes'):
        assert results['full'][field] < results['native-disabled-full'][field], (field,results['full'],results['native-disabled-full'])
    for field in ('generated', 'exported', 'bytes'):
        assert results['default'][field] < results['witness-legacy'][field]
        assert results['default'][field] < results['legacy-composition'][field]
print('Template applications: compiled/direct palette prefixes, direct/legacy composition, native sharing/shadow/eviction, witness compilation/validation, observation blocks/transitions/saturated caches, repeated graphs, full/window exports; both checkers.')
