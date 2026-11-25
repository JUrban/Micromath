#!/usr/bin/env python3
"""Bounded comparative replay of complete smaller-diagram certificates.

Uses the existing admitted-interface experiment, not ordinary-theory 4CT.
All large inputs/certificates are temporary; each successful replay is checked
by both implementations. Runs sequentially to keep timing and memory useful.
"""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BASE = ROOT / 'build/four-color'


def module(name):
    spec = importlib.util.spec_from_file_location(name, HERE / (name + '.py'))
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def command(args, log, seconds, env=None):
    start = time.monotonic()
    with log.open('w') as stream:
        child = subprocess.Popen(list(map(str, args)), cwd=ROOT, stdout=stream,
                                 stderr=subprocess.STDOUT, env=env, start_new_session=True)
        try:
            code = child.wait(timeout=seconds)
        except BaseException:
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            child.wait()
            raise
    if code:
        raise RuntimeError(f'command failed ({code}); see {log}')
    return time.monotonic() - start


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--configurations', nargs='+', default=[
        'cf001', 'cf002', 'cf003', 'cf004', 'cf006', 'cf009',
        'cf015', 'cf016', 'cf020', 'cf022'])
    parser.add_argument('--catalog', type=Path, default=BASE/'reference/configurations.v')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--inputs', choices=['families','individuals'], default='families')
    parser.add_argument('--comparison', choices=['pipeline','families','seeds','recipes','eager','cache','sufficient'], default='pipeline')
    parser.add_argument('--seconds', type=int, default=120, help='limit per host-preparation stage')
    args = parser.parse_args()
    if args.seconds <= 0:
        parser.error('--seconds must be positive')
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    catalog = {name: (p, ix) for name, p, ix in module('bulk-input').read_catalog(args.catalog)}
    drawing = module('draw-configuration')
    runner = module('flip-survey')
    summary = dict(scope='Complete computational certificates under experimental admitted interfaces',
                   catalog_sha256=runner.digest(args.catalog), configurations=args.configurations, comparison=args.comparison, inputs=args.inputs,
                   binary_sha256={str(p.relative_to(ROOT)): runner.digest(p) for p in
                       [BASE/'bulk', BASE/'swap-cost', BASE/'family-blocks', BASE/'flip-certificate',
                        ROOT/'sat/cadical/build/cadical', ROOT/'check-solution', BASE/'independent-check']}, runs=[])
    for name in args.configurations:
        result = dict(configuration=name)
        directory = output/name
        directory.mkdir()
        summary['runs'].append(result)
        try:
            program, indices = catalog[name]
            graph = drawing.configuration(program, indices)
            result.update(vertices=graph['vertices'], ring=len(graph['ring']),
                          contraction_edges=len(graph['contract']))
            if not 2 <= len(graph['ring']) <= 12:
                raise ValueError('this bounded survey supports rings of at most 12 vertices')
            graph_file = directory/'graph.json'
            graph_file.write_text(json.dumps(dict(graph=graph), indent=2)+'\n')
            with tempfile.TemporaryDirectory(prefix='small-diagram-', dir=BASE) as temporary:
                temp = Path(temporary)
                closure = temp/'closure'
                result['closure_wall_seconds'] = command([
                    sys.executable, HERE/'swap-cost-survey.py', '--configuration', name,
                    '--catalog', args.catalog.resolve(), '--algorithm', 'segments-single',
                    '--seconds', args.seconds, '--output', closure],
                    directory/'closure.log', args.seconds+10)
                result['closure'] = json.loads((closure/'cost.json').read_text())
                prefix = temp/'original'
                runner.timed([BASE/'swap-cost', '--certificate-input', closure/'cost.tsv', prefix],
                             directory/'extract', 1536, args.seconds)
                graph_text = temp/'graph.txt'
                graph_text.write_text(f'{graph["vertices"]} {len(graph["ring"])} {len(graph["edges"])}\n' +
                                      ' '.join(map(str, graph['ring']))+'\n'+
                                      ''.join(f'{a} {b}\n' for a,b in graph['edges']))
                witness = temp/'selected.witness'
                result['selection_resources'] = runner.timed([
                    BASE/'family-blocks', graph_text, prefix.with_suffix('.witness'), closure/'cost.tsv',
                    directory/'selection.json', '--synthesize', '--singleton-output', '--short-flips',
                    '--target-bias', '--reuse-bias', '--exchange-cover', '--dependency-weight', 4,
                    '--dag-passes', 1, '--shared-evaluations', '--evaluation-block-size', 5,
                    '--closing-cost', 3, '--export-singletons', witness],
                    directory/'selection', 1536, args.seconds)
                result['witness_sha256'] = runner.digest(witness)
                variants = [('previous', ['--fixed-blocks', '--block-size', '5']), ('current', ['--adaptive-blocks'])]
                if args.comparison=='families':variants=[('previous',['--families']),('current',['--individuals'])]
                if args.comparison=='sufficient':variants=[('previous',['--admitted-rules']),('current',[])]
                if args.comparison in ('seeds','recipes','eager','cache'):variants=[('previous',[]),('current',[])]
                for mode, options in variants:
                    env = dict(os.environ, MICROMATH_DIAGRAM_BLOCKS='0' if mode=='previous' and args.comparison=='pipeline' else '1',
                               MICROMATH_FILTER_LAZY_EXCHANGE='1', MICROMATH_EXPORT_PROFILE='1',
                               MICROMATH_FILTER_PROFILE='1')
                    if args.comparison!='families':options+=['--'+args.inputs]
                    if args.comparison=='seeds':env['MICROMATH_DIAGRAM_SEEDS']='0' if mode=='previous' else '1'
                    if args.comparison=='recipes':env['MICROMATH_FILTER_LAZY_EXCHANGE']='1' if mode=='previous' else '0'
                    if args.comparison=='eager':env['MICROMATH_FILTER_NO_LAZY']='0' if mode=='previous' else '1'
                    if args.comparison=='cache':options+=['--evaluation-cache','65536' if mode=='previous' else 'auto']
                    command([sys.executable, HERE/'diagram-replay.py', '--graph', graph_file,
                             '--witness', witness, '--output', directory/mode, *options],
                            directory/(mode+'.log'), args.seconds+180, env)
                    replay = json.loads((directory/mode/'summary.json').read_text())
                    assert replay['kernel_check']['exit'] == replay['independent_check']['exit'] == 0
                    result[mode] = replay
                if args.comparison not in ('families','sufficient'):assert result['previous']['assumptions'] == result['current']['assumptions']
                result['saved_steps'] = result['previous']['exported']-result['current']['exported']
                result['saved_bytes'] = result['previous']['certificate_bytes']-result['current']['certificate_bytes']
                result['status'] = 'both variants independently checked'
                print(name, result['ring'], result['current']['generated'], result['current']['exported'],
                      result['current']['certificate_bytes'], 'saved steps', result['saved_steps'], flush=True)
        except (Exception, KeyboardInterrupt) as error:
            result['status'] = 'failed'
            result['error'] = str(error)
            print(name, 'FAILED', str(error), flush=True)
            if isinstance(error, KeyboardInterrupt):
                raise
        finally:
            (output/'summary.json').write_text(json.dumps(summary, indent=2)+'\n')
    complete = [r for r in summary['runs'] if r['status']!='failed']
    summary['totals'] = {mode: {key: sum(r[mode][key] for r in complete)
                       for key in ('generated', 'exported', 'certificate_bytes')}
                       for mode in ('previous', 'current')}
    (output/'summary.json').write_text(json.dumps(summary, indent=2)+'\n')
    if any(r['status']=='failed' for r in summary['runs']):
        raise SystemExit(1)


if __name__ == '__main__':
    main()
