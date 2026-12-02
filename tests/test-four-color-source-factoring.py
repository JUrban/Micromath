#!/usr/bin/env python3
"""Bounded source-check factoring: unchanged consumer, no extra assumptions."""
import copy
import importlib.util
import json
import os
from pathlib import Path
import shutil
import tempfile

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / 'prover/four-color/experiment'


def module(name):
    spec = importlib.util.spec_from_file_location(name, HERE / (name + '.py'))
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


source = module('structure-input')
probe = module('bound-sat-probe')  # 20s / 1GiB / 32MiB subprocess limits


def main():
    reports = []
    with tempfile.TemporaryDirectory(prefix='source-factoring-',
                                     dir=ROOT / 'build/four-color') as tmp:
        d = Path(tmp)
        for name in ('cf001', 'cf110', 'cf328'):
            words = (ROOT / 'prover/four-color/data' / (name + '.config')).read_text().split()
            count = int(words[2])
            graph = source.source.maps.configuration(
                words[3 + count:-1], list(map(int, words[3:3 + count])),
                with_map=True)
            fields = source.orbit_witnesses(source.sparse_witnesses(source.witnesses(graph)))
            source.write(d / 'input', fields)
            assumptions = None
            for factored in (False, True):
                env = dict(os.environ, UM4CT_KERNEL_CALL_BUDGET='6000000')
                env.pop('UM4CT_FACE_RADIUS', None)
                if factored:
                    env['UM4CT_FACE_RADIUS'] = '1'
                prefix = d / 'case'
                args = [ROOT / 'build/four-color/structure-certificate',
                        d / 'input', prefix, '--indexed-orbits']
                probe.run(args, env=env)
                proof, dump = prefix.with_suffix('.ump'), prefix.with_suffix('.umd')
                assert b'challenge proven' in probe.run([ROOT / 'check-solution', dump, proof]).stdout
                shutil.copyfile(dump, d / 'challenge.umd')
                with proof.open('rb') as stream:
                    assert b'challenge proven' in probe.run(
                        [ROOT / 'build/four-color/independent-check'], stdin=stream, cwd=d).stdout
                inventory = prefix.with_suffix('.assumptions').read_bytes()
                if assumptions is None:
                    assumptions = inventory
                assert assumptions == inventory, 'factoring must add no assumptions'
                report = json.loads(prefix.with_suffix('.json').read_text())
                reports.append(dict(name=name, factored=factored,
                                    generated=report['generated'], exported=report['exported'],
                                    bytes=proof.stat().st_size))
                proof.unlink()
                dump.unlink()
            # Exercise the interior branch rather than a ring face, where the
            # radius witness is deliberately irrelevant.
            labels = fields[13]
            boundary = {labels[x] for x in fields[3]}
            i = next(i for i in range(len(labels)) if labels[i] not in boundary)
            bad = copy.deepcopy(fields)
            bad[10][i] = (len(fields[0]), (0, 0))
            source.write(d / 'input', bad)
            try:
                probe.run(args, env=env)
            except RuntimeError as error:
                assert 'structural certificate rejected' in str(error), str(error)
            else:
                raise AssertionError('invalid interior radius witness accepted')
    print(json.dumps(reports, indent=2))


if __name__ == '__main__':
    main()
