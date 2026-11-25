"""Cached orbit witnesses survive trimming, then execute checked count queries."""
import importlib.util
import json
from pathlib import Path
import tempfile

ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'build/four-color'
HERE=ROOT/'prover/four-color/experiment'

def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value)
    return value

def main():
    guarded=module('guarded-bound-input');options=module('bound-options')
    stream=module('stream-check')
    case,_=guarded.first_case()
    with tempfile.TemporaryDirectory(prefix='witness-retention-',dir=BASE) as tmp:
        directory=Path(tmp);source=directory/'input';prefix=directory/'proof'
        guarded.write(source,[case])
        env=options.signed_environment()
        env['MM4CT_VERIFY_SOURCE_COLLECTION']='1'
        try:
            checked=stream.run([BASE/'guarded-bound-certificate','--semantic',
                '--indexed-sources','--raw',source,prefix],prefix,directory,1024,20,env=env)
        except Exception as error:
            raise AssertionError((directory/'batch.log').read_text()[-3000:]) from error
        assert 'Retained orbit witnesses checked after collection:' in (directory/'batch.log').read_text()
        report=json.loads(prefix.with_suffix('.json').read_text())
        assert report['generated']<6000000
        report.update(checked)
        (BASE/'witness-retention-results.json').write_text(json.dumps(report,indent=2)+'\n')
    print('Cached orbit witnesses survive collection; subsequent counts and final challenge pass both checkers.')

if __name__=='__main__':main()
