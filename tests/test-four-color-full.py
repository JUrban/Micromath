#!/usr/bin/env python3
"""Complete small-diagram regression, including later-generation repairs."""
import importlib.util
from pathlib import Path
import tempfile
import subprocess
ROOT=Path(__file__).resolve().parents[1]
s=importlib.util.spec_from_file_location('full',ROOT/'prover/four-color/experiment/full-survey.py');m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
with tempfile.TemporaryDirectory(dir=m.BASE,prefix='test-full-') as td:
    subprocess.run([m.BASE/'component-theory-test',Path(td)/'unit'],check=True)
    for profile in ('default','ilb','tuned'):
        report=m.trial('cf001',15,Path(td)/(profile+'.json'),True,enumeration=profile)
        assert report['production']['enumeration_profile']==profile
        assert report['production']['result']=='COMPLETE'
        assert report['production']['rounds']>=2
        assert report['production']['repair_derivations']>0
        # SAT may close this tiny case without firing the early hook. Its partial
        # assignment behavior is forced in the callback regression above.
        assert report['audit']['separations']==report['production']['separation_conflicts']
        assert sum(q['queries'] for q in report['audit']['matching_proofs'])==report['production']['repair_derivations']
        assert report['final_sat']['rup_additions']>0
        assert report['final_micromath']['proof']['exported_steps']>0
print('Full symbolic diagram, incremental RUP audit and independent Micromath replay passed.')
