"""Check the reusable upper bound, shared frame consumer and full grid JCT."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import time

root=Path(__file__).resolve().parents[1]
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--state',type=Path)
args=parser.parse_args()
out=root/'build/proof-dev'/('grid-integration-test-'+str(time.time_ns()))
command=[sys.executable,str(root/'tools/proof-dev.py'),'topology',
         'component-pair-upper-bound','grid-polygon-component-cover',
         'grid-polygon-at-most-two','two-path-components-from-bound',
         'grid-polygon-jordan-from-bound','grid-polygon-jordan',
         '--mode','verify','--no-build','--profile','--output',str(out)]
if args.state:command+=['--state',str(args.state.resolve())]
subprocess.run(command,cwd=root,check=True)
r=json.loads((out/'report.json').read_text());assert r['status']=='passed'
for entry in r['results']:
    assert all(entry[m]['independently_checked'] for m in ('fresh','continuation','reuse'))
status=subprocess.run([sys.executable,'tools/proof-plan.py','prover/jordan/grid-plan.json',
                       '--report',str(out),'--json'],cwd=root,check=True,capture_output=True,text=True)
ledger=json.loads(status.stdout)
assert ledger['nodes']['grid-polygon-jordan']['builder']=='implemented'
assert ledger['nodes']['grid-polygon-jordan-from-bound']['observations'][0]['modes']==['continuation','fresh','reuse']
assert ledger['nodes']['grid-polygon-jordan']['observations'][0]['modes']==['continuation','fresh','reuse']
# An unused alternative route must still fail honestly when unimplemented.
challenge=out/'unproved.umd';proof=out/'unproved.ump'
subprocess.run([str(root/'definitions/build-jordan-challenge'),'polygon-crossing-obstruction',r['final_state'],str(challenge)],check=True)
rejected=subprocess.run([str(root/'prover/prove-topology'),str(challenge),str(proof)],capture_output=True,text=True)
assert rejected.returncode!=0 and 'not implemented' in rejected.stderr,rejected.stderr
print('Grid integration: helpers, global upper bound and exact grid target checked in all modes; deferred crossing route remains unavailable')
