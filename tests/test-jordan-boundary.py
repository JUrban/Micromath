"""Targeted fresh/continuation/reuse checks for polygon boundary transport."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import time

ROOT=Path(__file__).resolve().parents[1]
CHALLENGES=[
    'polygon-edge-first-injective', 'polygon-edge-last-injective',
    'polygon-vertex-incidence', 'grid-polygon-vertex-degree-two',
    'polygon-omit-from-indices', 'same-edge-endpoints', 'polygon-vertex-unused-edge',
    'grid-vertex-south-north-components', 'grid-vertex-east-west-components',
    'grid-vertex-south-east-components', 'grid-vertex-east-north-components',
    'grid-vertex-north-west-components', 'grid-vertex-west-south-components',
    'next-coordinate-lower-bound', 'previous-coordinate-unique',
    'grid-neighbor-two-sided', 'grid-vertex-neighbors', 'finite-sequence-constant-at',
    'framed-grid-exterior-component-cover', 'finite-previous-coordinate',
    'finite-coordinate-neighbors', 'framed-grid-vertex-neighborhood',
    'next-coordinate-interior-overlap', 'next-coordinate-at-grid-point',
    'vertical-edge-cell-classification', 'horizontal-edge-cell-classification',
    'grid-row-boundary-label', 'polygon-indexed-edge-occupied',
    'framed-grid-exterior-boundary-label', 'framed-grid-boundary-reachability',
]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--state',type=Path,help='optional checked starting theory')
    parser.add_argument('--output',type=Path,help='new artifact directory')
    args=parser.parse_args()
    out=(args.output or ROOT/'build'/'proof-dev'/('boundary-test-'+str(time.time_ns()))).resolve()
    command=[sys.executable,str(ROOT/'tools/proof-dev.py'),'topology',*CHALLENGES,
             '--no-build','--mode','verify','--profile','--output',str(out)]
    if args.state:command+=['--state',str(args.state.resolve())]
    subprocess.run(command,cwd=ROOT,check=True)
    report=json.loads((out/'report.json').read_text())
    assert report['status']=='passed' and len(report['results'])==len(CHALLENGES)
    for result in report['results']:
        for mode in ('continuation','fresh','reuse'):
            run=result[mode]
            assert run['independently_checked']
            costs=run['named_costs']
            assert sum(costs[k] for k in ('preparation','target','outside'))==run['generated']
        assert result['reuse']['exported']==4
    # An unused alternative route must still fail honestly when unimplemented.
    challenge,proof=out/'curve-target.umd',out/'curve-target.ump'
    subprocess.run([str(ROOT/'definitions/build-jordan-challenge'),'polygon-crossing-obstruction',report['final_state'],str(challenge)],check=True)
    rejected=subprocess.run([str(ROOT/'prover/prove-topology'),str(challenge),str(proof)],capture_output=True,text=True)
    assert rejected.returncode!=0 and 'not implemented' in rejected.stderr
    print(f'Boundary transport: all {len(CHALLENGES)} results checked in all three modes; deferred crossing route remains unavailable.')


if __name__=='__main__':
    main()
