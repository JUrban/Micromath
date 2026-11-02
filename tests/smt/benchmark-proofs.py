"""Compare production C backends; run from repository root after make."""
from pathlib import Path
import argparse
import re
import subprocess
import tempfile
import sys
import time
from workloads import small, wide, cyclic, chain

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--modes', nargs='+', choices=('eq','eq-meet','ite','ite-meet'), default=['eq','eq-meet','ite','ite-meet'])
parser.add_argument('--large', action='store_true', help='include 1,000 small conflicts and arity 128')
parser.add_argument('--closure', type=int, metavar='N', help='instead compare C and reference checking on N small conflicts')
args = parser.parse_args()
if args.closure is not None:
    if args.closure < 1: parser.error('--closure must be positive')
    with tempfile.TemporaryDirectory(prefix='micromath-smt-closure-') as tmp:
        path = Path(tmp)/'input.primo'; path.write_text(small(args.closure))
        for flags in ([], ['--explain']):
            subprocess.run(['./smt/check-conflicts', str(path), '--stats', *flags], check=True)
        sys.path.insert(0, str(Path('tests/smt/reference').resolve()))
        from primo import load
        from congruence import verify
        started = time.process_time(); parsed = load(str(path)); parsing = time.process_time()
        verify(parsed); checked = time.process_time()
        print(f'Python reference: parse {parsing-started:.6f} s; closure {checked-parsing:.6f} s')
    sys.exit(0)
workloads = [('one', small(1)), ('small100', small(100)), ('wide16', wide(16)),
             ('wide64', wide(64)), ('one-of64', wide(64, False)),
             ('cyclic32', cyclic(32)), ('chain32', chain(32))]
if args.large:
    workloads += [('small1000', small(1000)), ('wide128', wide(128)), ('cyclic128', cyclic(128))]
with tempfile.TemporaryDirectory(prefix='micromath-smt-bench-') as tmp:
    root = Path(tmp)
    subprocess.run(['./build-axioms', '--fragment', 'equality', str(root/'axioms.umd')], check=True)
    print('case,backend,kernel_steps,exported_steps,bytes,setup_steps,first_conflict_steps,seconds')
    for name, source in workloads:
        path = root/'input.primo'; path.write_text(source)
        for mode in args.modes:
            run = subprocess.run(['./smt/prove-conflicts', str(root/'axioms.umd'), str(path),
                                  str(root/'goal.umd'), str(root/'proof.ump'), '--'+mode],
                                 capture_output=True, text=True, check=True)
            counts = dict(re.findall(r'(kernel|exported|setup|first|total_seconds) ([0-9.]+)', run.stderr))
            checked = subprocess.run(['./check-solution', str(root/'goal.umd'), str(root/'proof.ump')],
                                     capture_output=True, text=True, check=True)
            assert checked.stdout.strip() == 'challenge proven'
            print(','.join([name, mode, counts['kernel'], counts['exported'], str((root/'proof.ump').stat().st_size),
                            counts['setup'], counts['first'], counts['total_seconds']]), flush=True)
            print(name, mode, run.stderr.splitlines()[1], file=sys.stderr)
