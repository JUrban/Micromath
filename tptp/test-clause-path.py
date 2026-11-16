#!/usr/bin/env python3
"""Kernel-checked ground clause deletion, inherited shapes and fallback."""
from pathlib import Path
import math
import random
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent


def run(*args, ok=True):
    p = subprocess.run(list(map(str, args)), cwd=ROOT, capture_output=True,
                       text=True, timeout=60)
    assert (p.returncode == 0) == ok and p.returncode >= 0, (args, p.stdout, p.stderr)
    return p


def literal(i, mixed):
    atom = f'p{i}(a)'
    return f'~({atom})' if mixed and i % 2 else atom


def opposite(i, mixed):
    atom = f'p{i}(a)'
    return atom if mixed and i % 2 else f'~({atom})'


def unit_continuation(i, mixed, offset):
    a, b = f'h({offset})', f'h({offset+1})'
    head, arg = (a, b) if mixed and i % 2 else (b, a)
    return (f'lam({a},{literal(i,mixed)},app(u{i},[],['
            f'lam({b},{opposite(i,mixed)},app({head},[],[{arg}]))]))')


def generate(n, order='first', mixed=False, reorder=False):
    source = ('cnf(pos,axiom,(' + '|'.join(literal(i,mixed) for i in range(n)) + ')).\n' +
              ''.join(f'cnf(neg{i},axiom,{opposite(i,mixed)}).\n' for i in range(n)))
    ir = ["micromath_ir(1).", "signature(a,[],[],'$i')."]
    ir += [f"signature(p{i},[],['$i'],'$o')." for i in range(n)]
    ir += [f'ir_step(u{i},clause([],[{opposite(i,mixed)}]),input(axiom,neg{i})).' for i in range(n)]
    remaining = list(range(n))
    ls = lambda xs: '[' + ','.join(literal(i,mixed) for i in xs) + ']'
    ir += [f'ir_step(c0,clause([],{ls(remaining)}),input(axiom,pos)).']
    rng = random.Random(12)
    for step in range(1,n+1):
        at = {'first': 0, 'last': len(remaining)-1, 'middle': len(remaining)//2,
              'random': rng.randrange(len(remaining))}[order]
        pivot = remaining[at]
        target = remaining[:at] + remaining[at+1:]
        # Force a canonical balanced consumer after an inherited deletion.
        if reorder and step == 2:
            target.reverse()
        positions = {v:i for i,v in enumerate(target)}
        args = [unit_continuation(i,mixed,n+1) if i==pivot else f'h({positions[i]})'
                for i in remaining]
        proof = f'app(c{step-1},[],[' + ','.join(args) + '])'
        for i in reversed(range(len(target))):
            proof = f'lam(h({i}),~({literal(target[i],mixed)}),{proof})'
        ir += [f'ir_step(c{step},clause([],{ls(target)}),proof({proof})).']
        remaining = target
    ir += [f'end(c{n}).']
    return source, '\n'.join(ir)+'\n'


def main():
    with tempfile.TemporaryDirectory(prefix='micromath-clause-path-') as tmp:
        d = Path(tmp)
        run('./build-axioms','--fragment','quantifiers',d/'axioms.umd')
        samples = {}
        cases = [(n,'first',False,False) for n in (16,64,256)]
        cases += [(17,order,True,False) for order in ('first','last','middle','random')]
        cases += [(13,'middle',True,True)]
        for n,order,mixed,reorder in cases:
            source,ir = generate(n,order,mixed,reorder)
            forks = mixed and order == 'random'
            if forks:
                # Keep c1/c2 alive for the main chain while a second consumer
                # creates and releases another tree sharing their subtrees.
                for step in (1,2):
                    line = next(x for x in ir.splitlines() if x.startswith(f'ir_step(c{step},'))
                    fork = line.replace(f'ir_step(c{step},',f'ir_step(fork{step},',1)
                    ir = ir.replace(line,line+'\n'+fork,1)
            if reorder:
                # Partial/first-class application needs the canonical view;
                # full applications above can consume inherited trees directly.
                first_target = [i for i in range(n) if i != n//2]
                continuation = '$false'
                for i in reversed(first_target):
                    continuation = f"'=>'(~({literal(i,mixed)}),{continuation})"
                line = next(x for x in ir.splitlines() if x.startswith('ir_step(c1,'))
                view = f'ir_step(view,formula({continuation}),proof(app(c1,[],[]))).'
                ir = ir.replace(line,line+'\n'+view,1)
            (d/'problem.p').write_text(source); (d/'proof.mir').write_text(ir)
            run('./tptp/build-challenge',d/'axioms.umd',d/'problem.p',d/'challenge.umd')
            p = run('./tptp/prove-ir',d/'challenge.umd',d/'proof.mir',d/'proof.ump','--raw','--costs')
            assert run('./check-solution',d/'challenge.umd',d/'proof.ump').stdout.strip() == 'challenge proven'
            paths,visited = map(int,re.search(r'Clause paths: (\d+) unit resolutions, (\d+) visited branches',p.stderr).groups())
            assert paths == n-1-int(reorder)+2*int(forks), (n,order,p.stderr)
            assert visited <= n*math.ceil(math.log2(n)), (n,visited)
            replay = int(re.search(r'Replay: (\d+)',p.stderr)[1])
            if not mixed:
                samples[n]=replay
                assert replay < 500*n*math.ceil(math.log2(n)), (n,replay)
            # Also check the retained proof and cleanup after export.
            run('./tptp/prove-ir',d/'challenge.umd',d/'proof.mir',d/'sliced.ump')
            assert run('./check-solution',d/'challenge.umd',d/'sliced.ump').stdout.strip() == 'challenge proven'
            print(f'clause path: width {n}, {order}, mixed={mixed}, fallback={reorder}: {replay} replay steps, {visited} branches')
        assert samples[256] < 6*samples[64] and samples[64] < 6*samples[16], samples
        # Corrupt a continuation that would otherwise use the fast path.
        source,ir = generate(8)
        (d/'problem.p').write_text(source)
        run('./tptp/build-challenge',d/'axioms.umd',d/'problem.p',d/'challenge.umd')
        corruptions = [
            ir.replace('app(u0,[],','app(u1,[],',1),
            ir.replace('lam(h(0),~(p1(a))','lam(h(0),~(p2(a))',1),
            ir.replace('lam(h(1),~(p2(a))','lam(h(0),~(p2(a))',1),
        ]
        for bad in corruptions:
            assert bad != ir
            (d/'proof.mir').write_text(bad)
            run('./tptp/prove-ir',d/'challenge.umd',d/'proof.mir',d/'bad.ump','--raw',ok=False)
        print('3 altered clause paths rejected')


if __name__ == '__main__':
    main()
