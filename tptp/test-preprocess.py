#!/usr/bin/env python3
"""Kernel replay of retained preprocessing facts, plus packed-model regressions."""
from functools import lru_cache
from itertools import product
import importlib.util
from pathlib import Path
import re
import tempfile

spec = importlib.util.spec_from_file_location('encoding_tests', Path(__file__).with_name('test-encoding.py'))
encoding = importlib.util.module_from_spec(spec)
spec.loader.exec_module(encoding)
Dump, run, balanced, ROOT = encoding.Dump, encoding.run, encoding.balanced, encoding.ROOT


def interpretation(d, domain=(2, 3)):
    """Small test interpreter, not a model of all axioms or a proof checker."""
    outside, base = -999, ('ambient',)
    head = lambda e: e[0] if isinstance(e, tuple) and len(e) == 2 else outside
    tail = lambda e: e[1] if isinstance(e, tuple) and len(e) == 2 else outside
    candidates = (*domain, outside, 0, 1, *(balanced(xs) for n in (2, 3) for xs in product(domain, repeat=n)))
    primitives = {
        'bool.True': lambda x, y: lambda e: 1,
        'bool.False': lambda x, y: lambda e: 0,
        'bool.Pair': lambda x, y: lambda e: (x(e), y(e)),
        'bool.P0': lambda x, y: lambda e: head(x(e)),
        'bool.P1': lambda x, y: lambda e: tail(x(e)),
        'bool.Not': lambda x, y: lambda e: int(not x(e)),
        'bool.And': lambda x, y: lambda e: int(bool(x(e)) and bool(y(e))),
        'bool.Or': lambda x, y: lambda e: int(bool(x(e)) or bool(y(e))),
        'bool.Impl': lambda x, y: lambda e: int(not x(e) or bool(y(e))),
        'eq.Eq': lambda x, y: lambda e: int(x(e) == y(e)),
        'ite.RoundBool': lambda x, y: lambda e: int(bool(x(e))),
        'ite.Ite': lambda x, y: lambda e: head(y(e)) if x(e) else tail(y(e)),
        'context.Id': lambda x, y: lambda e: e,
        'context.Bvar0': lambda x, y: head,
        'context.Tail': lambda x, y: tail,
        'context.Comp': lambda x, y: lambda e: x(y(e)),
        'context.Lift': lambda x, y: lambda e: x(tail(e)),
        'context.Let': lambda x, y: lambda e: y((x(e), e)),
        'quant.Choice': lambda x, y: lambda e: next((a for a in candidates if x((a, e))), 0),
        'quant.Exists': lambda x, y: lambda e: int(any(x((a, e)) for a in candidates)),
        'quant.All': lambda x, y: lambda e: int(all(x((a, e)) for a in candidates)),
        'quant.ExistsAnd': lambda x, y: lambda e: int(any(x((a, e)) and y((a, e)) for a in candidates)),
        'quant.AllImpl': lambda x, y: lambda e: int(all(not x((a, e)) or y((a, e)) for a in candidates)),
    }
    primitives = {d.ids[k]: v for k, v in primitives.items()}

    @lru_cache(None)
    def compile_symbol(s, x, y):
        if s == 0: return x
        if s == 1: return y
        if s in primitives: return primitives[s](x, y)
        f, a, b = d.definitions[s]
        return compile_symbol(f, compile_symbol(a, x, y), compile_symbol(b, x, y))

    return compile_symbol, base, domain, outside


def packed_semantics(d):
    compile_symbol, base, domain, outside = interpretation(d)
    constant = lambda value: lambda env: value
    to_u = d.ids['tptp.toU']
    f2 = d.ids['tptp.projected.function.3.66']
    p2 = d.ids['tptp.projected.predicate.1.70']
    c2 = d.ids['tptp.projected.function.0.61']
    rebase = d.ids['tptp.data_rebase']
    # Signature order in the fixture: p, f, a, b, c (with inU preceding p).
    for a in domain:
        for selected in domain:
            def constants(env):
                return balanced((a, 2, 3)) if env == base else outside

            def functions(env):
                arg = env[0] if isinstance(env, tuple) and len(env) == 2 else outside
                if not isinstance(env, tuple) or len(env) != 2 or env[1] != base:
                    return outside
                # Deliberately make f sensitive to all three arguments.
                value = outside
                if isinstance(arg, tuple) and isinstance(arg[0], tuple):
                    x, y, z = *arg[0], arg[1]
                    if all(isinstance(v, int) for v in (x, y, z)):
                        value = 2 + (x + y + z) % 2
                return balanced((int(arg in domain), int(arg == selected), value))

            data = lambda env: (constants(env), functions(env))
            active = bool(compile_symbol(d.ids['tptp.refutation_guard'], constants, functions)(base))
            assert active == (a != selected)  # This fixture satisfies all other premises.
            project = lambda value: compile_symbol(to_u, constant(value), data)(base)
            for value in (*domain, outside, 0, (2, 3)):
                expected = value if value in domain else domain[0]
                if not active: expected = 1
                assert project(value) == expected
                assert project(project(value)) == expected
            assert compile_symbol(c2, data, data)(base) == (a if active else 1)
            for args in ((2, 3, 2), (outside, 3, 0), (3, 3, 3)):
                tuple_ = balanced(args)
                projected = balanced(tuple(project(x) for x in args))
                result = compile_symbol(f2, constant(tuple_), data)(base)
                again = compile_symbol(f2, constant(projected), data)(base)
                assert result == again
                assert result == (2 + sum(project(x) for x in args) % 2 if active else 1)
            for v in (*domain, outside):
                assert compile_symbol(p2, constant(v), data)(base) == (int(project(v) == selected) if active else 1)
            guard = compile_symbol(d.ids['tptp.refutation_guard'], constants, functions)(base)
            for key, original in d.ids.items():
                if not key.startswith('tptp.formula.'): continue
                target = d.ids['tptp.unguarded.'+key[5:]]
                left = compile_symbol(original, constants, functions)(base)
                right = compile_symbol(target, data, data)(base)
                assert (not guard or bool(left)) == (not guard or bool(right))
            # D is deliberately not a plain first-order context argument.
            # Drop two formula binders, preserving the function-application head.
            tail = compile_symbol(d.ids['context.Tail'], constant(0), constant(0))
            drop_two = lambda env: tail(tail(env))
            shifted = compile_symbol(rebase, drop_two, data)
            for v in (*domain, outside):
                env = (v, (42, base))
                assert compile_symbol(to_u, constant(v), shifted)(env) == project(v)


def cnf_semantics(d):
    # Domain data is in Y; z is the sole nullary predicate, hence in X.
    # Vary each premise independently, including nonemptiness. Even without
    # a conjecture, a false premise must switch off all projected symbols.
    for domain in ((2, 3), ()):
        compile_symbol, base, _, outside = interpretation(d, domain)
        for p_all, f_typed, z, q_all in product((False, True), repeat=4):
            constants = lambda env: int(z) if env == base else outside
            def functions(env):
                if not isinstance(env, tuple) or len(env) != 2 or env[1] != base: return outside
                a = env[0]
                return balanced((int(a in domain), int(p_all or a == 2), a if f_typed else 0, int(q_all or a == 2)))
            data = lambda env: (constants(env), functions(env))
            c = d.ids['tptp.assumption']
            actual = bool(compile_symbol(c, lambda env: 42, data)(base))
            assert actual == bool(domain and p_all and f_typed and z and q_all)
            for value in (2, 3, outside, (2, 3)):
                x = lambda env: value
                assert bool(compile_symbol(c, x, data)(base)) == actual
                for key, clause in d.ids.items():
                    if not key.startswith('tptp.clause.'): continue
                    result = bool(compile_symbol(clause, x, data)(base))
                    assert not actual or result
                    if 'tptp.proof.unit/'+key[len('tptp.clause.'):] in d.lemmas: assert result
                # A projected object always becomes true outside the full guard.
                if not actual:
                    assert compile_symbol(d.ids['tptp.toU'], x, data)(base) == 1


def main():
    with tempfile.TemporaryDirectory(prefix='tptp-preprocess-', dir=ROOT/'build') as directory:
        root = Path(directory)
        axioms = root/'axioms.umd'
        run('./build-axioms', '--fragment', 'quantifiers', axioms)
        costs = []

        def check(source, label):
            challenge, state, proof = (root/(label+ext) for ext in ('.umd', '.state.umd', '.ump'))
            run('./tptp/build-challenge', axioms, source, challenge)
            original = Dump(challenge)
            generated = run('./tptp/preprocess', challenge, state, proof)
            replay = run('./build/tests/tptp/check-preprocess', challenge, proof, state)
            assert b'Verified ' in replay.stdout
            d = Dump(state)
            assert not any(k.startswith('set.') for k in d.ids)
            count = d.properties['tptp.premise_count']
            assert sum(k.startswith('tptp.proof.premise/') for k in d.lemmas) == count
            assert sum(k.startswith('tptp.packed.proof.premise/') for k in d.lemmas) == count
            if 'tptp.conjecture' in original.ids:
                assert 'tptp.proof.negated_conjecture' in d.lemmas
                assert 'tptp.packed.proof.negated_conjecture' in d.lemmas
            c = d.ids['tptp.assumption']
            assert d.theorems[d.lemmas['tptp.proof.assumption_independent_X']] == (c, c, 1, 1)
            projection = d.ids['tptp.toU']
            out, f, x, y = d.theorems[d.lemmas['tptp.proof.toU_idempotent']]
            assert (f, x, y) == (projection, 0, 1)
            assert d.definitions[out] == (projection, projection, 1)
            for key, symbol in original.ids.items():
                if key.startswith(('tptp.function.', 'tptp.predicate.', 'tptp.object.')):
                    projected = d.ids['tptp.projected.'+key[5:]]
                    arity = int(key.split('.')[2])
                    assert d.syntax[projected] == (2 if arity else 1, 0)
                    if arity:
                        assert 'tptp.proof.projected_input/'+key[5:] in d.lemmas
            # Every input statement has an exact kernel equation, as well as
            # the meet-shaped fact consumed by later refutation stages.
            stops = {v for k, v in d.ids.items() if not k.startswith('tptp.')}
            stops |= {v for k, v in d.ids.items() if k.startswith('tptp.projected.')}
            stops.add(d.ids['tptp.toU'])
            forbidden = {d.ids[k] for k in ('quant.AllImpl', 'quant.ExistsAnd', 'tptp.inU')}
            def unguarded(s, seen):
                assert s not in forbidden
                if s <= 1 or s in stops or s in seen: return
                seen.add(s)
                for child in d.definitions[s]: unguarded(child, seen)
            for key in original.ids:
                if not key.startswith(('tptp.formula.', 'tptp.distinct.')): continue
                suffix = key[5:]
                target = d.ids['tptp.unguarded.'+suffix]
                unguarded(target, set())
                assert 'tptp.proof.unguarded/'+suffix in d.lemmas
                t = d.theorems[d.lemmas['tptp.proof.guarded_equation/'+suffix]]
                assert t[2:] == (0, 1)
                assert d.definitions[t[0]][0] == d.ids['bool.Impl']
                assert d.definitions[t[1]][0] == d.ids['bool.Impl']
            quantified = {d.ids[k] for k in ('quant.All', 'quant.Exists', 'quant.AllImpl', 'quant.ExistsAnd')}
            def qf(s, seen):
                assert s not in quantified
                if s <= 1 or s in stops or s in seen: return
                seen.add(s)
                for child in d.definitions[s]: qf(child, seen)
            for key, original_symbol in original.ids.items():
                if not key.startswith('tptp.cnf.'): continue
                suffix = key[len('tptp.cnf.'):]
                clause = d.ids['tptp.clause.'+suffix]
                assert d.theorems[d.lemmas['tptp.proof.clause/'+suffix]] == (d.roles[0], d.ids['bool.Impl'], c, clause)
                assert d.syntax[clause] == (2, 0)
                qf(clause, set())
                unit = d.lemmas.get('tptp.proof.unit/'+suffix)
                if unit is not None: assert d.theorems[unit] == (d.roles[0], clause, 0, 1)
            steps = int(re.search(rb'Total: (\d+) kernel steps', generated.stderr)[1])
            costs.append((label, steps, proof.stat().st_size))
            # The same checkpoint cannot be preprocessed a second time.
            run('./tptp/preprocess', state, root/'duplicate.umd', root/'duplicate.ump', ok=False)
            return d, challenge, state, proof

        for name in ('SYN075+1', 'SYN075-1'):
            check(ROOT/'tptp/examples/Problems/SYN'/(name+'.p'), name)
        for name in ('quantifiers', 'equality', 'resolution', 'fof', 'skolem-function'):
            check(ROOT/'tptp/examples/local'/(name+'.p'), name)
        source = root/'packed.p'
        source.write_text('fof(use,axiom,p(f(a,b,c))).\nfof(goal,conjecture,p(a)).\n')
        d, challenge, state, proof = check(source, 'packed')
        packed_semantics(d)
        valid = proof.read_bytes()
        for invalid in (valid[:-1], valid+b'extra', b'not a proof'):
            proof.write_bytes(invalid)
            run('./build/tests/tptp/check-preprocess', challenge, proof, state, ok=False)
        proof.write_bytes(valid)
        source.write_text('fof(a,axiom,toU).\nfof(goal,conjecture,modelRebase).\n')
        check(source, 'name-collisions')
        source.write_text('fof(a,axiom,$false).\n')
        check(source, 'empty-signature')
        source.write_text('fof(a,axiom,?[X,Y]:$true).\nfof(b,axiom,![X,Y]:$true).\n')
        check(source, 'vacuous-pairs')
        source.write_text('fof(a,axiom,p("one")).\nfof(b,axiom,p("two")).\n')
        check(source, 'distinct-objects')
        source.write_text('fof(a,axiom,![X]:?[Y]:![Z]: (p(X,Y) | ~p(Z,Y))).\n')
        check(source, 'alternating')
        # Closures must capture individual leaves of balanced binder tuples,
        # including unused slots, and distinguish a shadowed variable from
        # the same name in an enclosing binder. Every retained fact is replayed.
        source.write_text('fof(shared,axiom,![Z]:r(Z,Z,Z)).\n'
                          'fof(a,axiom,![A,B,C,D]:(p(A,C)&?[E,F,G]:(q(D,F)|![H,I]:r(A,E,I)))).\n'
                          'fof(b,axiom,![X]:(p(X,X)&?[X,Y]:(q(X,Y)&![Z]:r(Y,Z,Z)))).\n'
                          'fof(reuse,axiom,?[W]:(q(W,W)&![Z]:r(Z,Z,Z))).\n')
        check(source, 'closure-captures')
        source.write_text('cnf(unit,axiom,p(X)).\ncnf(eq,axiom,f(X)=X).\ncnf(prop,axiom,z).\ncnf(binary,axiom,(~p(X)|q(X))).\n')
        d, _, _, _ = check(source, 'cnf-semantics')
        cnf_semantics(d)
        source.write_text('cnf(pred,axiom,p(X)).\ncnf(equal,axiom,X=Y).\ncnf(func,axiom,f(X)=g(Y)).\ncnf(prop,axiom,z).\ncnf(truth,axiom,$true).\ncnf(empty,axiom,$false).\ncnf(neg,axiom,~p(X)).\ncnf(multi,axiom,(p(X)|q(Y,Z))).\n')
        d, _, _, _ = check(source, 'cnf-units')
        units = {bytes.fromhex(k.split('/')[-1]).decode() for k in d.lemmas if k.startswith('tptp.proof.unit/')}
        assert units == {'pred', 'equal', 'func', 'prop', 'truth'}
        assert all('tptp.proof.unit_equality/'+x.encode().hex() in d.lemmas for x in ('equal', 'func'))
        assert d.properties['tptp.clause_variables.'+'multi'.encode().hex()] == 3
        print('Preprocessing: all retained facts replayed independently; packed data, guards, projections and malformed proof tests passed.')
        for label, steps, size in costs:
            print(f'  {label}: {steps} kernel steps, {size} raw proof bytes')


if __name__ == '__main__':
    main()
