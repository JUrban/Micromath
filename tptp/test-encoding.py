#!/usr/bin/env python3
"""Encoding regressions, including independent evaluation of generated definitions.

The finite interpretation below is a test oracle for the translation, not a
model of all Micromath axioms or a proof checker. Quantifiers enumerate all
U-tuples needed by these tests, plus values outside U.
"""
from functools import lru_cache
from itertools import product
from pathlib import Path
import struct
import subprocess
import tempfile
import resource

ROOT = Path(__file__).resolve().parent.parent


def run(*args, ok=True, data=None, small_stack=False):
    def limit_stack():
        _, hard = resource.getrlimit(resource.RLIMIT_STACK)
        resource.setrlimit(resource.RLIMIT_STACK, (512 * 1024, hard))

    p = subprocess.run([str(a) for a in args], cwd=ROOT, input=data, capture_output=True,
                       preexec_fn=limit_stack if small_stack else None, timeout=120)
    if ok:
        assert p.returncode == 0, (args, p.stderr.decode())
    else:
        assert p.returncode != 0, args
    return p


class Dump:
    def __init__(self, path):
        data = path.read_bytes()
        assert data[:8] == b"MiMATH\0\4"
        at = 8

        def numbers(n=1):
            nonlocal at
            result = struct.unpack_from("<" + "Q" * n, data, at)
            at += 8 * n
            return result[0] if n == 1 else result

        def table():
            nonlocal at
            result = {}
            for _ in range(numbers()):
                value, size = numbers(2)
                key = data[at:at+size].decode()
                at += size
                result[key] = value
            return result

        self.last, count = numbers(2)
        self.theorems = [numbers(4) for _ in range(count)]
        self.roles = numbers(3)
        length = numbers()
        end = at + length
        self.names, self.infix, self.properties = table(), table(), table()
        self.syntax = {}
        for _ in range(numbers()):
            symbol = numbers()
            self.syntax[symbol] = tuple(data[at:at+2])
            at += 2
        self.ids, self.lemmas = table(), table()
        assert at == end == len(data)
        self.definitions = {}
        for out, f, x, y in self.theorems:
            if max(f, x, y) < out:
                self.definitions.setdefault(out, (f, x, y))


def balanced(items):
    if len(items) == 1:
        return items[0]
    mid = (len(items) + 1) // 2
    return balanced(items[:mid]), balanced(items[mid:])


def meaning(dump, domain, constants, functions):
    outside = -999
    base = ("ambient",)
    candidates = list(domain) + [outside, 0, 1]
    for n in (2, 3, 4):
        candidates += [balanced(xs) for xs in product(domain, repeat=n)]

    def head(env):
        return env[0] if isinstance(env, tuple) and len(env) == 2 else outside

    def tail(env):
        return env[1] if isinstance(env, tuple) and len(env) == 2 else outside

    def constant_data(env):
        assert env == base, ("constant environment captured", env)
        return balanced(constants) if constants else outside

    def function_data(env):
        assert tail(env) == base, ("function environment captured", env)
        return balanced([int(head(env) in domain)] + [f(head(env)) for f in functions])

    primitives = {
        "bool.True": lambda x, y: lambda env: 1,
        "bool.False": lambda x, y: lambda env: 0,
        "bool.Pair": lambda x, y: lambda env: (x(env), y(env)),
        "bool.P0": lambda x, y: lambda env: head(x(env)),
        "bool.P1": lambda x, y: lambda env: tail(x(env)),
        "bool.Not": lambda x, y: lambda env: int(not x(env)),
        "bool.And": lambda x, y: lambda env: int(bool(x(env)) and bool(y(env))),
        "bool.Or": lambda x, y: lambda env: int(bool(x(env)) or bool(y(env))),
        "bool.Impl": lambda x, y: lambda env: int(not x(env) or bool(y(env))),
        "ite.RoundBool": lambda x, y: lambda env: int(bool(x(env))),
        "eq.Eq": lambda x, y: lambda env: int(x(env) == y(env)),
        "context.Id": lambda x, y: lambda env: env,
        "context.Tail": lambda x, y: tail,
        "context.Bvar0": lambda x, y: head,
        "context.Comp": lambda x, y: lambda env: x(y(env)),
        "context.Lift": lambda x, y: lambda env: x(tail(env)),
        "context.Let": lambda x, y: lambda env: y((x(env), env)),
        "quant.AllImpl": lambda x, y: lambda env: int(all(
            not x((a, env)) or y((a, env)) for a in candidates)),
        "quant.ExistsAnd": lambda x, y: lambda env: int(any(
            x((a, env)) and y((a, env)) for a in candidates)),
        "quant.Exists": lambda x, y: lambda env: int(any(x((a, env)) for a in candidates)),
    }
    primitives = {dump.ids[k]: v for k, v in primitives.items()}

    @lru_cache(None)
    def compile_symbol(s, x, y):
        if s == 0:
            return x
        if s == 1:
            return y
        if s in primitives:
            return primitives[s](x, y)
        f, a, b = dump.definitions[s]
        return compile_symbol(f, compile_symbol(a, x, y), compile_symbol(b, x, y))

    return lambda key: compile_symbol(dump.ids[key], constant_data, function_data)(base)


def main():
    with tempfile.TemporaryDirectory(prefix="tptp-", dir=ROOT / "build") as directory:
        work = Path(directory)
        axioms = work / "axioms.umd"
        run("./build-axioms", "--fragment", "quantifiers", axioms)
        foundation = Dump(axioms)
        assert not any(key.startswith("set.") for key in foundation.ids)

        def build(text, name="case", ok=True, deep=False):
            source, output = work / (name + ".p"), work / (name + ".umd")
            source.write_text(text)
            p = run("./tptp/build-challenge", axioms, source, output, ok=ok, small_stack=deep)
            if not ok:
                assert not output.exists()
                return p.stderr.decode()
            d = Dump(output)
            assert d.theorems[:len(foundation.theorems)] == foundation.theorems
            previous = foundation.last
            for out, f, x, y in d.theorems[len(foundation.theorems):]:
                assert out == previous + 1 and max(f, x, y) < out
                previous = out
            assert previous == d.last
            assert d.roles[:2] == foundation.roles[:2]
            assert d.roles[2] == d.ids["tptp.challenge"]
            assert "premises" not in d.names and "problem_axioms" not in d.names
            assert "tptp.problem_axioms" not in d.ids
            assert d.properties["tptp.encoding_version"] == 2
            if "tptp.conjecture" in d.ids:
                assert d.names["conjecture"] == d.ids["tptp.conjecture"]
                assert list(d.names.values()).count(d.ids["tptp.conjecture"]) == 1
            assert not any(key.startswith("set.") for key in d.ids)
            first_problem = min(value for key, value in d.ids.items() if key.startswith("tptp."))
            for key, value in d.ids.items():
                if not key.startswith("tptp."):
                    assert value < first_problem, (name, key)
            for preset in (() if deep else ("--math", "--smt")):
                printed = run("./print-dump", preset, output)
                assert b"omitting unused definition" not in printed.stderr, (name, printed.stderr.decode())
            return d

        # Includes, real quantifiers, free-variable CNF closure, and comments.
        corpus = list((ROOT / "tptp/examples").rglob("*.p"))
        for source in corpus:
            if source.name == "typed.p":
                continue
            build(source.read_text(), source.stem)

        # Two nested same-kind binders become one tuple binder. The alternate
        # existential stays nested; source constants and functions remain fixed.
        d = build("""
fof(ax,axiom, ![U]: ![V]: (rel(U,V) <=> U=V)).
fof(goal,conjecture, ![U]: ?[V]: (rel(f(U),V) & c=c)).
fof(triples,axiom, ![U,V,W]: (rel(U,U) & rel(V,V) & rel(W,W))).
fof(shadow,axiom, ![U]: ?[U]: rel(U,U)).
""")
        ax_key = "tptp.formula." + "ax".encode().hex()
        goal_key = "tptp.formula." + "goal".encode().hex()
        triple_key = "tptp.formula." + "triples".encode().hex()
        shadow_key = "tptp.formula." + "shadow".encode().hex()
        # Count binders in the expanded application structure, keeping the
        # foundation operations atomic. This distinguishes packed blocks
        # from a semantically equivalent but undesired tower of quantifiers.
        @lru_cache(None)
        def shape(s, x=("X",), y=("Y",)):
            if s == 0:
                return x
            if s == 1:
                return y
            if s <= foundation.last:
                return s, x, y
            f, a, b = d.definitions[s]
            return shape(f, shape(a, x, y), shape(b, x, y))

        def binders(expr):
            if len(expr) == 1:
                return 0
            return (expr[0] in (d.ids["quant.AllImpl"], d.ids["quant.ExistsAnd"])) + binders(expr[1]) + binders(expr[2])

        assert binders(shape(d.ids[ax_key])) == 1
        assert binders(shape(d.ids[triple_key])) == 1
        assert binders(shape(d.ids[goal_key])) == 2
        assert binders(shape(d.ids[shadow_key])) == 2
        domain = (10, 11)
        for bits in range(16):
            relation = {(a, b): (bits >> i) & 1 for i, (a, b) in enumerate(product(domain, repeat=2))}
            for outputs in product(domain, repeat=2):
                fn = dict(zip(domain, outputs))
                evaluate = meaning(d, domain, [10], [lambda t: relation.get(t, 0), lambda x: fn.get(x, -999)])
                ax = all(bool(relation[a, b]) == (a == b) for a, b in relation)
                goal = all(any(relation[fn[a], b] for b in domain) for a in domain)
                triples = all(relation[a, a] for a in domain)
                shadow = any(relation[a, a] for a in domain)
                assert evaluate("tptp.premises") == (ax and triples and shadow)
                assert evaluate(ax_key) == ax
                assert evaluate(goal_key) == goal
                assert evaluate(triple_key) == triples
                assert evaluate(shadow_key) == shadow
                assert evaluate("tptp.challenge") == (not (ax and triples and shadow) or goal)
        # Closure and nonemptiness are premises, not global kernel admissions.
        assert meaning(d, domain, [10], [lambda _: 1, lambda _: 99])("tptp.premises") == 0
        assert meaning(d, (), [10], [lambda _: 1, lambda _: 10])("tptp.premises") == 0

        cnf = build("cnf(c,axiom,(p(U)|~p(V))).", "cnf")
        for a, b in product((0, 1), repeat=2):
            pred = {10: a, 11: b}
            evaluate = meaning(cnf, domain, [], [lambda x: pred.get(x, 0)])
            assert evaluate("tptp.challenge") == (a != b)
        # Ordinary constants may coincide. Distinct objects may not.
        ordinary = build("fof(g,conjecture,a=b).", "ordinary")
        distinct = build('fof(g,conjecture,"a"!="b").', "distinct")
        for values in ([10, 10], [10, 11]):
            assert meaning(ordinary, domain, values, [])("tptp.premises") == 1
            assert meaning(ordinary, domain, values, [])("tptp.challenge") == (values[0] == values[1])
            assert meaning(distinct, domain, values, [])("tptp.premises") == (values[0] != values[1])
            assert meaning(distinct, domain, values, [])("tptp.challenge") == 1
        # Every guarded quantifier must contain exactly one binder per argument.
        for symbol in (d.ids["quant.AllImpl"], d.ids["quant.ExistsAnd"]):
            assert d.syntax[symbol] == (2, 3)
        assert d.syntax[d.ids["tptp.inU"]] == (2, 2)
        assert d.syntax[d.ids["tptp.function.0.63"]] == (1, 0)
        assert d.names["type_c"] == d.ids["tptp.typing.function.0.63"]
        assert d.names["type_f"] == d.ids["tptp.typing.function.1.66"]
        assert d.names["inU_nonempty"] == d.ids["tptp.domain_nonempty"]
        nonempty = shape(d.ids["tptp.domain_nonempty"])
        assert nonempty[0] == d.ids["quant.Exists"]
        assert d.ids[goal_key] == d.ids["tptp.conjecture"]
        assert "goal" not in d.names
        assert d.properties["tptp.structural_premise_count"] == 3
        assert d.properties["tptp.premise_count"] == 6
        trivial_exists = build("fof(g,conjecture,?[U]:$true).", "trivial-exists")
        _, body, _ = trivial_exists.definitions[trivial_exists.ids["tptp.conjecture"]]
        assert trivial_exists.definitions[body][0] == trivial_exists.ids["quant.Exists"]

        booleans = build("""
fof(goal,conjecture,
    (((p ~& q) <=> ~(p & q)) &
     ((p ~| q) <=> ~(p | q)) &
     ((p <= q) <=> (q => p)) &
     ((p <~> q) <=> ((p | q) & ~(p & q))))).
fof(truth,axiom,($true & ~$false)).
""", "booleans")
        for values in product((0, 1), repeat=2):
            assert meaning(booleans, domain, values, [])("tptp.challenge") == 1

        (work / "selected.p").write_text("fof(keep,axiom,p). fof(drop,axiom,q(X)).")
        filtered = build("include('selected.p',[keep]).", "filtered")
        assert filtered.properties["tptp.formula_count"] == 1
        assert "unbound" in build("fof(a,axiom,p(X)).", "free", False)
        assert "disjunction" in build("cnf(a,axiom,(p & q)).", "not-cnf", False)
        assert "unsupported language" in build("tff(a,axiom,p).", "typed", False)
        assert "numeric" in build("fof(a,axiom,p(17)).", "numeric", False)
        assert "unsupported" in build("fof(a,axiom,$less(a,b)).", "interpreted", False)
        assert "parenthesize" in build("fof(a,axiom,p & q | r).", "precedence", False)
        repeated = build("fof(a,axiom,p). fof(a,axiom,q).", "duplicate")
        assert repeated.properties["tptp.formula_count"] == 2
        assert repeated.ids["tptp.formula.61"] != repeated.ids["tptp.formula.61/1"]
        shadowed = build("fof(a,axiom,![X,Y,X]:p(X,Y)).", "repeated-binder")
        distinct = build("fof(a,axiom,![Y,X]:p(X,Y)).", "distinct-binders")
        assert shadowed.definitions == distinct.definitions
        assert "multiple conjectures" in build("fof(a,conjecture,p). fof(b,conjecture,q).", "multiple", False)
        assert "not found" in build("include('selected.p',[missing]).", "selection", False)
        assert "cyclic" in build("include('cycle.p').", "cycle", False)
        assert "cannot open include" in build("include('absent.ax').", "missing", False)
        renamed = build("fof('odd name',conjecture,('true'=f & f(a)=a & f(a,b))).", "names")
        assert len([k for k in renamed.ids if k.startswith("tptp.function.")]) == 5
        assert "tptp.predicate.2.66" in renamed.ids
        library_names = build("fof(iff,conjecture,((iff=ctxKeep) <=> (xor=iff))).", "library-names")
        for name, key in (("ctxKeep", "context.Keep"), ("iff", "bool.Iff"), ("xor", "bool.Xor")):
            assert library_names.names[name] == library_names.ids[key]
        assert "bool.Iff" not in ordinary.ids and "bool.Xor" not in ordinary.ids

        # Source nesting is independent of the process stack. Inspect the
        # definitions iteratively too; pretty-printing is a separate consumer.
        depth = 100_000
        shallow = build("fof(a,axiom,p).", "shallow")
        wrapped = build("fof(a,axiom," + "(" * depth + "p" + ")" * depth + ").",
                        "deep-parentheses", deep=True)
        assert wrapped.definitions == shallow.definitions
        annotated = build("fof(a,axiom,p," + "[f(" * depth + "x" + ")]" * depth + ").",
                          "deep-annotation", deep=True)
        assert annotated.definitions == shallow.definitions

        def body(d):
            return d.definitions[d.ids["tptp.formula.61"]][1]

        # A nullary predicate at X is the symbol itself: unary application
        # to X does not allocate a redundant node.
        negated = build("fof(a,axiom," + "~" * depth + "p).", "deep-not", deep=True)
        current = body(negated)
        for _ in range(depth):
            op, left, right = negated.definitions[current]
            assert op == negated.ids["bool.Not"] and left == right
            current = left
        assert current == negated.ids["tptp.predicate.0.70"]

        nested = "f(" * depth + "X" + ")" * depth
        terms = build("cnf(a,axiom,p(" + nested + ")).", "deep-term", deep=True)
        op, _, pred = terms.definitions[body(terms)]
        assert op == terms.ids["quant.AllImpl"]  # CNF free-variable closure.
        op, current, _ = terms.definitions[pred]
        assert op == terms.ids["tptp.predicate.1.70"]
        for _ in range(depth):
            op, current, _ = terms.definitions[current]
            assert op == terms.ids["tptp.function.1.66"]
        assert current == terms.ids["context.Bvar0"]

        clause = "(p|" * depth + "q" + ")" * depth
        disjoined = build("cnf(a,axiom," + clause + ").", "deep-clause", deep=True)
        current = body(disjoined)
        for _ in range(depth):
            op, left, current = disjoined.definitions[current]
            assert op == disjoined.ids["bool.Or"]
            assert left == disjoined.ids["tptp.predicate.0.70"]
        assert current == disjoined.ids["tptp.predicate.0.71"]

        binders = 10_000
        prefix = "![X]:?[X]:" * (binders // 2)
        quantified = build("fof(a,axiom," + prefix + "p(X)).", "deep-quantifiers", deep=True)
        current = body(quantified)
        for i in range(binders):
            op, _, current = quantified.definitions[current]
            assert op == quantified.ids["quant.AllImpl" if i % 2 == 0 else "quant.ExistsAnd"]
        op, arg, _ = quantified.definitions[current]
        assert op == quantified.ids["tptp.predicate.1.70"] and arg == quantified.ids["context.Bvar0"]
        # Same-kind binders are still packed into one balanced tuple binder.
        packed = build("fof(a,axiom," + "![X]:" * binders + "p(X)).", "deep-packed", deep=True)
        op, _, pred = packed.definitions[body(packed)]
        assert op == packed.ids["quant.AllImpl"]
        assert packed.definitions[pred][0] == packed.ids["tptp.predicate.1.70"]

        # Include selection must also free a discarded deep tree without recursion.
        (work / "deep-selected.p").write_text("fof(drop,axiom,p(" + nested + ")). fof(a,axiom,p).")
        selected = build("include('deep-selected.p',[a]).", "deep-selection", deep=True)
        assert selected.definitions == shallow.definitions
        assert "expected ')'" in build("fof(a,axiom," + "(" * depth + "p).", "deep-missing-close", False, True)
        assert "mismatched annotation" in build("fof(a,axiom,p," + "[" * depth + "x)).", "deep-bad-annotation", False, True)
        assert "unterminated annotation" in build("fof(a,axiom,p," + "[" * depth + "x", "deep-open-annotation", False, True)
        assert "unbound FOF" in build("fof(a,axiom,p(" + nested + ")).", "deep-free", False, True)
        assert "expected an object term" in build("fof(a,axiom,p(" + "f(" * depth + "$true" + ")" * depth + ")).", "deep-bad-term", False, True)
        assert "disjunction" in build("cnf(a,axiom," + "(p|" * depth + "(p&q)" + ")" * depth + ").", "deep-not-cnf", False, True)

        # Loaded definitions are reused; encoding is deterministic, supports
        # pipes, and diagnoses an insufficient foundation without writing output.
        source = work / "ordinary.p"
        output = work / "again.umd"
        run("./tptp/build-challenge", axioms, source, output)
        assert output.read_bytes() == (work / "ordinary.umd").read_bytes()
        p = run("./tptp/build-challenge", axioms, "-", "-", data=source.read_bytes())
        assert p.stdout == output.read_bytes()
        equality = work / "equality.umd"
        run("./build-axioms", "--fragment", "equality", equality)
        assert b"quant.AllImpl" in run("./tptp/build-challenge", equality, source, work / "fail.umd", ok=False).stderr
        assert not (work / "fail.umd").exists()
    print("TPTP encoding: corpus, definition-only construction, finite semantics, includes, deep input, and rejection tests passed")


if __name__ == "__main__":
    main()
