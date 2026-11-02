"""Primo v1 syntax and propositional abstraction; standard library only."""
from dataclasses import dataclass
import json
import re
import sys


class Error(Exception):
    pass


@dataclass(frozen=True)
class Atom:
    text: str
    line: int
    quoted: bool = False


@dataclass
class Form:
    items: list
    line: int


@dataclass(frozen=True)
class Term:
    function: str
    arguments: tuple


@dataclass(frozen=True)
class Literal:
    # None denotes a Boolean constant; otherwise an ordered pair of term IDs.
    atom: tuple | None
    positive: bool = True

    def negate(self):
        return Literal(self.atom, not self.positive)


@dataclass
class Clause:
    literals: list
    line: int


@dataclass
class Problem:
    path: str
    signature: dict
    terms: list
    clauses: list
    conflicts: list


def keyword(expr, name):
    return isinstance(expr, Atom) and not expr.quoted and expr.text == name


def form(expr, name):
    return isinstance(expr, Form) and expr.items and keyword(expr.items[0], name)


TOKEN = re.compile(r'\s+|;[^\n]*|[()]|\|[^|]*\||"(?:[^"]|"")*"|[^\s();|"\x00]+')


def tokens(text, path):
    offset, line = 0, 1
    if '\0' in text:
        raise Error(f'{path}: NUL byte in input')
    while offset < len(text):
        match = TOKEN.match(text, offset)
        if not match:
            raise Error(f'{path}:{line}: unterminated quoted token')
        token = match.group()
        start = line
        line += token.count('\n')
        offset = match.end()
        if token.isspace() or token.startswith(';'):
            continue
        if token.startswith('"'):
            raise Error(f'{path}:{start}: string literals are not part of Primo v1')
        yield Atom(token[1:-1], start, True) if token.startswith('|') else Atom(token, start)
    yield Atom('', line)


class Parser:
    def __init__(self, text, path):
        self.path = path
        self.tokens = iter(tokens(text, path))
        self.next()
        self.signature, self.terms, self.term_index = {}, [], {}
        self.sort = None

    def next(self):
        self.token = next(self.tokens, Atom('', self.token.line if hasattr(self, 'token') else 1))

    def fail(self, message, expr=None):
        raise Error(f'{self.path}:{(expr or self.token).line}: {message}')

    def expect(self, text):
        if not keyword(self.token, text):
            self.fail(f'expected {text!r}')
        self.next()

    def expression(self):
        # Iterative parsing keeps deeply nested applications off Python's stack.
        if keyword(self.token, ')') or keyword(self.token, ''):
            self.fail('expected an expression')
        if not keyword(self.token, '('):
            result = self.token
            self.next()
            return result
        stack = []
        while True:
            token = self.token
            self.next()
            if keyword(token, '('):
                if len(stack) >= 1025:
                    self.fail('expression nesting exceeds 1024', token)
                stack.append(Form([], token.line))
            elif keyword(token, ')'):
                result = stack.pop()
                if not stack:
                    return result
                stack[-1].items.append(result)
            elif keyword(token, ''):
                self.fail('unclosed expression', stack[0])
            else:
                stack[-1].items.append(token)

    def same_sort(self, expr):
        if not isinstance(expr, Atom) or expr.text != self.sort:
            self.fail(f'expected the single sort {self.sort!r}', expr)

    def declaration(self, expr):
        if form(expr, 'declare-sort'):
            if self.sort is not None or len(expr.items) != 3 or not isinstance(expr.items[1], Atom) or not keyword(expr.items[2], '0') or keyword(expr.items[1], 'Bool'):
                self.fail('expected exactly one uninterpreted sort of arity zero', expr)
            self.sort = expr.items[1].text
            return
        if self.sort is None:
            self.fail('declare the single sort before its constants and functions', expr)
        if form(expr, 'declare-fun') and len(expr.items) == 4 and isinstance(expr.items[2], Form):
            arity = len(expr.items[2].items)
            for argument in expr.items[2].items:
                self.same_sort(argument)
            self.same_sort(expr.items[3])
        elif form(expr, 'declare-const') and len(expr.items) == 3:
            arity = 0
            self.same_sort(expr.items[2])
        else:
            self.fail('expected declare-fun or declare-const over the single sort', expr)
        name = expr.items[1]
        if not isinstance(name, Atom) or not name.text:
            self.fail('expected a nonempty symbol name', name)
        if any(keyword(name, reserved) for reserved in ('true', 'false', 'not', '=')):
            self.fail(f'reserved input symbol {name.text!r}', name)
        if name.text in self.signature:
            self.fail(f'duplicate declaration {name.text!r}', name)
        self.signature[name.text] = arity

    def data_term(self, expr):
        stack, results = [(expr, False)], {}
        while stack:
            node, finish = stack.pop()
            head = node if isinstance(node, Atom) else node.items[0] if node.items else None
            if not isinstance(head, Atom):
                self.fail('expected a constant or function application', node)
            if head.text not in self.signature:
                self.fail(f'undeclared symbol {head.text!r}', head)
            args = [] if isinstance(node, Atom) else node.items[1:]
            arity = self.signature[head.text]
            if len(args) != arity:
                self.fail(f'{head.text!r} expects {arity} arguments, got {len(args)}', node)
            if args and not finish:
                stack.append((node, True))
                stack.extend((arg, False) for arg in reversed(args))
                continue
            term = Term(head.text, tuple(results[id(arg)] for arg in args))
            if term not in self.term_index:
                self.term_index[term] = len(self.terms)
                self.terms.append(term)
            results[id(node)] = self.term_index[term]
        return results[id(expr)]

    def literal(self, expr):
        positive = True
        while form(expr, 'not'):
            if len(expr.items) != 2:
                self.fail('not expects exactly one literal', expr)
            positive = not positive
            expr = expr.items[1]
        if keyword(expr, 'true') or keyword(expr, 'false'):
            return Literal(None, positive == keyword(expr, 'true'))
        if not form(expr, '=') or len(expr.items) != 3:
            self.fail('expected an equality or negated equality literal', expr)
        a = self.data_term(expr.items[1])
        b = self.data_term(expr.items[2])
        return Literal((a, b), positive)

    def problem(self):
        self.expect('(')
        self.expect('primo-conflicts')
        seen, clauses, conflicts = set(), [], []
        while not keyword(self.token, ')'):
            self.expect('(')
            section = self.token
            if 'conflicts' in seen:
                self.fail('conflicts must be the last section')
            if section.quoted or section.text not in ('version', 'logic', 'signature', 'cnf', 'conflicts'):
                self.fail('unknown problem section')
            name = section.text
            if name in seen:
                self.fail(f'duplicate {name} section')
            self.next()
            if name in ('version', 'logic'):
                if 'signature' in seen:
                    self.fail(f'misplaced {name} section', section)
                self.expect('1' if name == 'version' else 'QF_UF')
            elif name == 'signature':
                if not {'version', 'logic'} <= seen:
                    self.fail('signature must follow version and logic', section)
                while not keyword(self.token, ')'):
                    self.declaration(self.expression())
                if self.sort is None:
                    self.fail('signature must declare one sort', section)
            else:
                if ('signature' if name == 'cnf' else 'cnf') not in seen:
                    self.fail('expected signature, then cnf, then optional conflicts', section)
                head = 'clause' if name == 'cnf' else 'conflict'
                target = clauses if name == 'cnf' else conflicts
                while not keyword(self.token, ')'):
                    expr = self.expression()
                    if not form(expr, head):
                        self.fail(f'expected ({head} LITERAL ...)', expr)
                    target.append(Clause([self.literal(item) for item in expr.items[1:]], expr.line))
            self.expect(')')
            seen.add(name)
        self.expect(')')
        self.expect('')
        if 'cnf' not in seen:
            self.fail('missing cnf section')
        return Problem(self.path, self.signature, self.terms, clauses, conflicts)


def load(path):
    if path == '-':
        return Parser(sys.stdin.read(), '<stdin>').problem()
    with open(path, encoding='utf-8') as stream:
        return Parser(stream.read(), str(path)).problem()


def term_text(problem, root):
    # A work stack avoids recursion and expanded strings for intermediate terms.
    output, work = [], [root]
    while work:
        item = work.pop()
        if isinstance(item, str):
            output.append(item)
            continue
        term = problem.terms[item]
        name = term.function
        if not re.fullmatch(r'[^\s();|"\x00]+', name) or name in ('true', 'false', 'not', '='):
            name = '|' + name + '|'
        if not term.arguments:
            output.append(name)
        else:
            output.extend(('(', name))
            work.append(')')
            for arg in reversed(term.arguments):
                work.extend((arg, ' '))
    return ''.join(output)


def abstraction(problem):
    """Original clauses, followed by negated conflicts; preserve clause IDs.

    No equality reasoning is implicit here: orientation and reflexive atoms
    survive. The only simplifications concern propositional true/false.
    """
    atoms, clauses, origins = {}, [], []
    for kind, group in (('cnf', problem.clauses), ('conflict', problem.conflicts)):
        for index, clause in enumerate(group, 1):
            result, tautology = [], False
            for literal in clause.literals:
                literal = literal.negate() if kind == 'conflict' else literal
                if literal.atom is None:
                    tautology |= literal.positive
                else:
                    variable = atoms.setdefault(literal.atom, len(atoms)+1)
                    result.append(variable if literal.positive else -variable)
            clauses.append(None if tautology else result)
            origins.append((kind, index))
    # Retain a row for every source clause/conflict, even a tautology. If
    # there are no equality atoms, variable 1 is an unused semantic dummy.
    dummy = not atoms and any(clause is None for clause in clauses)
    clauses = [[1, -1] if clause is None else clause for clause in clauses]
    return atoms, clauses, origins, len(atoms) or int(dummy)


def write_dimacs(stream, problem, encoded):
    atoms, clauses, origins, variables = encoded
    stream.write(f'p cnf {variables} {len(clauses)}\n')
    for (a, b), variable in atoms.items():
        text = f'(= {term_text(problem, a)} {term_text(problem, b)})'
        stream.write(f'c atom {variable} {json.dumps(text)}\n')
    if variables and not atoms:
        stream.write('c atom 1 dummy-for-tautologies\n')
    for number, ((kind, index), clause) in enumerate(zip(origins, clauses), 1):
        stream.write(f'c clause {number} {kind} {index}\n')
        stream.write(' '.join(map(str, clause)) + (' ' if clause else '') + '0\n')
