#!/usr/bin/env python3
"""Search theorem statements and C proof APIs directly from source, without a build.

This is an index of the repository's registration/function conventions, not a C
compiler or a proof checker. A registered callback does not establish a theorem.
No generated index is stored, so edits are visible on the next invocation.
"""
import argparse
from bisect import bisect_right
from collections import defaultdict
from functools import lru_cache
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
STRING = r'"(?:\\.|[^"\\])*"'
TRIVIA = re.compile(r'//[^\n]*|/\*.*?\*/|' + STRING + r"|'(?:\\.|[^'\\])*'", re.S)
FUNCTION = re.compile(r'^\s*(?P<static>static\s+)?(?:Theorem|Symbol|bool|void|int|size_t)\s+(?P<name>\w+)\s*\([^;{}]*?\)\s*(?P<end>[{;])', re.M)
PROFILE = re.compile(r'\bPROFILE_(?:STATIC_)?PROOF\s*\(\s*(\w+)\s*,')
REGISTER = re.compile(r'\b(?:JORDAN_BINDER_LAW|JORDAN_LAW|CHALLENGE|LAW)\s*\(\s*(' + STRING + r')\s*,\s*(' + STRING + r')')
EXPLICIT = re.compile(r'\{\s*(' + STRING + r')\s*,\s*(' + STRING + r')\s*,\s*\{\s*"challenge\.([^".]+)\.[^"]*"\s*,\s*NULL\s*,\s*\d+\s*,\s*\d+\s*,\s*(\w+)\s*,')
DISPATCH = re.compile(r'!strcmp\s*\(\s*\w+\s*,\s*(' + STRING + r')\s*\)\s*\)\s*return\s+(\w+)\s*;')
CALL_DISPATCH = re.compile(r'!strcmp\s*\(\s*\w+\s*,\s*(' + STRING + r')\s*\)\s*\)\s*(?:result\s*=|return\s+)([^;{}]+);')
FAMILIES = {'jordan': 'topology', 'cardinal': 'cardinals', 'set-theory': 'sets',
            'real': 'reals', 'complex': 'complex', 'rational': 'rationals',
            'universe': 'universes', 'rank': 'ranks'}
ROOTS = {'topology': ['prover/topology/theorems.c'], 'cardinals': ['prover/sets/cardinals.c'],
         'four-color-finitary': ['prover/four-color/theorems.c'],
         'sets': ['prover/sets/theorems.c'], 'arithmetic': ['prover/arithmetic/theorems.c'],
         'reals': ['prover/reals/theorems.c'], 'complex': ['prover/complex/theorems.c'],
         'rationals': ['prover/rationals/theorems.c'], 'universes': ['prover/sets/universe-index.c'],
         'ranks': ['prover/sets/ranks.c'], 'lists': ['prover/lists/theorems.c']}


def blank(s):
    return ''.join('\n' if c == '\n' else ' ' for c in s)


def views(source):
    """Preserve offsets/line numbers while excluding comments and string bodies."""
    text = TRIVIA.sub(lambda m: blank(m[0]) if m[0].startswith(('/',)) else m[0], source)
    code = TRIVIA.sub(lambda m: blank(m[0]), source)
    lines, continued = [], False
    for line in code.splitlines(keepends=True):
        directive = continued or line.lstrip().startswith('#')
        continued = directive and line.rstrip().endswith('\\')
        lines.append(blank(line) if directive else line)
    code = ''.join(lines)
    return text, code


def closing(code, start, left, right):
    depth = 0
    for i in range(start, len(code)):
        if code[i] == left:
            depth += 1
        elif code[i] == right:
            depth -= 1
            if depth == 0:
                return i + 1
    raise ValueError(f'unbalanced {left} at offset {start}')


def location(path, source, offset):
    return {'path': path, 'line': bisect_right(source['lines'], offset)}


def cstring(s):
    # Registration names/descriptions use ordinary quoted UTF-8 C strings.
    # json handles the shared escapes, including escaped quotation marks.
    try:
        return json.loads(s)
    except json.JSONDecodeError:
        return s[1:-1]


@lru_cache(maxsize=None)
def family_for(path):
    p = Path(path)
    if p.parts[:2] in [('definitions', 'four-color'), ('prover', 'four-color')]:
        return 'four-color-finitary' if p.name != 'four-color.c' else 'four-color'
    if p.parts[:2] in [('definitions', 'jordan'), ('prover', 'jordan'), ('prover', 'topology')]:
        return 'topology'
    name = p.stem.removesuffix('-challenges')
    if p.parts[0] == 'definitions':
        return FAMILIES.get(name, name)
    return p.parts[1] if len(p.parts) > 1 else ''


def make_index(root=ROOT):
    sources = {}
    for directory in ('definitions', 'prover'):
        for p in sorted((root / directory).rglob('*')):
            if p.suffix not in ('.c', '.h', '.inc'):
                continue
            source = p.read_text()
            text, code = views(source)
            sources[p.relative_to(root).as_posix()] = dict(source=source, text=text, code=code,
                lines=[0] + [m.end() for m in re.finditer('\n', source)], warnings=[])
    def end_of(path, start, left, right):
        try:
            return closing(sources[path]['code'], start, left, right)
        except ValueError:
            sources[path]['warnings'].append(f'{path}:{location(path, sources[path], start)["line"]}: incomplete {left}{right}; entry skipped')
            return None
    # Follow implementation includes to resolve private .inc callbacks in their
    # actual family. Header declarations are indexed separately below.
    family_files = defaultdict(set)
    def visit(family, path):
        if path in family_files[family] or path not in sources:
            return
        family_files[family].add(path)
        for included in re.findall(r'^\s*#include\s+"([^"]+)"', sources[path]['text'], re.M):
            if not included.endswith(('.c', '.inc')):
                continue
            for candidate in ((root / path).parent / included, root / included):
                try:
                    relative = candidate.resolve().relative_to(root.resolve()).as_posix()
                except ValueError:
                    continue  # Includes outside the repository are not indexed.
                if relative in sources:
                    visit(family, relative)
                    break
    for family, roots in ROOTS.items():
        for path in roots:
            visit(family, path)
    for path in sources:
        if path.startswith(('prover/topology/', 'prover/jordan/', 'prover/graphs/')) and path.endswith('.c'):
            visit('topology', path)

    functions = defaultdict(list)
    declarations = defaultdict(list)
    for path, src in sources.items():
        code = src['code']
        for m in FUNCTION.finditer(code):
            pos = m.start() + len(m[0]) - len(m[0].lstrip())
            # Ignore macro definitions continued from a preceding line.
            if code[max(0, pos-3):pos].strip().endswith('\\'):
                continue
            entry = dict(name=m['name'], location=location(path, src, pos), static=bool(m['static']),
                         signature=' '.join(src['source'][pos:m.end()-1].split()))
            if m['end'] == '{':
                end = end_of(path, m.end()-1, '{', '}')
                if end is None:
                    continue
                entry['end_line'] = bisect_right(src['lines'], end-1)
                entry['body'] = src['text'][m.end():end-1]
                functions[m['name']].append(entry)
            elif path.endswith('.h'):
                declarations[m['name']].append(entry)
        for m in PROFILE.finditer(code):
            start = code.index('(', m.start())
            end = end_of(path, start, '(', ')')
            if end is None:
                continue
            brace = end
            while brace < len(code) and code[brace].isspace():
                brace += 1
            if brace == len(code) or code[brace] != '{':
                continue  # A macro declaration, not an implementation.
            args_start = code.index('(', m.end())
            args_end = closing(code, args_start, '(', ')')
            end = end_of(path, brace, '{', '}')
            if end is None:
                continue
            functions[m[1]].append(dict(name=m[1], location=location(path, src, m.start()),
                static='STATIC' in m[0], signature=f"Theorem {m[1]}{src['source'][args_start:args_end]}",
                end_line=bisect_right(src['lines'], end-1), body=src['text'][brace+1:end-1]))
        # Definition recipes commonly expose their entry point through GET.
        if path.startswith('definitions/'):
            for m in re.finditer(r'^GET\s*\(\s*(require_\w+)\s*,', src['text'], re.M):
                functions[m[1]].append(dict(name=m[1], location=location(path, src, m.start()),
                    static=False, signature=f'Symbol {m[1]}(DefinitionState *)',
                    end_line=bisect_right(src['lines'], m.end()-1), body=''))

    macro_builders = defaultdict(list)
    for path, src in sources.items():
        if path.startswith('definitions/'):
            for m in re.finditer(r'\bLAW\(\s*(\w+)\s*,', src['text']):
                macro_builders[(family_for(path), 'challenge_'+m[1])].append(dict(location=location(path,src,m.start())))

    dispatch = defaultdict(list)
    for path, src in sources.items():
        if path.startswith('prover/'):
            for m in DISPATCH.finditer(src['text']):
                dispatch[cstring(m[1])].append((m[2], location(path, src, m.start())))
            # Some families dispatch by calling a getter, optionally wrapping its
            # kernel equality as a proposition. Follow only these known wrappers;
            # do not guess a callback from arbitrary calls inside a branch.
            for m in CALL_DISPATCH.finditer(src['text']):
                expression=m[2].strip()
                while True:
                    call=re.match(r'(\w+)\s*\(',expression)
                    if not call:break
                    name=call[1]
                    if name not in ('proof_equation','eq_introduce'):
                        if name in functions:
                            dispatch[cstring(m[1])].append((name,location(path,src,m.start())))
                        break
                    try:end=closing(expression,call.end()-1,'(',')')
                    except ValueError:break
                    if expression[end:].strip():break
                    expression=expression[call.end():end-1].strip()

    def locate_functions(name, family, preferred=None):
        all_found = functions.get(name, [])
        if preferred:
            local = [e for e in all_found if e['location']['path'] == preferred]
            if local:
                return local
        return [e for e in all_found if e['location']['path'] in family_files[family]
                or family_for(e['location']['path']) == family]

    dependency_cache = {}
    def prerequisites(entry):
        key = (entry['location']['path'], entry['location']['line'])
        if key in dependency_cache:
            return dependency_cache[key]
        body = entry['body']
        found = set(re.findall(r'\b(\w+)_challenge\s*\(\s*"([^"\n]+)"', body))
        arrays = {m[1]: re.findall(STRING, m[2]) for m in re.finditer(
            r'\b(\w+)\s*\[\s*\]\s*=\s*\{([^{}]*)\}', body)}
        for family, variable in re.findall(r'\b(\w+)_challenge\s*\(\s*(\w+)\s*\[', body):
            for name in arrays.get(variable, []):
                found.add((family, cstring(name)))
        result = [{'family': FAMILIES.get(f.replace('_', '-'), f), 'name': n}
                  for f, n in sorted(found)]
        dependency_cache[key] = result
        return result

    entries = []
    for path, src in sources.items():
        if not path.startswith('definitions/'):
            continue
        records = []
        for m in REGISTER.finditer(src['text']):
            start = src['code'].index('(', m.start())
            end = end_of(path, start, '(', ')')
            if end is None:
                continue
            tail = re.search(r',\s*(\w+)\s*\)$', src['text'][start:end])
            if tail:
                records.append((m.start(), cstring(m[1]), cstring(m[2]), family_for(path), tail[1]))
        for m in EXPLICIT.finditer(src['text']):
            records.append((m.start(), cstring(m[1]), cstring(m[2]), FAMILIES.get(m[3], m[3]), m[4]))
        for pos, name, description, family, builder in records:
            builders = locate_functions(builder, family, path)
            if not builders:
                builders = macro_builders.get((family, builder), [])
            proofs, bindings = [], []
            for callback, loc in dispatch.get(name, []):
                if loc['path'] not in family_files[family] and family_for(loc['path']) != family:
                    continue
                bindings.append(dict(callback=callback, **loc))
                for fun in locate_functions(callback, family, loc['path']):
                    if not fun['location']['path'].startswith('prover/'):
                        continue
                    proofs.append(dict(name=callback, **fun['location'], end_line=fun['end_line'],
                                       prerequisites=prerequisites(fun)))
            entries.append(dict(kind='theorem', name=name, family=family, description=description,
                registration=location(path, src, pos), builder=builder,
                statements=[dict(e['location'], **({'end_line':e['end_line']} if 'end_line' in e else {})) for e in builders], proofs=proofs, bindings=bindings,
                status='callback registered' if bindings else 'no direct callback found'))
    for name, instances in functions.items():
        for fun in instances:
            path = fun['location']['path']
            if not path.startswith('prover/') and not name.startswith('require_'):
                continue
            headers = declarations.get(name, []) if not fun['static'] else []
            # Internal headers publish a team/module interface, not a public API.
            visibility = ('local' if fun['static'] else
                'public' if any('internal' not in e['location']['path'] for e in headers) else
                'internal' if headers else 'unpublished')
            families = [f for f, files in family_files.items() if path in files]
            entries.append(dict(kind='definition' if path.startswith('definitions/') else 'helper',
                name=name, family=families[0] if len(families)==1 else family_for(path),
                visibility=visibility, signature=fun['signature'], location=fun['location'],
                declarations=[e['location'] for e in headers], end_line=fun['end_line'],
                prerequisites=prerequisites(fun)))
    return sorted(entries, key=lambda e: (e['kind'], e['name'], e['family'])), sources


def search(entries, query, kind=None, family=None, visibility=None, uses=None, exact=None):
    words = re.findall(r'\w+', ' '.join(query).lower().replace('_', ' '))
    selected = []
    for e in entries:
        if kind and e['kind'] != kind or family and e['family'] != family:
            continue
        if visibility and e.get('visibility') != visibility or exact and e['name'] != exact:
            continue
        if uses:
            dependencies = e.get('prerequisites', []) + [d for p in e.get('proofs', []) for d in p['prerequisites']]
            if not any(d['name'] == uses for d in dependencies):
                continue
        haystack = ' '.join(str(e.get(k, '')) for k in ('name', 'description', 'signature', 'family')).lower().replace('_', ' ')
        if all(w in haystack for w in words):
            selected.append(e)
    # Exact names first, then matches in the name before description/signature.
    joined = '-'.join(query)
    return sorted(selected, key=lambda e: (e['name'] != joined,
        -sum(w in e['name'].lower().replace('_', ' ') for w in words), {'theorem': 0, 'definition': 1, 'helper': 2}[e['kind']], e['name']))


def address(loc):
    return f"{loc['path']}:{loc['line']}"


def card_example(entry, sources):
    """One source call site, not a generated or claimed-checked proof example."""
    if entry['kind']=='theorem':
        pattern = re.compile(r'\b(?:topology_implication|topology_truth|topology_exact_truth|real_truth|integer_truth|cardinal_truth)\s*\([^;\n]*?"' + re.escape(entry['name']) + r'"[^;\n]*')
    else:
        pattern = re.compile(r'\b' + re.escape(entry['name']) + r'\s*\([^;\n]*')
    excluded = entry.get('proofs', []) + ([dict(entry['location'], end_line=entry['end_line'])] if 'location' in entry else [])
    for path, source in sources.items():
        if not path.startswith('prover/') or not path.endswith(('.c','.inc')):
            continue
        for match in pattern.finditer(source['text']):
            line = source['source'].count('\n', 0, match.start())+1
            if any(loc['path']==path and loc['line']<=line<=loc.get('end_line',loc['line']) for loc in excluded):
                continue
            snippet=source['source'][match.start():match.end()]
            return f'{path}:{line}: {snippet[:360]}' + (' ...' if len(snippet)>360 else '')
    return 'No direct application found by the source index.'


def card_statement(entry, state):
    """Definition-only rendering; never loads a prover or declares a proof checked."""
    builders = {'topology':'jordan', 'sets':'set-theory', 'cardinals':'cardinal',
                'universes':'universe', 'arithmetic':'arithmetic', 'reals':'real',
                'rationals':'rational', 'complex':'complex'}
    builder=ROOT/'definitions'/('build-'+builders[entry['family']]+'-challenge')
    with tempfile.TemporaryDirectory(prefix='proof-card-') as directory:
        dump=Path(directory)/'statement.umd'
        log=Path(directory)/'render.log'
        printed=Path(directory)/'statement.txt'
        with log.open('wb') as errors:
            subprocess.run([str(builder),entry['name'],str(state.resolve()),str(dump)],
                           cwd=ROOT, stdout=errors, stderr=errors, check=True, timeout=60)
            with printed.open('wb') as output:
                subprocess.run([str(ROOT/'print-dump'),'--math','--names','all',str(dump)],
                               cwd=ROOT, stdout=output, stderr=errors, check=True, timeout=60)
        with printed.open() as stream:
            statements=[line.rstrip() for line in stream
                        if re.match(r'^def (?:challenge =|\(challenge(?:\s|\)))',line)]
        if len(statements)!=1:
            raise ValueError('expected exactly one rendered challenge definition')
        return statements[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('query', nargs='*', help='case-insensitive words; all must match')
    parser.add_argument('--kind', choices=['theorem', 'helper', 'definition'])
    parser.add_argument('--family', help='e.g. topology, cardinals, sets, reals, arithmetic')
    parser.add_argument('--visibility', choices=['public', 'internal', 'local', 'unpublished'])
    parser.add_argument('--uses', help='direct named prerequisite (literal or local string-array declarations)')
    exact=parser.add_mutually_exclusive_group()
    exact.add_argument('--show', metavar='NAME', help='exact name, with source excerpts and direct prerequisites')
    exact.add_argument('--card', metavar='NAME', help='compact statement/layout source, prerequisites and one application')
    parser.add_argument('--state', type=Path, help='with --card: render theorem from this dump using the existing definition-only builder')
    parser.add_argument('--limit', type=int, default=20, help='maximum results (default 20; 0 means all)')
    parser.add_argument('--json', action='store_true', help='machine-readable results and total match count')
    args = parser.parse_args()
    if args.state and (not args.card or not args.state.is_file()):
        parser.error('--state needs --card and an existing dump')
    if args.card and args.json:
        parser.error('use --show --json for the structured source record')
    if args.limit < 0:
        parser.error('limit must be nonnegative')
    entries, sources = make_index()
    matches = search(entries, args.query, args.kind, args.family, args.visibility, args.uses, args.show or args.card)
    shown = matches[:args.limit] if args.limit else matches
    warnings = sorted({w for source in sources.values() for w in source['warnings']})
    if args.json:
        print(json.dumps({'matches': len(matches), 'results': shown, 'warnings': warnings}, ensure_ascii=False, indent=2))
        return
    for warning in warnings:
        print('warning: ' + warning, file=sys.stderr)
    for e in shown:
        print(f"{e['kind']} {e['name']} [{e['family']}; {e.get('visibility', e.get('status', ''))}]")
        if e['kind'] == 'theorem':
            print('  ' + e['description'])
            for loc in e['statements'] or [e['registration']]:
                print('  statement: ' + address(loc))
            for proof in e['proofs']:
                print(f"  proof: {address(proof)} ({proof['name']})")
            if not e['proofs']:
                print('  registration: ' + address(e['registration']))
            locations = e['statements'] + e['proofs']
            deps = [d for proof in e['proofs'] for d in proof['prerequisites']]
        else:
            print('  ' + e['signature'])
            print('  source: ' + address(e['location']))
            for loc in e['declarations']:
                print('  declared: ' + address(loc))
            locations, deps = [dict(e['location'], end_line=e['end_line'])], e['prerequisites']
        if args.card:
            dependencies=', '.join(sorted({d['name'] for d in deps})) or 'none found'
            print('  direct named prerequisites (source-indexed, not transitive): ' +
                  dependencies[:1200] + (' ... (--show for all)' if len(dependencies)>1200 else ''))
            print('  application: ' + card_example(e, sources))
            statement_locs=e.get('statements', locations)
            if statement_locs:
                loc=statement_locs[0]
                lines=sources[loc['path']]['source'].splitlines()
                excerpt='\n'.join(lines[loc['line']-1:min(loc.get('end_line',loc['line']),loc['line']+11)])
                print('  statement/layout source: ' + address(loc))
                print(excerpt[:1800])
                if len(excerpt)>1800 or loc.get('end_line',0)>loc['line']+11:
                    print('  ... (source excerpt limited; --show for more)')
            if args.state:
                if e['kind']!='theorem': parser.error('--state rendering requires a theorem')
                try:
                    statement=card_statement(e,args.state)
                except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
                    parser.error(f'statement rendering failed: {error}; build the definition builder and print-dump first')
                print('  rendered statement (not evidence of a proof):\n' + statement[:6000])
                if len(statement)>6000: print('  ... (rendering limited; use builder and print-dump for full statement)')
            else:
                print('  Use --state DUMP to render the statement; no prover is invoked.')
        if args.show:
            if deps:
                print('  direct named prerequisites: ' + ', '.join(sorted({d['name'] for d in deps})))
            for loc in locations:
                lines = sources[loc['path']]['source'].splitlines()
                end = min(loc.get('end_line', loc['line']+12), loc['line']+79)
                print('  --- ' + address(loc))
                for line in range(loc['line'], end+1):
                    if line <= len(lines):
                        print(f'{line:5}: {lines[line-1]}')
                if loc.get('end_line', end) > end:
                    print('  ... (excerpt limited to 80 lines)')
    print(f"{len(matches)} matches" + (f"; showing {len(shown)} (use --limit 0 for all)" if len(shown)<len(matches) else ''))
    if not matches:
        print('No source-index match; this is not a claim that no such theorem exists.')


if __name__ == '__main__':
    main()
