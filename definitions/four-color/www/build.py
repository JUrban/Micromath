#!/usr/bin/env python3
"""Render the Micromath four-color challenge as a static reference page."""

import argparse
from dataclasses import dataclass
from html import escape
import json
from pathlib import Path
import re
from string import Template
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
TOKEN = re.compile(r"\s+|[A-Za-z_]\w*|[0-9]+|[-+*<≤][ⁱ𐞥ʳᶜ]|&&|\|\||=>|\*\*|:=|.", re.S)
VARIABLE = re.compile(r"(?:[XY][01]*|b\d+(?:_[01]+)?)\Z")
PROJECTION = re.compile(r"(?:[XY][01]*|b\d+_[01]*)[01]\Z")
TYPED_OPERATOR = re.compile(r"[-+*<≤][ⁱ𐞥ʳᶜ]\Z")
OPERATORS = {"&&", "||", "=>", "**", "=", "∈", "⊆", "∪", "∩", "@", ","}


@dataclass
class Entry:
    kind: str
    text: str
    symbol: str | None
    index: int


def is_symbol(word):
    return not VARIABLE.fullmatch(word) and (
        word[0].isalpha() or word.isdecimal() or word in OPERATORS or TYPED_OPERATOR.fullmatch(word)
    )


def signature(formula):
    depth = 0
    offset = 0
    for token in TOKEN.findall(formula):
        if token == "=" and depth == 0:
            return formula[:offset].rstrip()
        depth += (token == "(") - (token == ")")
        offset += len(token)
    raise ValueError(f"Missing definition separator in {formula!r}")


def read_dump(dump):
    for index, line in enumerate(dump.splitlines()):
        if not line:
            continue
        kind, _, formula = line.partition(" ")
        if kind == "axiom":
            yield Entry(kind, line, None, index)
        elif kind in {"def", "declare"}:
            head = formula if kind == "declare" else signature(formula)
            projectors = {"X0": "p0", "X1": "p1"}
            symbol = projectors.get(head, next((t for t in TOKEN.findall(head) if is_symbol(t)), None))
            if symbol is None:
                raise ValueError(f"Unrecognized signature {head!r}")
            yield Entry(kind, line, symbol, index)
        else:
            raise ValueError(f"Unrecognized dump row {line!r}")


def anchor(symbol):
    # Use stable IDs for both names and operator glyphs.
    if re.fullmatch(r"[A-Za-z0-9]+", symbol):
        return "symbol-" + symbol
    return "symbol-" + "-".join(f"{ord(char):x}" for char in symbol)


def layout_points(entry, config):
    points = {}
    formula = entry.text
    for item in config["layout"].get(entry.symbol, []):
        target = item["before"]
        if formula.count(target) != 1:
            raise ValueError(f"{entry.symbol}: layout marker must match once: {target!r}")
        points[formula.index(target)] = item
    return points


def symbol_link(word, symbol, tip, index, offset):
    hint = f"tip-{index}-{offset}"
    return (f'<a class="symbol" href="#{anchor(symbol)}" aria-describedby="{hint}">{escape(word)}</a>'
            f'<span class="symbol-tip" role="tooltip" id="{hint}">{escape(tip)}</span>')


def formula_html(entry, entries, config):
    tips = config["symbols"]
    breaks = layout_points(entry, config)
    rendered = []
    level = 0
    offset = 0
    for token in TOKEN.findall(entry.text):
        if offset in breaks:
            item = breaks.pop(offset)
            if rendered and rendered[-1].isspace():
                rendered.pop()
            newline = "\n" + " " * item.get("indent", 2)
            rendered.append(newline)
            if note := item.get("note"):
                rendered.append(f'<span class="formula-note">{escape(note)}</span>{newline}')
        offset += len(token)
        if token in {"(", ")"}:
            if token == ")":
                level -= 1
            if level < 0:
                raise ValueError(f"Unbalanced parentheses in {entry.text!r}")
            rendered.append(f'<span class="paren p{level % 6}">{token}</span>')
            if token == "(":
                level += 1
        elif offset == len(entry.kind):
            rendered.append(f'<span class="keyword">{escape(token)}</span>')
        elif token in entries and not (token == "=" and not level):
            rendered.append(symbol_link(token, token, tips[token], entry.index, offset))
        elif PROJECTION.fullmatch(token):
            projector = "p" + token[-1]
            kind = "first" if token[-1] == "0" else "second"
            base = token[:-1].rstrip("_")
            rendered.append(symbol_link(token, projector, f"The {kind} projection of {base}.", entry.index, offset))
        elif token.isdecimal():
            rendered.append(f'<span class="number">{token}</span>')
        else:
            rendered.append(escape(token))
    if level or breaks:
        raise ValueError(f"Unbalanced formula or misplaced layout marker in {entry.text!r}")
    return "".join(rendered)


def equation(entry, entries, config):
    focus = ' tabindex="0"' if entry.symbol == "challenge" else ""
    return f'<pre class="formula"{focus}><code>{formula_html(entry, entries, config)}</code></pre>'


def reference_row(entry, entries, config, featured=False):
    key = entry.symbol
    attrs = 'class="entry"'
    if key:
        attrs += f' id="{anchor(key)}" tabindex="-1"'
    if featured:
        tip = escape(config["symbols"][key])
        heading = f'<h3><code>{escape(key)}</code></h3><p class="definition-note">{tip}</p>'
    else:
        heading = ""
    return f'<article {attrs}>{heading}{equation(entry, entries, config)}</article>'


def render(dump, config):
    rows = list(read_dump(dump))
    entries = {row.symbol: row for row in rows if row.symbol}
    if sum(row.symbol is not None for row in rows) != len(entries):
        raise ValueError("The dump has more than one declaration or definition of a symbol")
    configured = set(config["featured"]) | set(config["layout"]) | set(config["symbols"])
    if missing := configured - entries.keys():
        raise ValueError(f"Configured symbols missing from the dump: {', '.join(sorted(missing))}")
    if unexplained := entries.keys() - config["symbols"].keys():
        raise ValueError(f"Add explanations for new dump symbols: {', '.join(sorted(unexplained))}")
    # The audited dump emits the axiom base first, with definitions interleaved.
    last_axiom = max(row.index for row in rows if row.kind == "axiom")
    featured = config["featured"]
    if any(entries[key].index <= last_axiom for key in featured):
        raise ValueError("Foundational definitions belong in the axiom block")
    separate = {*featured, "challenge"}
    return Template((HERE / "template.html").read_text(encoding="utf-8")).substitute(
        statement=equation(entries["challenge"], entries, config),
        featured="\n".join(reference_row(entries[key], entries, config, True) for key in featured),
        supporting="\n".join(reference_row(row, entries, config) for row in rows
                            if row.index > last_axiom and row.kind == "def" and row.symbol not in separate),
        foundations="\n".join(reference_row(row, entries, config) for row in rows
                             if row.index <= last_axiom or row.kind != "def"),
        **{key: escape(value, quote=True) for key, value in config["links"].items()},
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("challenge", type=Path, help="ordinary one-universe four-color challenge dump")
    parser.add_argument("--check", action="store_true", help="compare the checked-in site with regenerated output")
    args = parser.parse_args()
    snapshot = args.challenge.read_bytes()
    subprocess.run([ROOT / "definitions/four-color/build-challenge", "--audit-topological", "-"],
                   input=snapshot, check=True)
    dump = subprocess.check_output([ROOT / "print-dump", "--math", "-"], input=snapshot)
    config = json.loads((HERE / "config.json").read_text(encoding="utf-8"))
    html = render(dump.decode("utf-8"), config).encode("utf-8")
    for name, contents in {"index.html": html, "challenge.txt": dump, "challenge.umd": snapshot}.items():
        output = HERE / name
        if args.check:
            if not output.is_file() or output.read_bytes() != contents:
                parser.exit(1, f"{output} needs regeneration\n")
        else:
            output.write_bytes(contents)


if __name__ == "__main__":
    main()
