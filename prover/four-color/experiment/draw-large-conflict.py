#!/usr/bin/env python3
"""Illustrate a retained bulk conflict; exhaustive host checks, not a kernel proof."""
import argparse
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).parent
ROOT = HERE.parents[2]


def module(name):
    spec = importlib.util.spec_from_file_location(name, HERE / (name + '.py'))
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def extensions(graph, boundary_colors):
    """Count original-graph extensions without fixing any interior colors."""
    adjacency = [set() for _ in range(graph['vertices'])]
    for a, b in graph['edges']:
        adjacency[a].add(b)
        adjacency[b].add(a)
    colors = dict(boundary_colors)
    free = set(range(graph['vertices'])) - colors.keys()
    def visit():
        if not free:
            return 1
        options = {v: set(range(4)) - {colors[u] for u in adjacency[v] if u in colors}
                   for v in free}
        v = min(free, key=lambda v: (len(options[v]), v))
        free.remove(v)
        count = 0
        for c in sorted(options[v]):
            colors[v] = c
            count += visit()
        colors.pop(v, None)
        free.add(v)
        return count
    assert all(colors[a] != colors[b] for a, b in graph['edges']
               if a in colors and b in colors)
    return visit()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, default=ROOT / 'build/four-color/cf219-separators-final')
    parser.add_argument('--output', type=Path, default=HERE.parent / 'figures/cf219-large-conflict')
    args = parser.parse_args()
    manifest = json.loads((args.input / 'theory-inputs.json').read_text())
    graph = manifest['graph']
    block = next(b for b in manifest['bulk'] if b['original_clause'] == 3012)
    row = next(r for r in map(json.loads, (args.input / 'separators.classification.jsonl').read_text().splitlines())
               if r['clause_id'] == 3012)
    fixed = {(-lit - 1) // 4: (-lit - 1) % 4 for lit in block['literals']}
    first, second = row['separation_model'], row['other_model']
    assert len(fixed) == 13 and set(graph['ring']) - fixed.keys() == {12}
    assert [v for v in range(graph['vertices']) if first[v] != second[v]] == [12]
    assert first[12] == 0 and second[12] == 2
    survey = module('separator-survey')
    for colors in (first, second):
        survey.audit_model(graph, block['literals'], colors)
    witnesses = json.loads((args.input / 'separators.witnesses.json').read_text())['witnesses']
    witness = witnesses[row['separation_witness']]
    survey.audit_witness(graph, witness)
    assert survey.applies(witness, first)
    assert not any(survey.applies(w, second) for w in witnesses)
    counts = [extensions(graph, {v: colors[v] for v in graph['ring']}) for colors in (first, second)]
    assert counts == [1, 0]
    assert witness['region'] == [2, 6] and witness['swap'] == [2, 3]
    repaired = first.copy()
    for v in witness['region']:
        if repaired[v] in (2, 3):
            repaired[v] = 5 - repaired[v]
    assert all(repaired[a] != repaired[b] for a, b in graph['edges'])
    assert all(repaired[v] == first[v] for v in graph['ring'])

    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    from matplotlib.lines import Line2D
    from matplotlib.patches import Patch
    matplotlib.rcParams['svg.fonttype'] = 'none'
    xy = module('draw-configuration').layout(graph)
    palette = ['#efbf47', '#286eb0', '#218252', '#8946ab']
    ring_edges = {tuple(sorted(e)) for e in zip(graph['ring'], graph['ring'][1:] + graph['ring'][:1])}
    fig, axes = plt.subplots(1, 3, figsize=(19, 9))
    fig.suptitle('cf219: a 13-literal conflict retained by the SAT proof', fontsize=22, weight='bold', y=.97)
    titles = ['The actual partial assignment', 'Completion A: v12 is yellow (0)', 'Completion B: v12 is green (2)']
    for i, (ax, title) in enumerate(zip(axes, titles)):
        colors = fixed if i == 0 else dict(enumerate(first if i == 1 else second))
        # Thick purple segments show the relevant (2,3) components. In B both
        # endpoint components meet the boundary (at v15 and v12 respectively).
        highlight = set() if i == 0 else {(2, 6)} if i == 1 else {(1, 3), (3, 15), (2, 6), (6, 12)}
        for a, b in graph['edges']:
            edge = tuple(sorted((a, b)))
            special = edge == (1, 2)
            ax.plot(xy[[a, b], 0], xy[[a, b], 1],
                    color='#cf3434' if special else '#76408d' if edge in highlight else '#556e7d' if edge in ring_edges else '#b6bec2',
                    lw=3.5 if special or edge in highlight else 1.8 if edge in ring_edges else 1.1, zorder=1)
        if i == 1:
            ax.scatter(xy[[2, 6], 0], xy[[2, 6], 1], s=1450, c='#c5eadb', zorder=0)
        for v in range(graph['vertices']):
            known = v in colors
            label = f'v{v}\n{colors[v]}' if known else f'v{v}\n?'
            ax.text(*xy[v], label, ha='center', va='center', fontsize=9.5,
                    color='white' if known and colors[v] else '#26343c',
                    weight='bold' if v in fixed or v in (1, 2, 12) else 'normal',
                    bbox=dict(boxstyle='circle,pad=.25', fc=palette[colors[v]] if known else '#f1f3f4',
                              ec='#111' if v == 12 else '#4b5960', lw=2.5 if v == 12 else 1), zorder=3)
        ax.set_title(title, fontsize=14, pad=20)
        ax.set_aspect('equal'); ax.axis('off')
        ax.set_xlim(-1.18, 1.18); ax.set_ylim(-1.18, 1.18)
    captions = [
        'Only the 13 colored boundary vertices are premises.\nAll interior colors and v12 are unspecified.\nThe red edge is contracted: v1 = v2.',
        'Swap green / purple in S = {v2, v6}.\nIts frontier is entirely yellow / blue.\nThe boundary stays fixed; the red edge is repaired.',
        'The same swap now reaches boundary vertex v12.\nThere are ZERO original interior colorings\nwith this whole boundary fixed.']
    for ax, caption in zip(axes, captions):
        ax.text(.5, -.04, caption, transform=ax.transAxes, ha='center', va='top', fontsize=12, linespacing=1.5)
    handles = [Patch(color=palette[q], label=f'color {q}') for q in range(4)]
    handles += [Patch(facecolor='#f1f3f4', edgecolor='#4b5960', label='unspecified'),
                Line2D([0], [0], color='#cf3434', lw=3, label='contracted edge')]
    fig.legend(handles=handles, ncol=6, loc='lower center', bbox_to_anchor=(.5, .105), frameon=False, fontsize=12)
    fig.text(.5, .065, 'The clause excludes the LEFT pattern under the common bad-exterior assumption, for every completion.',
             ha='center', fontsize=13, weight='bold')
    fig.text(.5, .025, 'The right panels are examples, not additional premises. The exterior and its Kempe connectivity are not drawn.\n'
             'The complete conflict still needs the bulk Kempe argument; this drawing is a host-checked diagnostic, not its proof.',
             ha='center', fontsize=11)
    fig.subplots_adjust(left=.025, right=.975, top=.86, bottom=.31, wspace=.17)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    for ext in ('svg', 'pdf', 'png'):
        fig.savefig(str(args.output) + '.' + ext, dpi=150, facecolor='white')
    record = dict(configuration='cf219', original_clause=3012, clause=block['literals'],
                  partial_colors=fixed, classification=block['classification'],
                  graph=graph, completion_A=first, completion_B=second,
                  separator_witness=witness, repaired_A=repaired,
                  original_extensions_with_fixed_boundary=counts,
                  scope='Host-checked illustration. The full bulk conflict remains a kernel proof obligation.')
    Path(str(args.output) + '.json').write_text(json.dumps(record, indent=2) + '\n')
    print('Checked retained clause, both contracted completions, separator repair, and exhaustive extension counts 1 / 0.')


if __name__ == '__main__':
    main()
