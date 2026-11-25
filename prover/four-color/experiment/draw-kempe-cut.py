#!/usr/bin/env python3
"""A concrete cf219 cut-recoloring example; visualization and host checks only."""
import argparse
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).parent
ROOT = HERE.parents[2]


def load(name):
    spec = importlib.util.spec_from_file_location(name, HERE / (name + '.py'))
    module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--catalog', type=Path, default=ROOT / 'build/four-color/reference/configurations.v')
    parser.add_argument('--output', type=Path, default=HERE.parent / 'figures/cf219-kempe-cut')
    args = parser.parse_args()
    drawing = load('draw-configuration')
    _, program, indices = next(row for row in load('bulk-input').read_catalog(args.catalog) if row[0] == 'cf219')
    graph = drawing.configuration(program, indices)
    assert graph['contract'] == [(1, 2)]
    region = {1, 3}
    separator = {v for a, b in graph['edges'] if (a, b) != (1, 2)
                 for u, v in ((a, b), (b, a)) if u in region and v not in region}
    assert separator == {0, 4, 5, 7, 8, 13, 15, 16}
    assert not region.intersection(graph['ring'])
    # A SAT model of the contracted diagram, including the existing lex clauses.
    # It witnesses that the displayed partial assignment is not a local clash.
    full = [0, 2, 2, 3, 0, 1, 3, 0, 1, 1, 0, 2, 0, 1, 3, 1, 0, 3, 2, 3, 2, 2]
    assert full[1] == full[2] == 2
    assert all(full[a] != full[b] for a, b in graph['edges'] if (a, b) != (1, 2))
    assert all(full[v] in (0, 1) for v in separator)
    changed = [5 - c if v in region and c in (2, 3) else c for v, c in enumerate(full)]
    assert all(changed[a] != changed[b] for a, b in graph['edges'])
    assert all(changed[v] == full[v] for v in graph['ring'])
    # Verify the fixed-palette model respects the same vertex order as the SAT
    # experiment. No assumption that a selected edge has color zero is used.
    order = list(dict.fromkeys([0] + graph['ring'] + list(range(graph['vertices']))))
    maximum = -1
    for v in order:
        assert full[v] <= maximum + 1
        maximum = max(maximum, full[v])

    import numpy as np
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    from matplotlib.patches import Ellipse, Patch
    from matplotlib.lines import Line2D
    matplotlib.rcParams['svg.fonttype'] = 'none'
    xy = drawing.layout(graph)
    palette = ['#e8ae34', '#2d72b8', '#22845d', '#8b4cb3']
    shown = separator | region | {2}
    boundary = {tuple(sorted(e)) for e in zip(graph['ring'], graph['ring'][1:] + graph['ring'][:1])}
    fig, axes = plt.subplots(1, 2, figsize=(16, 8.8))
    fig.suptitle('cf219: a local Kempe repair from a partial coloring', fontsize=19, weight='bold', y=.98)
    for ax, colors, title in zip(axes, (full, changed), ('Before: v1 = v2 = 2 at the contracted edge', 'After: swap 2 and 3 only in R = {v1, v3}')):
        d = xy[3] - xy[1]; center = (xy[1] + xy[3]) / 2
        ax.add_patch(Ellipse(center, np.linalg.norm(d) + .22, .21,
                             angle=np.degrees(np.arctan2(d[1], d[0])),
                             facecolor='#bde8d7', edgecolor='#3e7c6a', alpha=.5,
                             linestyle='--', linewidth=1.5, zorder=0))
        for a, b in graph['edges']:
            marked = (a, b) == (1, 2)
            ax.plot(xy[[a, b], 0], xy[[a, b], 1],
                    color='#c83d35' if marked else '#577c91' if (a, b) in boundary else '#9aa1a7',
                    linewidth=3 if marked else 1.7 if (a, b) in boundary else 1.15, zorder=1)
        for v in range(graph['vertices']):
            known = v in shown
            ax.text(*xy[v], f'v{v}', ha='center', va='center', fontsize=10,
                    color='white' if known and colors[v] else '#25313d',
                    weight='bold' if v in region or v == 2 else 'normal',
                    bbox=dict(boxstyle='circle,pad=.28',
                              fc=palette[colors[v]] if known else '#eef0f2',
                              ec='#182c3c' if v in region else '#667581', lw=1.6 if v in region else .8), zorder=3)
        ax.set_title(title, fontsize=12.5, pad=15)
        ax.set_aspect('equal'); ax.set_xlim(-1.14, 1.14); ax.set_ylim(-1.14, 1.14); ax.axis('off')
    handles = [Patch(color=palette[q], label=f'color {q}') for q in range(4)]
    handles += [Patch(facecolor='#eef0f2', edgecolor='#667581', label='unknown / unneeded'),
                Line2D([0], [0], color='#c83d35', lw=3, label='selected edge v1-v2')]
    fig.legend(handles=handles, loc='lower center', ncol=6, bbox_to_anchor=(.5, .165), frameon=False, fontsize=10)
    fig.text(.5, .12, 'S = {v0, v4, v5, v7, v8, v13, v15, v16}: every vertex of S avoids colors 2 and 3.',
             ha='center', fontsize=11)
    fig.text(.5, .08, 'Apart from v1-v2, every edge leaving R ends in S. Both vertices of R are interior.',
             ha='center', fontsize=11)
    fig.text(.5, .035, 'Therefore the swap preserves every other edge and the entire boundary.\n'
             'This pattern is impossible under the hypothesis that the original graph plus its exterior is uncolorable.',
             ha='center', fontsize=11, weight='bold')
    fig.subplots_adjust(top=.89, bottom=.24, left=.035, right=.965, wspace=.10)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    for suffix in ('.svg', '.pdf', '.png'):
        fig.savefig(str(args.output) + suffix, dpi=160, facecolor='white')
    record = dict(configuration='cf219', region=sorted(region), separator=sorted(separator),
                  selected_edge=[1, 2], swap=[2, 3], displayed_vertices=sorted(shown),
                  complete_witness_before=full, complete_witness_after=changed,
                  necessary_color_premises='v1=2 and every separator vertex avoids 2,3; v3=3 is illustrative only',
                  conclusion='A coloring of the contracted graph and its exterior yields a coloring of the original graph with the same boundary.',
                  scope='Host-checked illustration; not a kernel proof or a claim that all retained blocks have one-switch witnesses.')
    Path(str(args.output) + '.json').write_text(json.dumps(record, indent=2) + '\n')
    print('Verified cut, valid contracted coloring, repaired full coloring, unchanged boundary and lex order.')


if __name__ == '__main__':
    main()
