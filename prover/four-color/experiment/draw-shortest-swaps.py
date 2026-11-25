#!/usr/bin/env python3
"""Draw and independently verify an exact three-component-swap cf219 example."""
import argparse
from collections import deque
import importlib.util
import json
from pathlib import Path

HERE=Path(__file__).parent
ROOT=HERE.parents[2]


def neighbors(colors,edges):
    adjacency=[set() for _ in colors]
    for a,b in edges:adjacency[a].add(b);adjacency[b].add(a)
    for a in range(4):
        for b in range(a+1,4):
            remaining={v for v,c in enumerate(colors) if c in (a,b)}
            while remaining:
                root=min(remaining);component={root};pending=[root]
                for v in pending:
                    for u in adjacency[v]:
                        if u in remaining and u not in component:component.add(u);pending.append(u)
                remaining-=component
                after=tuple((a+b-c) if v in component else c for v,c in enumerate(colors))
                yield after,(a,b),sorted(component)


def verify(record):
    graph=record['graph'];a,b=graph['contract'][0]
    edges=[tuple(e) for e in graph['edges'] if set(e)!={a,b}]
    initial=tuple(record['example']['before']);current=initial
    assert current[a]==current[b] and all(current[u]!=current[v] for u,v in edges)
    for step in record['example']['steps']:
        after=tuple(step['after'])
        assert (after,tuple(step['colors']),step['component']) in list(neighbors(current,edges))
        assert all(after[u]!=after[v] for u,v in edges)
        current=after
    assert current[a]!=current[b]
    # Independently search all individual component swaps, without palette
    # quotienting. This proves the lower bound for the displayed coloring.
    depth=record['example']['minimum_swaps'];assert depth==len(record['example']['steps'])
    todo=deque([(initial,0)]);seen={initial};levels=[1]+[0]*depth
    first_goal=None
    while todo:
        colors,d=todo.popleft()
        if colors[a]!=colors[b]:first_goal=d;break
        if d==depth:continue
        for after,_,_ in neighbors(colors,edges):
            if after not in seen:seen.add(after);todo.append((after,d+1));levels[d+1]+=1
    assert first_goal==depth,(first_goal,depth)
    return {'independent_minimum':first_goal,'discovered_states_by_depth':levels}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input',type=Path,default=ROOT/'build/four-color/cf219-depths/exterior-example.json')
    parser.add_argument('--graph',type=Path,default=ROOT/'build/four-color/cf219-separators-final/theory-inputs.json')
    parser.add_argument('--output',type=Path,default=HERE.parent/'figures/cf219-shortest-swaps')
    args=parser.parse_args();record=json.loads(args.input.read_text())
    if 'graph' not in record:
        graph=json.loads(args.graph.read_text())['graph'];record['interior_edges']=graph['edges']
        graph['edges']=sorted(set(map(tuple,graph['edges']))|set(map(tuple,record['exterior_edges'])))
        record['graph']=graph
    record['independent_check']=verify(record)
    spec=importlib.util.spec_from_file_location('drawing',HERE/'draw-configuration.py')
    drawing=importlib.util.module_from_spec(spec);spec.loader.exec_module(drawing)
    graph=record['graph'];inside=record['interior_edges'];outside=record['exterior_edges']
    xy=drawing.layout(dict(graph,edges=inside))
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    from matplotlib.patches import Patch
    matplotlib.rcParams['svg.fonttype']='none'
    palette=['#efbf47','#286eb0','#218252','#8946ab']
    example=record['example'];states=[example['before']]+[s['after'] for s in example['steps']]
    ring_edges={tuple(sorted(e)) for e in zip(graph['ring'],graph['ring'][1:]+graph['ring'][:1])}
    fig,axes=plt.subplots(2,4,figsize=(20,12),gridspec_kw={'height_ratios':[1,.66]})
    fig.suptitle('cf219 with a specified exterior: exactly THREE whole-component swaps',fontsize=21,weight='bold',y=.98)
    for i,colors in enumerate(states):
        moving=set(example['steps'][i]['component']) if i<3 else set()
        for row in (0,1):
            ax=axes[row,i];edges=inside if row==0 else list(ring_edges)+outside
            vertices=range(graph['vertices']) if row==0 else graph['ring']
            for a,b in edges:
                selected={a,b}==set(graph['contract'][0]);active=a in moving and b in moving
                ax.plot(xy[[a,b],0],xy[[a,b],1],color='#ce3434' if selected else '#202b34' if active else '#aab3ba',
                        lw=3 if selected or active else 1.1,zorder=1)
            for v in vertices:
                ax.text(*xy[v],f'v{v}\n{colors[v]}',ha='center',va='center',fontsize=8 if row==0 else 7.5,
                        color='#27333a' if colors[v]==0 else 'white',weight='bold',
                        bbox=dict(boxstyle='circle,pad=.23',fc=palette[colors[v]],ec='#111' if v in moving else '#8a949c',
                                  lw=2.8 if v in moving else .6),zorder=3)
            ax.set_aspect('equal');ax.set_xlim(-1.15,1.15);ax.set_ylim(-1.15,1.15);ax.axis('off')
        if i<3:
            step=example['steps'][i];a,b=step['colors']
            axes[0,i].set_title(f'State {i}: swap {a} / {b}\noutlined component',fontsize=13,pad=10)
            desc=', '.join('v'+str(v) for v in step['component'])
            axes[1,i].text(.5,-.08,f'Swap {i+1}: {{{desc}}}',transform=axes[1,i].transAxes,ha='center',fontsize=10)
        else:axes[0,i].set_title('State 3: repaired\nv1 = 1, v2 = 0',fontsize=13,pad=10)
    fig.text(.015,.68,'INSIDE',rotation=90,fontsize=12,weight='bold')
    fig.text(.015,.29,'OUTSIDE',rotation=90,fontsize=12,weight='bold')
    fig.legend(handles=[Patch(color=palette[c],label=f'color {c}') for c in range(4)],loc='lower center',ncol=4,bbox_to_anchor=(.5,.075),frameon=False)
    fig.text(.5,.055,'The lower disk is the exterior fan centered at v9. Equal boundary labels in the two rows identify the SAME vertices.',ha='center',fontsize=11)
    fig.text(.5,.025,'Each outlined set is one entire bichromatic component of the combined graph with v1-v2 removed.\n'
             'Exhaustive shortest-path search verifies that no one-swap or two-swap repair exists for the initial coloring.',ha='center',fontsize=11,weight='bold')
    fig.subplots_adjust(left=.035,right=.985,top=.89,bottom=.145,wspace=.10,hspace=.12)
    for ext in ('svg','pdf','png'):fig.savefig(str(args.output)+'.'+ext,dpi=150,facecolor='white')
    Path(str(args.output)+'.json').write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(record['independent_check']))


if __name__=='__main__':main()
