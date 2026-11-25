#!/usr/bin/env python3
"""Draw one fixed exterior argument; the interior appears only at the end."""
import argparse
import importlib.util
import json
from pathlib import Path

HERE=Path(__file__).parent
ROOT=HERE.parents[2]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--input',type=Path,default=ROOT/'build/four-color/cf219-exterior-argument/argument.json')
    p.add_argument('--output',type=Path,default=HERE.parent/'figures/cf219-exterior-argument')
    args=p.parse_args();r=json.loads(args.input.read_text());g=r['graph'];ring=g['ring']
    spec=importlib.util.spec_from_file_location('drawing',HERE/'draw-configuration.py')
    drawing=importlib.util.module_from_spec(spec);spec.loader.exec_module(drawing);xy=drawing.layout(g)
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    from matplotlib.patches import Patch
    matplotlib.rcParams['svg.fonttype']='none'
    palette=['#efbf47','#286eb0','#218252','#8946ab']
    states=[r['example']['before']]+[s['after'] for s in r['steps']]
    fig,axes=plt.subplots(1,5,figsize=(22,6.5))
    fig.suptitle('cf219: three exterior component swaps, then choose an interior coloring',fontsize=20,weight='bold',y=.98)
    for i,ax in enumerate(axes):
        colors=dict(zip(ring,states[min(i,3)]));moving=set()
        if i<3:moving={ring[v] for v in r['steps'][i]['component']}
        if i<4:
            edges=[(ring[a],ring[b]) for a,b in r['outside_index_edges']];vertices=ring
        else:
            colors.update({int(v):c for v,c in r['interior_witness'].items()});edges=g['edges'];vertices=range(g['vertices'])
        for a,b in edges:
            selected=i==4 and {a,b}==set(g['contract'][0]);active=a in moving and b in moving
            ax.plot(xy[[a,b],0],xy[[a,b],1],color='#c83232' if selected else '#1f2930' if active else '#a6b1ba',
                    lw=3 if selected or active else 1,zorder=1)
        for v in vertices:
            ax.text(*xy[v],f'v{v}\n{colors[v]}',ha='center',va='center',fontsize=8.5,
                    color='#26313a' if colors[v]==0 else 'white',weight='bold',
                    bbox=dict(boxstyle='circle,pad=.24',fc=palette[colors[v]],ec='#111' if v in moving else '#667580',
                              lw=3 if v in moving else .7),zorder=3)
        ax.set_aspect('equal');ax.set_xlim(-1.16,1.16);ax.set_ylim(-1.16,1.16);ax.axis('off')
        if i<3:
            step=r['steps'][i];a,b=step['colors'];members=', '.join('v'+str(ring[v]) for v in step['component'])
            ax.set_title(f'Exterior after {i} swaps',fontsize=13,pad=18)
            ax.text(.5,-.08,f'Next: swap {a} / {b}\non {{{members}}}',transform=ax.transAxes,ha='center',va='top',fontsize=12)
        elif i==3:
            ax.set_title('Exterior after 3 swaps',fontsize=13,pad=18)
            ax.text(.5,-.08,'Boundary now admits\nan interior extension',transform=ax.transAxes,ha='center',va='top',fontsize=12)
        else:
            ax.set_title('Choose the interior freely',fontsize=13,pad=18)
            ax.text(.5,-.08,'Original edge repaired:\nv1 = 1, v2 = 2',transform=ax.transAxes,ha='center',va='top',fontsize=12)
    fig.legend(handles=[Patch(color=palette[c],label=f'color {c}') for c in range(4)],ncol=4,loc='lower center',bbox_to_anchor=(.5,.11),frameon=False)
    fig.text(.5,.09,'The first four disks depict the SAME specified exterior. The last disk depicts the interior, glued along equal boundary labels.',ha='center',fontsize=11)
    fig.text(.5,.025,'Each outlined pair is one entire exterior bichromatic component. Independent exhaustive search proves this initial coloring needs at least 3 swaps.\n'
             'The same fixed argument works for all 5 labeled exterior colorings satisfying its minimized premises; this is not a proof for every exterior.',ha='center',fontsize=11)
    fig.subplots_adjust(left=.015,right=.985,top=.82,bottom=.29,wspace=.12)
    for ext in ('svg','pdf','png'):fig.savefig(str(args.output)+'.'+ext,dpi=150,facecolor='white')
    Path(str(args.output)+'.json').write_text(json.dumps(r,indent=2)+'\n')


if __name__=='__main__':main()
