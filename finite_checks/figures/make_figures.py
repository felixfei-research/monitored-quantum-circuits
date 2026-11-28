#!/usr/bin/env python3
"""Draw the exact A graph and a valid anchored interface; no raster AI art.

Uses the deterministic independently audited graph constructor. Run from any
directory with Python, NumPy, and matplotlib. Outputs vector PDF and SVG.
"""
from pathlib import Path
import sys
import json
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'verification/sources'))
from independent_geometry_checks import completed_graph, edge

coords, gates, outputs, real, boundary, fine, triangles, incidence, faces = completed_graph(
    8, 4, bottom_chain=True)
coords = {v: np.array(p, dtype=float)/2 for v,p in coords.items()}
spins = {v: int(coords[v][0] >= 3.5) for v in gates}
spins.update({v:int(i >= 4) for i,v in enumerate(outputs)})
anchor = edge(outputs[3],outputs[4])
enter = anchor
face = incidence[anchor][0]
crossed = [anchor]
points = [sum((coords[v] for v in anchor))/2]
while True:
    tri = triangles[face]
    points.append(sum((coords[v] for v in tri))/3)
    mixed = [edge(u,v) for u,v in zip(tri,tri[1:]+tri[:1]) if spins[u]!=spins[v]]
    assert len(mixed)==2 and enter in mixed
    ex = next(e for e in mixed if e!=enter)
    crossed.append(ex)
    points.append(sum((coords[v] for v in ex))/2)
    if len(incidence[ex])==1:
        break
    face,enter = next(i for i in incidence[ex] if i!=face),ex
assert len(crossed)==len(set(crossed))
assert sum(e in real for e in crossed)>=4

plt.rcParams.update({'font.family':'DejaVu Serif','mathtext.fontset':'stix',
                     'font.size':8.5,'pdf.fonttype':42,'svg.fonttype':'none'})
fig, axes = plt.subplots(1,2,figsize=(7.1,3.15))
blue,orange,red = '#245979','#b3632a','#a81e37'
for k,ax in enumerate(axes):
    if k==0:
        pentagon=next(f for f in faces if len(f)==5)
        ax.add_patch(Polygon([coords[v] for v in pentagon],closed=True,
                             facecolor='#e4edf3',edgecolor='none',zorder=0))
    for e in sorted(real,key=lambda e:sorted(e)):
        a,b=sorted(e); p=np.array([coords[a],coords[b]])
        ax.plot(p[:,0],p[:,1],color='#2b343c',lw=.8,zorder=1)
    for e in sorted(boundary,key=lambda e:sorted(e)):
        a,b=sorted(e); p=np.array([coords[a],coords[b]])
        ax.plot(p[:,0],p[:,1],color='#8e969d',ls=(0,(4,3)),lw=.8,zorder=1)
    if k==1:
        for e in sorted(fine-real-boundary,key=lambda e:sorted(e)):
            a,b=sorted(e); p=np.array([coords[a],coords[b]])
            ax.plot(p[:,0],p[:,1],color='#a7aeb4',ls=':',lw=1,zorder=1)
        p=np.array(points)
        ax.plot(p[:,0],p[:,1],color=red,lw=1.8,zorder=3)
    for v in gates+outputs:
        color = (blue if spins[v]==0 else orange) if k else '#26333c'
        if v in outputs:
            color=blue if outputs.index(v)<4 else orange
        ax.scatter(*coords[v],s=43 if k else 27,c=color,
                   edgecolors='white',linewidths=.55,zorder=4)
        if k:
            ax.text(*coords[v], '+' if spins[v] else '−',
                    color='white',ha='center',va='center',fontsize=6.5,
                    fontweight='bold',zorder=6)
    for a,b,label,color in [(0,3,'A',blue),(4,7,'C',orange)]:
        ax.plot([a,b],[5.37,5.37],color=color,lw=1.3)
        ax.text((a+b)/2,5.5,'$'+label+'$',color=color,ha='center',va='bottom',fontsize=9)
    ax.scatter(3.5,5,s=29,c=red,zorder=5)
    ax.text(3.5,5.15,r'$e_*$',color=red,ha='center',va='bottom',fontsize=8)
    ax.text(-.72,5.8,'(a)' if k==0 else '(b)',fontsize=9,fontweight='bold')
    ax.set_xlim(-.85,7.4); ax.set_ylim(.65,6.0);ax.set_aspect('equal');ax.axis('off')
for t in range(1,5):
    axes[0].text(-.48,t,f'$t={t}$',ha='right',va='center',fontsize=7,color='#59636b')
axes[0].text(3.5,.38,'Potential-wire graph',ha='center',fontsize=8)
axes[1].text(3.5,.38,'Triangulation and rooted interface',ha='center',fontsize=8)
fig.subplots_adjust(left=.045,right=.99,top=.96,bottom=.10,wspace=.06)
dest=Path(__file__).resolve().parent
for ext in ('pdf','svg','png'):
    fig.savefig(dest/f'finite_graph_and_interface.{ext}',dpi=200,bbox_inches='tight',
                metadata={'Creator':'AI-assisted exact graph visualization'} if ext=='pdf' else None)
(dest/'figure_geometry.json').write_text(json.dumps({
    'L':8,'T':4,'gate_vertices':len(gates),'real_wires':len(real),
    'boundary_dummy_edges':len(boundary),'bounded_faces':len(faces),
    'triangles':len(triangles),'selected_interface_real_crossings':sum(e in real for e in crossed),
    'selected_interface_all_crossings':len(crossed),
    'crossed_edges':[[list(v) for v in sorted(e)] for e in crossed]},indent=2)+'\n')
print('Created exact finite graph and interface figures.')
