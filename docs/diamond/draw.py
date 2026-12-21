"""Print each reduced argument from the same blocks used for the interactive reader."""
from pathlib import Path
import json
p=Path(__file__).resolve().parent
data=json.loads((p/'blocks.json').read_text())
by={r['code']:r for r in data['cards']}
for panel in data['panels']:
    name=panel['name']
    out=[r'\begin{tikzpicture}[x=4.94cm,y=1.12cm,every node/.style={font=\sffamily\footnotesize},edge/.style={-latex,draw=plum,line width=.72pt,rounded corners=2pt}]']
    for k in panel['order']:
        c=by[k]
        x,y=c['xy']
        style='fill=light,draw=lav' if k!='N'+str(panel['target']) else 'fill=light,draw=rose,line width=1.1pt'
        out.append(r'\node[rounded corners=2pt,inner sep=2pt,minimum width=4.65cm,minimum height=7.5mm,align=center,'+style+'] ('+k+') at ('+str(x)+','+str(y)+r') {\bfseries '+c['title']+r'\\[-1pt]{\scriptsize\color{plum}'+k+'}};')
    for k in panel['order']:
        c=by[k]
        for i in c['inputs']:
            x,y=by[i]['xy']
            dx=c['xy'][0]-x
            shift='0' if dx==0 else ('-30' if dx>0 else '30')
            a='('+i+'.north)' if dx==0 else ('([xshift=32pt]'+i+'.north)' if dx>0 else '([xshift=-32pt]'+i+'.north)')
            route=' -- ' if dx==0 else r' -- ++(0,0.16) -| '
            out.append(r'\draw[edge] '+a+route+'([xshift='+shift+'pt]'+k+'.south);')
    out.append(r'\end{tikzpicture}')
    (p/(name+'-graph.tex')).write_text('\n'.join(out)+'\n')
