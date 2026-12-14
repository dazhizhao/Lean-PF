# Lean-PF adaptation of LAMM MIT visualization. Changes recorded in NOTICE.
"""Generate a label-safe SVG without changing graph topology or its geometry."""
from pathlib import Path
from collections import defaultdict
from copy import deepcopy
import xml.etree.ElementTree as ET
import re,math,json,sys,os
from PIL import ImageFont
SVG='http://www.w3.org/2000/svg';ET.register_namespace('',SVG)
def tag(s):return '{'+SVG+'}'+s
def kind(e):return e.tag.rsplit('}',1)[-1]
num=re.compile(r'[-+]?(?:\d+\.?\d*|\.\d+)(?:[eE][-+]?\d+)?')
def coords(e):return list(map(float,num.findall(e.get('d',''))))
def bounds(e):
 # For all generated graph paths (M, L, C, Z) the convex hull of path points and Bezier
 # controls, padded by half the stroke width, contains the entire visible element.
 k=kind(e); stroke=0 if e.get('stroke','none')=='none' else float(e.get('stroke-width','1'))/2
 if k=='path':
  p=coords(e); assert len(p)%2==0 and not re.search(r'[aAbBhHqQsStTvV]',e.get('d',''))
  return min(p[::2])-stroke,min(p[1::2])-stroke,max(p[::2])+stroke,max(p[1::2])+stroke
 if k=='circle':
  x,y,r=[float(e.get(a)) for a in ('cx','cy','r')];r+=stroke;return x-r,y-r,x+r,y+r
 raise ValueError(k)
def font(s,bold=False):
 return ImageFont.truetype(os.environ['FONTS']+'/LiberationSans-'+('Bold' if bold else 'Regular')+'.ttf',size=round(s))
def intersect(a,b):
 return a[0]<b[2] and a[2]>b[0] and a[1]<b[3] and a[3]>b[1]
def make(src,dst,style,spread=1.):
 r=ET.parse(src).getroot(); W,H=map(float,(r.get('width'),r.get('height')));els=list(r);labels=[];claimed=set()
 title=next(x for x in els if kind(x)=='text' and (x.text or '').strip()=='LEAN-PF')
 for i,x in enumerate(els):
  if kind(x)!='text' or x is title or i<2:continue
  if kind(els[i-2])!='path' or kind(els[i-1])!='circle':continue
  p,d=els[i-2],els[i-1];xy=coords(p);side='L' if float(d.get('cx'))<W/2 else 'R';label=x.text
  labels.append({'name':label,'side':side,'anchor':xy[:2],'old_y':float(x.get('y')),'fill':x.get('fill','#fff'),'stroke':p.get('stroke','#aaa'),'opacity':p.get('opacity','0.65')})
  claimed.update((i-2,i-1,i))
 graph=[deepcopy(x) for i,x in enumerate(els) if i not in claimed and kind(x) in ('path','circle')]
 assert labels and graph
 if spread!=1:
  # Change only horizontal coordinates. Keep circles round and stroke widths intact.
  for el in graph:
   if kind(el)=='circle':
    el.set('cx',f"{float(el.get('cx'))*spread:.3f}")
   else:
    el.set('d',re.sub(r'(-?[0-9.]+),',lambda m:f'{float(m[1])*spread:.3f},',el.get('d')))
  for label in labels:label['anchor'][0]*=spread
 bb=list(zip(*map(bounds,graph)));minx,miny,maxx,maxy=min(bb[0]),min(bb[1]),max(bb[2]),max(bb[3])
 # Keep the entire graph at native scale. Only extend canvas to reserve label gutters.
 sizes=style['size'];f=font(sizes);margin=style['margin']
 for x in labels:x['width']=math.ceil(f.getlength(x['name']))
 gap=round(.55*sizes)
 def gutter(side):
  return margin+max(x['width'] for x in labels if x['side']==side)+gap+style['clearance']
 leftPad,rightPad=gutter('L'),gutter('R')
 top=bottom=style['vertical_margin'];dx=leftPad-minx;dy=top-miny
 gleft=leftPad;gright=leftPad+maxx-minx;gtop=top;gbottom=top+maxy-miny
 newW=math.ceil(gright+rightPad);newH=math.ceil(gbottom+bottom)
 out=ET.Element(tag('svg'),{'width':str(newW),'height':str(newH),'viewBox':f'0 0 {newW} {newH}'})
 ET.SubElement(out,tag('title')).text='Formalizing Length-Scale Insensitivity in Phase-Field Fracture'
 bg=next(x for x in els if kind(x)=='rect').get('fill')
 ET.SubElement(out,tag('rect'),{'width':str(newW),'height':str(newH),'fill':bg})
 gg=ET.SubElement(out,tag('g'),{'id':'fixed-graph-geometry','transform':f'translate({dx:.2f} {dy:.2f})'})
 for x in graph:gg.append(x)
 # Separate strip assignment and spacing on either side. Keep concept order.
 for side in ('L','R'):
  group=sorted((x for x in labels if x['side']==side),key=lambda x:x['old_y'])
  low=gtop+10;high=gbottom-5;spacing=sizes*style['spacing']
  ys=[max(low,min(high,x['old_y']+dy+sizes*.32)) for x in group]
  for i,y in enumerate(ys):
   if i:ys[i]=max(y,ys[i-1]+spacing)
  for i in reversed(range(len(ys))):
   ys[i]=min(ys[i],high if i==len(ys)-1 else ys[i+1]-spacing)
  assert not ys or ys[0]>=low-1e-6
  for x,y in zip(group,ys):x['y']=y
 textboxes=[];lineboxes=[]
 gg2=ET.SubElement(out,tag('g'),{'id':'callout-leaders'})
 gg3=ET.SubElement(out,tag('g'),{'id':'concept-labels'})
 for i,x in enumerate(labels):
  y=x['y'];a=(x['anchor'][0]+dx,x['anchor'][1]+dy);l=x['side']=='L'; tx=margin if l else newW-margin
  ex=tx+(x["width"]+gap)*(1 if l else -1);ey=y-sizes*.32
  c1=(a[0]+.45*(ex-a[0]),a[1]);c2=(ex-.24*(ex-a[0]),ey)
  d='M%.2f,%.2f C%.2f,%.2f %.2f,%.2f %.2f,%.2f'%(*a,*c1,*c2,ex,ey)
  p=ET.SubElement(gg2,tag('path'),{'d':d,'fill':'none','stroke':x['stroke'],'stroke-width':str(round(.04*sizes,2)),'opacity':'0.66','stroke-linecap':'round'})
  circ=ET.SubElement(gg2,tag('circle'),{'cx':f'{ex:.2f}','cy':f'{ey:.2f}','r':str(round(.082*sizes,2)),'fill':x['stroke'],'opacity':'0.85'})
  x0,x1=(tx,tx+x['width']) if l else (tx-x['width'],tx)
  textboxes.append((x0,y-sizes*1.2,x1,y+sizes*.35));lineboxes.extend([bounds(p),bounds(circ)])
  t=ET.SubElement(gg3,tag('text'),{'id':f'heading-{i}','x':f'{tx:.2f}','y':f'{y:.2f}','text-anchor':'start' if l else 'end','fill':x['fill'],'font-family':'Liberation Sans,Arial,Helvetica,sans-serif','font-size':str(sizes),'font-weight':'400'})
  t.text=x['name']
 graphbox=(gleft-1,gtop-1,gright+1,gbottom+1)
 for i,t in enumerate(textboxes):
  assert t[0]>=0 and t[1]>=0 and t[2]<=newW and t[3]<=newH,(src,t)
  assert not intersect(t,graphbox),(src,t,graphbox)
  assert all(not intersect(t,p) for p in lineboxes),(src,t)
  assert all(not intersect(t,u) for u in textboxes[:i]),(src,t)
 # Compare exactly the titled graph elements from the source and output, including all memberships and imports.
 named=lambda seq:[(kind(e),next((c.text for c in e if kind(c)=='title'),'')) for e in seq if any(kind(c)=='title' for c in e)]
 assert named(graph)==named(list(gg))
 ET.ElementTree(out).write(dst,encoding='utf-8',xml_declaration=True)
 return {'variant':src.name,'canvas':[newW,newH],'graph_bounds':graphbox,'label_count':len(labels),'label_bounds':textboxes,'named_graph_elements':len(named(graph)),'minimum_horizontal_gap':gap-2,'assertions':'No graph, callout stroke, or other text bounding box intersects any text bounding box.'}
