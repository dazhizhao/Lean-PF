# Lean-PF adaptation of LAMM MIT visualization. Changes recorded in NOTICE.
"""General-purpose organic multiscale layouts with no invented graph connections."""
from pathlib import Path
from collections import defaultdict
import math,hashlib,json
import numpy as np
from xml.sax.saxutils import escape
from source import closure
from label_safe import make as protect
PAL={
'phase':('#ffffff','#291b36','#481d55','185879 008892 185879 216792 b32867 cb427c 74389c 9845a1 673092 843b9f b32867 9d2258','#185879','#74389c'),
'noctilux':('#000000','#fafafa','#fff0b8','0ed8e7 35a8ff 5979f3 8b63fa d058f6 f65a9f ff6b59 ffad47 ffe36e bbef59 59f6a6 00e6c2','#58d7df','#9e79e8'),
'prism':('#ffffff','#171a30','#611c65','cd2438 e15f14 af8100 809300 17835b 008f89 007db4 2655b6 6438b5 a621a2 c52370 d44786','#1b6f8e','#823ca5')}
PAL.update({
'aurora':('#07121a','#f4f2eb','#fff0bc','44c8ab 7edfb3 b8da6f eccb66 f0a75b e28163 ec8aab ba8cdb 899fe9 5bc5e6 3ae5da 9ad9ae','#80d6c7','#77bbdc'),
'chromatin':('#111018','#f4edf7','#ffe6a4','83a0df 9789d2 b78ad4 d985c7 e18aa9 eb8e7f e9a96e f5cd8d bbd7ad 76c9c1 6cb8dc 79a7dc','#d389df','#7cb9d9'),
'solar':('#090909','#f4f1ea','#f9f6ec','d28a4c e4b866 e0ca8d f3d87d da9154 e77359 dc7c86 ebb3ae a0d8b9 77cbc6 79bacf 99d5d9','#ce9571','#91bfbe'),
'mineral':('#ffffff','#243d40','#603316','276763 45845a 769037 a58b29 b07121 ab4f30 bc6173 885a8e 5e5b9c 4c7494 246d86 287877','#307877','#4d7587'),
'orchid':('#fffdfa','#393047','#7d244b','396e92 4b67a9 746ca9 9468a6 b2659d ba5d87 bb6956 b58245 9d8d48 5a8a70 30827a 377b9b','#885580','#4f7e95'),
'volcanic':('#080808','#f9f6ee','#fff3a6','ff603d ff8d31 ffb745 fadc62 9dd94e 36d28f 24d7cf 39b8ed 6a88ff ab75ef ee6fc1 ff7999','#35b9d4','#a46bdc'),
'ultraviolet':('#090415','#f6ecff','#c8ff86','8d74ff bd7aff ef62df ff579e ff8769 ffc36b f9e969 b7ee5e 55f4ba 26dbe9 48aafa 6579ee','#cb6ce7','#32def2'),
'axon':('#07161e','#ecf4e9','#fff3c3','e27861 f29d49 edc659 b8d075 67d3a8 30bbaf 48bbd0 76b0e8 9398dc b18ed3 d77fa5 e78794','#48a6a0','#8aadd9'),
'fold':('#f7f1e5','#1f312e','#814325','3c4c77 3a6881 418188 6f9288 86945f aa9142 ba833c be6a4e ac5e66 895a70 5a6284 47547b','#3d796b','#526287')
})
def V(x,y):return np.array([x,y],float)
def norm(v):return V(-v[1],v[0])
def unit(v):return v/max(np.linalg.norm(v),1e-9)
def noise(s):return int.from_bytes(hashlib.sha256(str(s).encode()).digest()[:5],'big')/2**40
def mix(a,b,h):
 a=a.lstrip('#');b=b.lstrip('#');return '#'+''.join('%02x'%int(int(a[i:i+2],16)*(1-h)+int(b[i:i+2],16)*h) for i in (0,2,4))
def xy(v):return '%.2f,%.2f'%tuple(v)
def line(p):return 'M'+' L'.join(xy(v) for v in p)
def bez(p,c,d,q):
 t=np.linspace(0,1,36)[:,None];return (1-t)**3*p+3*(1-t)**2*t*c+3*(1-t)*t*t*d+t**3*q
def rib(p,w,h):
 t=np.linspace(0,1,len(p));r=w*(.39+.21*np.sin(np.pi*t)**2+.13*np.cos(2*np.pi*t+h*6))
 v=np.gradient(p,axis=0);n=np.column_stack([-v[:,1],v[:,0]]);n/=np.maximum(np.linalg.norm(n,axis=1)[:,None],1e-8);n*=r[:,None]
 return line(np.concatenate([p+n,(p-n)[::-1]]))+' Z'
def render(D,DECL,target,pot,layout,palette,dest,custom=None,priority=None):
 original_layout=layout;strong=('strong' in layout or layout in ('mycelium','cortex','helix'));layout=layout.replace('-strong','')
 variant={'axon':'mycelium','fold':'helix','dendrite':'cortex','protein-fibers':'helix','arbor':'mycelium','corolla':'cortex','nautilus':'helix'}.get(layout,layout)
 dep,chain=closure(D,target,pot);S=set(dep);spine=set(zip(chain,chain[1:]));pathset=set(chain);maxd=max(dep.values()) or 1
 childs=[n for n in D[target] if n in S];mem=defaultdict(set)
 for i,n in enumerate(childs):
  seen=set();todo=[n]
  while todo:
   a=todo.pop()
   if a in seen:continue
   seen.add(a);mem[a].add(i);todo.extend(b for b in D[a] if b in S)
 primary=chain[1] if len(chain)>1 else target;order=[n for n in childs if n!=primary];lanes=np.linspace(-1,1,len(order)) if len(order)>1 else [-1]
 gslot={childs.index(n):lanes[i] for i,n in enumerate(order)}
 if primary in childs:gslot[childs.index(primary)]=0
 bg,fg,core,colors,stem,secondary=PAL[palette];colors=colors.split();W,H=1130,1530;N={};C={};T={};rank=defaultdict(list)
 full_library=(target=='LeanPF');ns_index={'Foundations':0,'Examples':2,'Wu2018':0,'PhaseField':4,'Gamma':6,'PlaneStress':10}
 for n in S:rank[dep[n]].append(n)
 def center(t):
  if variant=='mycelium':return 563+53*math.sin(2.1*np.pi*t+.2)+35*math.sin(4.5*np.pi*t)
  if variant=='cortex':return 565+23*math.sin(4*np.pi*t)
  return 565+105*math.sin(2.1*np.pi*t-.8)+28*math.sin(4.6*np.pi*t)
 def width(t):
  return 115+200*math.sin(np.pi*t)**.65
 for d,grp in sorted(rank.items()):
  grp=sorted(grp,key=lambda n:(sorted(mem[n]),noise(n),n));shared=[n for n in grp if len(mem[n])!=1 and n not in pathset]
  for n in grp:
   t=d/maxd;h=noise(n);k=noise(n+'j');c=center(t);y=1430-1220*t
   if n in pathset:x=c
   elif len(mem[n])==1:
    g=next(iter(mem[n]));u=gslot.get(g,0);a=g*1.63;e=math.sin(np.pi*t)**.58
    if variant=='mycelium':
     x=c+u*(270+130*math.sin(3.4*np.pi*t+abs(u))**2)*e+20*math.sin(23*t+a)
     y+=17*math.sin(15*t+a)+20*(k-.5)
    elif variant=='cortex':
     x=c+u*(300+95*math.sin(2.6*np.pi*t+abs(u)*2.8))*e+31*math.sin(14*t+a)*e
     y+=37*math.sin(18*t+a)*e+18*(k-.5)
    else:
     x=c+u*300*e*math.cos(3.7*np.pi*t+.5)+67*math.sin(2.6*np.pi*t+a)*e
     y+=46*math.sin(17*t+a)*e+20*(k-.5)
    siblings=[b for b in grp if mem[b]==mem[n] and b not in pathset];si=siblings.index(n);dlt=si-(len(siblings)-1)/2;x+=10*dlt;y+=14*dlt
   else:
    j=shared.index(n);u=(j-(len(shared)-1)/2)*2/max(1,len(shared)-1)
    if len(shared)==1:u=1 if h>.5 else -1
    x=c+u*width(t)*(.55+.45*k)+32*math.sin(t*7+h*8);y+=38*(h-.5)+12*math.sin(j*1.7)
   if layout=="dendrite":x=c+.89*(x-c)
   N[n]=V(max(120,min(1010,x)),y);T[n]=unit(V((center(min(1,t+.01))-center(max(0,t-.01)))/20,-1));C[n]=core if n in pathset else ('#'+colors[next(iter(mem[n]))%len(colors)] if len(mem[n])==1 else mix(stem,secondary,.25+.60*h))
   if full_library and n not in pathset:
    namespace=n.split('.')[1] if '.' in n else 'Prelude';idx=ns_index.get(namespace,3);C[n]=mix('#'+colors[idx%len(colors)],'#'+colors[(idx+1)%len(colors)],.16+.32*h)
 N[pot]=V(center(0),1470);N[target]=V(center(1),166)
 # Geometry-specific fallback embeddings are used only when the original 1D
 # graph changes enough that its tailored templates no longer apply.
 if layout in ('axon','fold','arbor','corolla','nautilus'):
  old=N.copy()
  for n,p in old.items():
   u=(p[0]-565)/430;t=(1420-p[1])/1254
   if layout in ('axon','fold','arbor'):
    if layout=='arbor':N[n]=V(200+1130*t,540+300*u+50*math.sin(t*7));W,H=1530,1080
    elif layout=='axon':N[n]=V(350+470*t+280*u,850-680*t);W,H=1350,1060
    else:N[n]=V(310+600*t+265*u*math.cos(4*t),800-570*t+140*u*math.sin(4*t));W,H=1350,1060
   elif layout=='corolla':
    angle=-.50+4.4*t+1.6*u*(math.sin(math.pi*t)**2)
    rr=max(0,t)*465;N[n]=V(650+rr*math.cos(angle),690+rr*math.sin(angle));W,H=1320,1400
   else:
    angle=0.7+4.3*t;rr=95+max(0,t)*390;N[n]=V(655+rr*math.cos(angle)+155*u,650+rr*math.sin(angle)+80*u);W,H=1320,1400
   T[n]=unit(N[n]-V(W/2,H/2)) if layout in ('corolla','nautilus') else unit(V(1,-.3))

 def path(d,fill='none',stroke='none',w=0,op=1,title=''):
  return f'<path d="{d}" fill="{fill}" stroke="{stroke}" stroke-width="{w:.2f}" opacity="{op:.3f}" stroke-linecap="round" stroke-linejoin="round">'+(f'<title>{escape(title)}</title>' if title else '')+'</path>'
 def circ(p,r,c,op=1,title=''):
  return f'<circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r:.2f}" fill="{c}" opacity="{op:.3f}">'+(f'<title>{escape(title)}</title>' if title else '')+'</circle>'
 svg=[f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}"><title>Formalizing Length-Scale Insensitivity in Phase-Field Fracture</title><rect width="{W}" height="{H}" fill="{bg}"/>'];edges=[]
 for a in sorted(S):
  for b in D[a]:
   if b not in S:continue
   p,q=N[a],N[b];dv=q-p;h=noise(a+b);hi=(a,b) in spine;turn=(.18+.18*h)*(1 if h>.5 else -1)
   if hi:turn=.13*math.sin(h*14)
   c=p+.32*dv+turn*norm(dv);d=q-.28*dv+turn*.66*norm(dv);ps=bez(p,c,d,q);color=core if hi else C[a];w=(8.4+3*h if strong else 4.9+2.3*h) if hi else 1.05+1.75*h
   if full_library and a==target and not hi:color=C[b];w=.75+.75*h
   edges.append((a,b,ps,color,w,hi,h))
 for a,b,ps,c,w,hi,h in edges:svg.append(path(line(ps),stroke=c,w=w*(2.4 if hi else 4.1),op=.012 if full_library and a==target and not hi else .037))
 for a,b,ps,c,w,hi,h in sorted(edges,key=lambda z:(z[5],len(z[2]))):
  svg.append(path(rib(ps,w,h),fill=c,op=.95 if hi else (.21 if full_library and a==target else .59),title=a+' imports '+b))
  if hi:svg.append(path(line(ps),stroke=core if palette in ('phase','prism','mineral','orchid','fold') else '#fffcec',w=.20*w,op=.88))
 for n in sorted(S):
  p=N[n];t=T[n];k=norm(t)
  for j,d in enumerate(DECL.get(n,[])):
   h=noise(n+d);r=noise(d+n);sign=1 if j%2 else -1;weight=priority[d];L=19+63*h+min(30,len(DECL[n]))*.92+weight*8;dv=unit(k*sign*(.45+.68*h)+t*(-.55+1.95*r));q=p+dv*L;cc=mix(C[n],fg,.08+.14*r)
   cmd='M'+xy(p)+' C'+xy(p+t*(.27+.24*noise(d))*L)+' '+xy(q-dv*.32*L+t*(r-.3)*.32*L)+' '+xy(q)
   svg.append(path(cmd,stroke=cc,w=.61+.5*h+.34*weight,op=.40+.17*weight,title=n+' contains '+d));svg.append(circ(q,1.56+1.02*r+.62*weight,cc,.80+.09*weight).replace('<circle ', '<circle stroke="white" stroke-width=".53" '))
 for n in sorted(S,key=lambda n:n in pathset):
  p=N[n];r=6 if n in (target,pot) else 2.3+.28*min(7,math.sqrt(len(DECL.get(n,[]))))
  svg.append(circ(p,r+.6,bg,.92));svg.append(circ(p,r,C[n],.98,n));svg.append(circ(p-V(.2,.34)*r,.31*r,fg,.68))
 svg.append(f'<text x="{W/2}" y="100" fill="{fg}" font-family="Helvetica,Arial,Liberation Sans,sans-serif" font-size="44" font-weight="600">LEAN-PF</text>')
 typography=json.loads((Path(__file__).resolve().parents[1]/'config/typography.json').read_text())
 style=typography.get(layout,typography['dendrite'])
 labels={n:c for n,c in (custom or {}).items() if n in S and n not in typography['search_only']}
 for i,(n,c) in enumerate(sorted(labels.items(),key=lambda a:N[a[0]][1])):
  p=N[n];left=n in style['left'];end=V(180 if left else W-180,p[1]+7);cmd='M'+xy(p)+' C'+xy(p+.4*(end-p))+' '+xy(end-V(.2*(end[0]-p[0]),0))+' '+xy(end);color=C[n]
  svg.append(path(cmd,stroke=color,w=.9,op=.65));svg.append(circ(end,1.8,color));svg.append(f'<text x="{60 if left else W-60}" y="{p[1]:.2f}" fill="{mix(color,fg,.25)}" font-family="Helvetica,Arial,Liberation Sans,sans-serif" font-size="20">{escape(c)}</text>')
 for n in (target,pot):
  p=N[n];svg.append(f'<circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="10" fill="none" stroke="{core}" stroke-width="1.2"/>')
 svg.append('</svg>');raw=dest.with_name(dest.stem+'-raw.svg');raw.write_text(''.join(svg));report=protect(raw,dest,style)
 if layout=='protein-fibers':
  # Mirror the existing transverse spread used for slides in atlas3d.
  # The 3D lift always consumes the unexpanded SVG.
  report=protect(raw,dest.with_suffix('.print.svg'),style,spread=1.38)
 raw.unlink();return report
