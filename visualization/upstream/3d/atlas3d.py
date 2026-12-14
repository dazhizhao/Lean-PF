#!/usr/bin/env python3
"""Lift a validated, source-tagged scientific atlas SVG into true 3D.
The front projection retains all prior 2D geometry. Depth is an explicit
deterministic visualization attribute, never a claim about proof semantics.
"""
# Lean-PF adaptation: widen Protein Fibers for slides and transfer SVG radii to both 3D outputs.
import argparse, collections, functools, hashlib, json, math, re
from pathlib import Path
import xml.etree.ElementTree as ET
import numpy as np
NS="{http://www.w3.org/2000/svg}"
def title(e):
 t=e.find(NS+"title");return "" if t is None else t.text or ""
def xy(s):
 return np.array([(float(x),float(y)) for x,y in re.findall(r"([-+]?\d+(?:\.\d+)?),([-+]?\d+(?:\.\d+)?)",s)],float)
def nois(s):return int.from_bytes(hashlib.sha256(str(s).encode()).digest()[:6],"big")/2**48
def digest(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def bez(p,n=18):
 a,b,c,d=p;t=np.linspace(0,1,n)[:,None];return (1-t)**3*a+3*t*(1-t)**2*b+3*t*t*(1-t)*c+t**3*d
def arr(x):return np.round(x,5).tolist()
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument("--svg",type=Path,required=True);p.add_argument("--imports",type=Path,required=True);p.add_argument("--declarations",type=Path,required=True);p.add_argument("--provenance",type=Path);p.add_argument("--target",default="LeanPF");p.add_argument("--potential",default="LeanPF.Examples.PhaseField");p.add_argument("--layout",default="dendrite");p.add_argument("--palette",default="phase");p.add_argument("--out",type=Path,required=True);a=p.parse_args()
 D0=json.loads(a.imports.read_text());A=json.loads(a.declarations.read_text());S=set()
 def visit(n):
  if n in S:return
  S.add(n)
  for v in D0[n]:
   if v in D0:visit(v)
 visit(a.target);assert a.potential in S
 D={n:[b for b in D0[n] if b in S] for n in S}
 @functools.cache
 def level(n):return max((level(v)+1 for v in D[n]),default=0)
 @functools.cache
 def path(n):
  if n==a.potential:return [n]
  pp=[path(v) for v in D[n]];return [n]+max(pp,key=len) if any(pp) else []
 spine=path(a.target);assert spine;sp=set(zip(spine,spine[1:]));spnodes=set(spine);stages={n:level(n) for n in S}
 tree=ET.parse(a.svg).getroot();g=next(e for e in tree if e.get("id")=="fixed-graph-geometry");shift=np.array(list(map(float,re.findall(r"[-+]?\d+(?:\.\d+)?",g.get("transform")))))
 nodes={title(e):e for e in g if e.tag==NS+"circle" and title(e) in S};assert set(nodes)==S
 coords={n:np.array([float(e.get("cx")),float(e.get("cy"))]) for n,e in nodes.items()}
 root,top=coords[a.potential],coords[a.target];yscale=12/(root[1]-top[1]);assert yscale>0
 cx=(root[0]+top[0])/2;cy=(root[1]+top[1])/2
 def front(q):return (np.asarray(q)-[cx,cy])*[yscale,-yscale]
 fp={n:front(q) for n,q in coords.items()};xr=max(abs(x[0]) for x in fp.values())
 groups=sorted({n.split(".")[1] if "." in n else "Umbrella" for n in S})
 color0={n:nodes[n].get("fill") for n in S};centers={}
 # Existing organic front outline preserved. Depth follows smoothly warped,
 # separated namespace strata, plus deterministic per-node placement.
 for n in sorted(S):
  x,y=fp[n];t=np.clip((y+6)/12,0,1);group=n.split(".")[1] if "." in n else "Umbrella"
  theta=2*math.pi*groups.index(group)/len(groups);h=nois(n+" depth")
  axis=.22*math.sin(4*math.pi*t)+.10*math.sin(11*math.pi*t+.2)
  env=.25+max(0,math.sin(math.pi*t))**.65*min(3.1,max(1.9,xr*.76))
  if n in (a.target,a.potential):z=0.
  elif n in spnodes:z=axis
  else:
   if a.layout.startswith("protein"):z=axis+env*(.68*math.sin(2*math.pi*t*1.1+theta)+.28*(2*h-1))
   else:z=axis+env*(.57*math.sin(theta+2.3*t)+.42*(2*h-1))
   # Strongly off-spine lateral strands retain a volumetric (rather than flat) cross-section.
   z+=.24*math.sin(8*t+3*x)*math.sin(math.pi*t)
  centers[n]=np.array([x,y,z],float)
 # Match each callout to the actual module anchor in the prior SVG.
 labs=next(e for e in tree if e.get("id")=="concept-labels");leaders=next(e for e in tree if e.get("id")=="callout-leaders")
 assert 2*len(labs)==len(leaders);labels={}
 for i,e in enumerate(labs):
  anchor=xy(leaders[2*i].get("d"))[0]-shift;n=min(S,key=lambda k:np.linalg.norm(coords[k]-anchor))
  assert np.linalg.norm(coords[n]-anchor)<.35
  labels[n]=(e.text,e.get("fill"),"left" if e.get("text-anchor")=="start" else "right")
 mods=[dict(id=n,pos=arr(centers[n]),radius=round(float(nodes[n].get("r"))*yscale,5),color=color0[n],stage=stages[n],spine=n in spnodes,decl_count=len(A[n]),group=n.split(".")[1] if "." in n else "Umbrella",**({"label":labels[n][0]} if n in labels else {})) for n in sorted(S)]
 imports=[];memb=[];seen=set();actual=collections.Counter()
 expected={(n,v) for n in S for v in D[n]}
 for j,e in enumerate(g):
  name=title(e)
  if " imports " in name:
   n,v=name.split(" imports ",1);assert (n,v) in expected and (n,v) not in seen;seen.add((n,v));assert stages[v]<stages[n]
   q=xy(e.get("d"));assert len(q)%2==0;k=len(q)//2;mid=(q[:k]+q[k:][::-1])*.5
   rad=np.linalg.norm(q[:k]-q[k:][::-1],axis=1)*.5
   if np.linalg.norm(mid[0]-coords[n])<np.linalg.norm(mid[-1]-coords[n]):mid=mid[::-1]
   assert np.linalg.norm(mid[0]-coords[v])<3 and np.linalg.norm(mid[-1]-coords[n])<3
   h=nois(n+v+" bend");u=np.linspace(0,1,len(mid));pure=front(mid)
   # Distinct smoothly curved fibers in depth, with shared node endpoints.
   z=(1-u)*centers[v][2]+u*centers[n][2]
   bend=(2*h-1)*min(1.1,max(.22,.28*np.linalg.norm(centers[n]-centers[v])))
   if (n,v) in sp:bend*=.20
   z+=bend*np.sin(np.pi*u)+.22*bend*np.sin(2*np.pi*u)
   pts=np.column_stack([pure,z]);pts[0]=centers[v];pts[-1]=centers[n]
   width=max(.011,2*float(np.mean(rad))*yscale)
   if (n,v) in sp:width=max(width,.065)
   imports.append(dict(dependency=v,dependent=n,points=arr(pts),color=e.get("fill"),width=round(width,5),opacity=float(e.get("opacity","1")),spine=(n,v) in sp,stage=stages[n],administrative=n==a.target and not (n,v) in sp))
  elif " contains " in name:
   n,d=name.split(" contains ",1);assert n in S
   actual[(n,d)]+=1;q=xy(e.get("d"));assert len(q)==4 and np.linalg.norm(q[0]-coords[n])<.3
   pt=front(bez(q));u=np.linspace(0,1,len(pt));h=nois(n+d+" depth");s=nois(d+n+" spread")
   l=np.linalg.norm(pt[-1]-pt[0]);dz=(2*h-1)*max(.11,min(.68,l*.94))
   z=centers[n][2]+dz*np.sin(u*np.pi/2)+.11*(2*s-1)*np.sin(np.pi*u)
   pts=np.column_stack([pt,z]);pts[0]=centers[n]
   memb.append(dict(module=n,name=d,radius=round(float(g[j+1].get("r"))*yscale,5),points=arr(pts),color=e.get("stroke"),width=round(max(.009,float(e.get("stroke-width"))*yscale),5),opacity=float(e.get("opacity","1")),stage=stages[n]))
 assert seen==expected
 assert actual==collections.Counter((n,d) for n in S for d in A[n])
 if a.layout=="protein-fibers":
  # Use wider transverse spacing for the landscape presentation.
  for point in [m["pos"] for m in mods]+[q for link in imports+memb for q in link["points"]]:
   for axis in (0,2):point[axis]=round(point[axis]*1.38,5)
 prov=json.loads(a.provenance.read_text()) if a.provenance else {}
 # For connector-derived snapshots, verify the source provenance count and
 # inventory identity; a fresh real Git checkout can pass its manifest instead.
 if prov.get("source_blob_sha"):assert set(prov["source_blob_sha"])>=S
 if prov.get("source_files"):
  for m in mods:m["source_path"]=prov["source_files"][m["id"]]
 if prov.get("counts"):
  assert prov["counts"]["modules"]==len(S) and prov["counts"]["imports"]==len(imports)
 out=dict(schema_version=1,source_commit=prov.get("pinned_main_commit",prov.get("source_commit")),source_tree_dirty=prov.get("source_tree_dirty"),source_content_sha256=prov.get("source_content_sha256"),target=a.target,potential=a.potential,layout=a.layout,palette=a.palette,background=next(e.get("fill") for e in tree if e.tag==NS+"rect"),modules=mods,imports=imports,memberships=memb,max_stage=max(stages.values()),spine=list(reversed(spine)),labels=[dict(module=n,text=s,color=c,side=side) for n,(s,c,side) in labels.items()],units={"height":12,"width_definition":"full tube diameter"},audit={"svg_sha256":digest(a.svg),"imports_sha256":digest(a.imports),"declarations_sha256":digest(a.declarations),"modules":len(mods),"imports":len(imports),"memberships":len(memb),"spine_modules":len(spine),"note":"Source module-import edges and named declaration memberships only; depth is artistic spatial organization, not a proof-term or physical coordinate."})
 a.out.parent.mkdir(parents=True,exist_ok=True);a.out.write_text(json.dumps(out,separators=(",",":"),ensure_ascii=False));print(json.dumps(out["audit"],indent=2))
if __name__=="__main__":main()
