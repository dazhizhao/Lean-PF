#!/usr/bin/env python3
# Lean-PF adaptation of LAMM MIT visualization. Changes recorded in NOTICE.
"""Rebuild the static Lean-PF atlas from a local Lean checkout."""
import argparse,json,subprocess,sys,hashlib,os,collections
import xml.etree.ElementTree as ET
from pathlib import Path
sys.dont_write_bytecode=True
from source import extract,closure
from vertical import render,PAL
BASE=Path(__file__).parent
TARGET='LeanPF';POTENTIAL='LeanPF.Examples.PhaseField'
VARIANTS=[('axon','axon','axon'),('fold','fold','fold')]
VARIANTS += [(g,c,g+'-'+c) for g in ('dendrite','protein-fibers') for c in ('aurora','chromatin','solar','mineral','orchid')]
VARIANTS += [(g+'-strong',c,g+'-strong-'+c) for g in ('dendrite','protein-fibers') for c in ('volcanic','ultraviolet','prism','noctilux','phase')]
VARIANTS += [(g,c,g+'-'+c) for g in ('arbor','corolla','nautilus','mycelium','cortex','helix') for c in ('noctilux','prism')]
MODES=sorted(set(g for g,c,n in VARIANTS));GENERIC={'mycelium','cortex','helix'}
def git(repo,args):
 try:return subprocess.run(['git','--no-optional-locks','-C',str(repo),*args],check=True,capture_output=True,text=True).stdout.strip()
 except (OSError,subprocess.CalledProcessError):return None
def validate_svg(path,D,A):
 root=ET.parse(path).getroot();graph=next(e for e in root if e.get('id')=='fixed-graph-geometry')
 expected=collections.Counter()
 for n in D:
  expected[('module',n)]+=1
  for d in D[n]:expected[('import',n,d)]+=1
  for d in A[n]:expected[('declaration',n,d)]+=1
 actual=collections.Counter()
 for e in graph:
  title=next((x.text for x in e if x.tag.endswith('}title')),'')
  if not title:continue
  if ' imports ' in title:actual[('import',*title.split(' imports ',1))]+=1
  elif ' contains ' in title:actual[('declaration',*title.split(' contains ',1))]+=1
  else:actual[('module',title)]+=1
 if expected!=actual:raise ValueError('SVG graph nodes/imports/declaration membership differ from fresh source inventory')
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--repo',required=True,type=Path);p.add_argument('--source-dir',action='append',default=[]);p.add_argument('--target',default=TARGET);p.add_argument('--potential',default=POTENTIAL);p.add_argument('--out',required=True,type=Path);p.add_argument('--layout',choices=('all','legacy','vertical',*MODES),default='all');p.add_argument('--palette',choices=('all',*PAL),default='all');p.add_argument('--labels',type=Path,default=BASE.parent/'config/labels.json');p.add_argument('--svg-only',action='store_true');p.add_argument('--width',type=int,default=2200)
 p.add_argument('--require-clean',action='store_true',help='Require an unchanged clean Git checkout for exact commit reproducibility.')
 a=p.parse_args();repo=a.repo.resolve();out=a.out.resolve()
 if out.is_relative_to(repo):p.error('Output must be outside the source checkout')
 commit=git(repo,['rev-parse','HEAD']);status=git(repo,['status','--porcelain','--untracked-files=all']);dirty=None if status is None else bool(status)
 if a.require_clean and (commit is None or dirty):raise ValueError('The checkout is not clean or is not a Git repository. Check out the requested commit before rebuilding.')
 hashes={};D,A,F=extract(repo,a.source_dir,hashes);dep,trace=closure(D,a.target,a.potential);S=set(dep);D={n:[m for m in D[n] if m in S] for n in S};A={n:A[n] for n in S};out.mkdir(parents=True,exist_ok=True)
 sys.path.insert(0,str(BASE.parent/'adapters'))
 from inventory import memberships
 A,priority=memberships(repo,D)
 custom={};custom.update(json.loads(a.labels.read_text()) if a.labels else {});files={};reports=[];renderers={}
 wanted=[(g,c,n) for g,c,n in VARIANTS if (a.layout=='all' or a.layout=='legacy' and g not in GENERIC or a.layout=='vertical' and g in GENERIC or a.layout==g) and (a.palette=='all' or a.palette==c)]
 if not wanted:raise ValueError('No style matches this palette/layout combination.')
 for g,c,n in wanted:
  if n in files:continue
  dest=out/(n+'.svg');reports.append(render(D,A,a.target,a.potential,g,c,dest,custom,priority));validate_svg(dest,D,A);files[n]=dest;renderers[n]='adaptive'
 if not a.svg_only:
  for f in files.values():
   for e,extras in [('png',[f'--export-width={a.width}']),('pdf',[])]:subprocess.run(['inkscape',str(f),f'--export-filename={f.with_suffix("."+e)}',*extras],check=True,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
 imp=out/'modules_full.json';imp.write_text(json.dumps({n:D[n] for n in sorted(S)},indent=2));(out/'declarations.json').write_text(json.dumps({n:A[n] for n in sorted(S)},indent=2))
 digest=hashlib.sha256()
 for n in sorted(S):
  current_hash=hashlib.sha256((repo/F[n]).read_bytes()).hexdigest()
  if current_hash!=hashes[n]:raise RuntimeError('Lean source changed during rendering: '+F[n])
  digest.update(n.encode()+b'\0'+hashes[n].encode()+b'\0')
 if git(repo,['rev-parse','HEAD'])!=commit:raise RuntimeError('Git HEAD changed during rendering; please rerun on a stable checkout')
 result={'target':a.target,'potential':a.potential,'source_commit':commit,'source_tree_dirty':dirty,'source_file_sha256':{n:hashes[n] for n in sorted(S)},'source_content_sha256':digest.hexdigest(),'modules':len(S),'imports':sum(len(D[n]) for n in S),'source_declarations':sum(len(A[n]) for n in S),'selected_import_path':list(trace),'source_files':{n:F[n] for n in sorted(S)},'renderers':renderers,'files':{n:f.name for n,f in files.items()},'verification':reports,'note':'Source imports and kernel declaration memberships; not exact proof-term dependencies or independent Lean build verification.'};manifest=out/'atlas-manifest.json';manifest.write_text(json.dumps(result,indent=2))
 print(json.dumps({k:result[k] for k in ('source_commit','source_content_sha256','modules','imports','source_declarations')},indent=2));print('Rendered',len(files),'variants')
if __name__=='__main__':main()
