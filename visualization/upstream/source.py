"""Read Lean source without running the prover, editing source, or visiting network."""
import re,os,functools,json,hashlib
from pathlib import Path
try:import tomllib
except ImportError:tomllib=None
IDENT=r"(?:[^\W\d][\w\u0080-\uffff'!?]*|«[^»]+»)"
QUAL=IDENT+r'(?:\.'+IDENT+r')*'
DECL=re.compile(r'(?m)^\s*(?:(?:private|protected|local|noncomputable|unsafe|partial|public|nonrec)\s+|@\[[^\]]*\]\s*)*(?:theorem|lemma)\s+('+QUAL+r')')
IMPORT=re.compile(r'(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)')
def mask(s):
 o=[];i=0;depth=0
 while i<len(s):
  c=s[i];pair=s[i:i+2]
  if depth:
   if pair=='/-':depth+=1;o.extend('  ');i+=2;continue
   if pair=='-/':depth-=1;o.extend('  ');i+=2;continue
   o.append('\n' if c=='\n' else ' ');i+=1
  elif pair=='/-':depth=1;o.extend('  ');i+=2
  elif pair=='--':
   j=s.find('\n',i);j=len(s) if j<0 else j;o.extend(' '*(j-i));i=j
  elif c=='"':
   o.append(' ');i+=1
   while i<len(s):
    c=s[i]
    if c=='\\' and i+1<len(s):o.extend('  ');i+=2;continue
    o.append('\n' if c=='\n' else ' ');i+=1
    if c=='"':break
  else:o.append(c);i+=1
 return ''.join(o)
def parse(s):
 s=mask(s);im=[]
 for m in IMPORT.finditer(s):
  for n in re.findall(QUAL,m.group(1)):
   if n not in ('all','meta','public','private') and n not in im:im.append(n)
 return im,[m.group(1) for m in DECL.finditer(s)]
def extract(repo,source_dirs=(),file_hashes=None):
 repo=Path(repo).resolve();roots=[(repo/x).resolve() for x in source_dirs] or [repo]
 if not repo.is_dir():raise ValueError('Repository directory does not exist')
 if not source_dirs and tomllib and (repo/'lakefile.toml').is_file():
  roots.extend((repo/x['srcDir']).resolve() for x in tomllib.loads((repo/'lakefile.toml').read_text()).get('lean_lib',[]) if 'srcDir' in x)
 D={};A={};F={};seen=set()
 for base in sorted(set(roots),key=lambda p:-len(p.parts)):
  if not base.is_relative_to(repo):raise ValueError('Source dir must be within repo')
  for folder,dirs,names in os.walk(base,followlinks=False):
   dirs[:]=[x for x in dirs if not x.startswith('.') and x not in ('build','node_modules','venv')]
   for n in sorted(names):
    if not n.endswith('.lean') or n=='lakefile.lean':continue
    f=Path(folder)/n;key='.'.join(f.relative_to(base).with_suffix('').parts)
    if f.is_symlink() or f.resolve() in seen or not re.fullmatch(QUAL,key):continue
    seen.add(f.resolve())
    if key in D:raise ValueError('Duplicate module '+key)
    raw=f.read_bytes();D[key],A[key]=parse(raw.decode('utf-8'));F[key]=str(f.relative_to(repo))
    if file_hashes is not None:file_hashes[key]=hashlib.sha256(raw).hexdigest()
 return D,A,F
def closure(D,t,p):
 if t not in D or p not in D:raise ValueError('Target and potential must be local Lean module names.')
 depth={};vis=set()
 def visit(n):
  if n in depth:return
  if n in vis:raise ValueError('Import cycle')
  vis.add(n)
  for b in D[n]:
   if b in D:visit(b)
  depth[n]=max((depth[b]+1 for b in D[n] if b in D),default=0);vis.remove(n)
 visit(t)
 if p not in depth:raise ValueError('Potential is not in target import closure')
 @functools.lru_cache(None)
 def path(n):
  if n==p:return (n,)
  pp=[path(b) for b in D[n] if b in depth];pp=[x for x in pp if x];return (n,*max(pp,key=len)) if pp else ()
 return depth,path(t)
