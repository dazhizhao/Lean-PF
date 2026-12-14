"""Run from the project root. Fail closed on missing sources, tests, or compiled modules."""
import json, re, sys, subprocess, shlex
from catalogue import check_catalogue, public_theorems, evidence
from pathlib import Path as P
import os, hashlib
from concurrent.futures import ThreadPoolExecutor

def require(ok,msg):
    if not ok: raise SystemExit(msg)

def run(*cmd, stdin=None):
    print('+',shlex.join(cmd),flush=True)
    p=subprocess.run(cmd,input=stdin,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    # The structured extractor output includes references outside the project.
    # Keep terminal diagnostics and the audit summary in the human-facing log.
    if 'Test/Integrity.lean' in cmd:
        print('\n'.join(l for l in p.stdout.splitlines() if not l.startswith(
            ('PFA|','PFC|','PFG|','PFM|','PFV|'))), flush=True)
    else:
        print(p.stdout,flush=True)
    require(p.returncode==0, f'FAILED ({p.returncode})')
    return p.stdout

def module(f): return '.'.join(f.with_suffix('').parts)
def sources():
    files=sorted(P('LeanPF').rglob('*.lean'))
    root=P('LeanPF.lean').read_text()
    names={module(f) for f in files}
    require(names and set(re.findall(r'(?m)^public import (LeanPF\.\S+)\s*$',root))==names,'Root import mismatch')
    tests=sorted(P('Test').rglob('*.lean'))
    require({'Test.Axioms','Test.Integrity','Test.Resultant'} <= {module(f) for f in tests},'Missing audit')
    for f in [P('LeanPF.lean'),*files,*tests]:
        require(not re.search(r'\b(sorry|admit|sorryAx|axiom|native_decide)\b',f.read_text()),f'Forbidden declaration in {f}')
    return files,tests

def verify(mode, update=False):
    files,tests=sources()
    run('lake','build')
    # Obtain the search path once while retaining one kernel process per module.
    os.environ["LEAN_PATH"] = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"],text=True).strip()
    for pkg in json.loads(P('lake-manifest.json').read_text())['packages']:
        rev=run('git','-C','.lake/packages/'+pkg['name'],'rev-parse','HEAD')
        require(rev.strip()==pkg['rev'],'Lock mismatch: '+pkg['name'])
    lib=P('.lake/build/lib/lean')
    actual={module(f.relative_to(lib)) for f in lib.rglob('LeanPF*.olean')} | {module(f.relative_to(lib)) for f in (lib/'LeanPF').rglob('*.olean')}
    require(actual=={'LeanPF',*map(module,files)},f'Unexpected compiled set: {actual}')
    if mode in ['check','check_axioms']:
        printed = set()
        public = set()
        for source in [P('LeanPF.lean'),*files]:
            public.update(public_theorems(source))
        if mode == "check":
            def strict(f):
                run("lean","-DwarningAsError=true",str(f))
            with ThreadPoolExecutor(max_workers=2) as pool:
                list(pool.map(strict,[P("LeanPF.lean"),*files]))
        for f in tests:
            s=run('lean','-DwarningAsError=true',str(f))
            if f.name=='Axioms.lean':
                lines=re.findall(r"'([^\n]+?)' depends on axioms: \[([^\]]+)\]",s)
                lines += [(n,"") for n in re.findall(r"'([^\n]+?)' does not depend on any axioms",s)]
                expected=re.findall(r'^#print axioms (\S+)',f.read_text(),re.MULTILINE)
                require(len(expected)>=11 and len(expected)==len(lines)==len(set(expected))
                        and {n for n,_ in lines}==set(expected),'Incomplete printed audit')
                printed = {n for n,_ in lines}
                require(public <= printed, f'Public theorems not audited: {public-printed}')
                for n,deps in lines:
                    require(not deps or set(deps.split(', ')) <= {'propext','Classical.choice','Quot.sound'},n)
            if f.name=='Integrity.lean':
                require('Checked ' in s,'Missing declaration audit')
                integrity = s
        repeated = run('lean','-DwarningAsError=true','Test/Integrity.lean')
        check_catalogue(integrity,files,printed,repeated,update)
    if mode in ['check','check_replay']:
        def replay(f):
            name=module(f)
            if any(module(x).startswith(name+'.') for x in files):
                require(re.fullmatch(r'LeanPF(\.\w+)+',name),'Unsupported module name')
                code = f'import LeanChecker\n#eval do\n  replayFromImports `{name}\n  IO.println "replayed {name}"\n'
                output=run('lean','--stdin',stdin=code)
                require(output.strip()=='replayed '+name,'Missing parent replay')
                return name,'replayFromImports'
            s=run('leanchecker','--verbose',name)
            require(s.splitlines()==['replaying '+name],'Replay mismatch')
            return name,'leanchecker (single leaf)'
        with ThreadPoolExecutor(max_workers=2) as pool:
            replayed = dict(pool.map(replay, files))
        require('replayed LeanPF' in run('lean','-DwarningAsError=true','scripts/Root.lean'),'Root replay missing')
        replayed['LeanPF'] = 'replayFromImports'
        evidence(P('verification/replay.json'), json.dumps(replayed,indent=2)+'\n', update)
    freeze=json.loads(P("verification/freeze.json").read_text())
    sources_hash="".join(f"{p}  {hashlib.sha256(p.read_bytes()).hexdigest()}\n"
                         for p in sorted([P("LeanPF.lean"),*files,*tests]))
    require(hashlib.sha256(sources_hash.encode()).hexdigest()==freeze["release_sha256"],
            "Mathematical source fingerprint mismatch")
    print('PASS',mode)

if __name__ == "__main__":
    import argparse
    cli=argparse.ArgumentParser()
    cli.add_argument("mode",choices=["check","check_axioms","check_replay"])
    cli.add_argument("--update",action="store_true",help="Replace recorded verification evidence")
    args=cli.parse_args()
    verify(args.mode, args.update)
