import json, sys
from catalogue import evidence
import tempfile,shutil,subprocess
from pathlib import Path
Path('output').mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir='output') as temp:
    root=Path(temp)
    for f in ['LeanPF.lean','lakefile.toml','lake-manifest.json','lean-toolchain']:
        shutil.copy(f,root)
    for d in ['LeanPF','Test','scripts']: shutil.copytree(d,root/d)
    shutil.copytree('verification',root/'verification')
    (root/'.lake').mkdir()
    (root/'.lake/packages').symlink_to(Path('.lake/packages').resolve())
    if Path('.lake/build').exists():
        shutil.copytree('.lake/build', root/'.lake/build')
    records={}
    for test,text,reason in [('unfinished','example : True := by sorry','Forbidden'),('shortcut','example : True := by admit','Forbidden'),('extra','axiom unsupported : True','Forbidden'),('wrong','import LeanPF\nexample : False := by exact True.intro','mismatch')]:
        (root/'Test/Bad.lean').write_text(text+'\n')
        p=subprocess.run([sys.executable,'scripts/verify.py','check_axioms'],cwd=root,capture_output=True,text=True)
        print(test,p.returncode,(p.stdout+p.stderr)[-340:],flush=True)
        if p.returncode==0 or reason not in (p.stdout+p.stderr): raise SystemExit('Unexpected negative result')
        records[test] = {"exit":p.returncode,"matched":reason}
    evidence(Path('verification/guards.json'),json.dumps(records,indent=2)+'\n',sys.argv[1:]==['--update'])
