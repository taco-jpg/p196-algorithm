from pathlib import Path
import sys, os, shutil, hashlib, json, subprocess, time, resource, re

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (8 << 30, 8 << 30))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))

name = sys.argv[1]
module = 'P196.HitPhaseWidth.' + name
p = Path(module.replace('.','/'))
src, obj, audit = p.with_suffix('.lean'), p.with_suffix('.olean'), Path(name + 'Audit.lean')
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', src.read_text())
cmd = ['lean','-j1','-DautoImplicit=false','-DwarningAsError=true','-DElab.async=false']
Path('logs').mkdir(exist_ok=True)
for action, args, target in [('compile',cmd+['-o',str(obj),str(src)],src),('replay',['lean4checker','-v',module],obj),('audit',cmd+[str(audit)],audit)]:
    if action=='audit' and not audit.is_file():
        continue
    tag=Path('logs')/(name+'-'+action)
    if tag.with_suffix('.json').exists():
        assert sha(target) == json.loads(tag.with_suffix('.json').read_text())['inputs'][str(target)]
        continue
    if action=='compile':
        assert not obj.exists()
    inputs={str(f):sha(f) for f in [target,src]+sorted(Path('P196').rglob('*.olean'))}
    start=time.monotonic()
    try:
        out=subprocess.run(args,env={**os.environ,'LEAN_PATH':str(Path.cwd())},capture_output=True,text=True,timeout=1180,preexec_fn=limits)
        rc,so,se=out.returncode,out.stdout,out.stderr
    except subprocess.TimeoutExpired as ex:
        rc,so,se=124,(ex.stdout or b'').decode(),(ex.stderr or b'').decode()
    elapsed=time.monotonic()-start
    unchanged=all(sha(f)==h for f,h in inputs.items())
    rec=dict(command=args,tool=sha(shutil.which(args[0])),inputs=inputs,unchanged=unchanged,exit=rc,seconds=elapsed,object=sha(obj) if obj.is_file() else None,stdout=so,stderr=se)
    if rc or not unchanged:
        Path('failures').mkdir(exist_ok=True)
        tag=Path('failures')/(tag.name+'-'+str(time.time_ns()))
        if target.suffix=='.lean':
            shutil.copyfile(target,tag.with_suffix('.lean.in'))
    tag.with_suffix('.json').write_text(json.dumps(rec,indent=2)+'\n')
    print(str(tag),rc,round(elapsed,3),rec['object'],flush=True)
    if so or se:
        print(so if action!='replay' or rc else so[-400:],se,flush=True)
    if rc or not unchanged:
        sys.exit(rc or 1)
