from pathlib import Path
import hashlib, os, json, sys, time, resource, subprocess, shutil
name,stage,tag=sys.argv[1:]
mod="P196.Direct196Nongrowth."+name
src=Path(mod.replace('.','/')+'.lean')
obj=src.with_suffix('.olean')
audit=Path('audit')/(name+"Audit.lean")
rec=Path("receipts")/name
rec.mkdir(parents=True,exist_ok=True)
log=rec/(tag+"."+stage+".json")
assert not log.exists()
tools=Path.cwd().parent.parent
lean=tools/'lean-4.19.0-linux/bin/lean'
chk=tools/'rot-checker/.lake/build/bin/lean4checker'
def digest(f):
 b=f.read_bytes()
 return dict(git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),sha256=hashlib.sha256(b).hexdigest(),size=len(b))
def limit():
 resource.setrlimit(resource.RLIMIT_AS,(8<<30,8<<30))
env=dict(os.environ,LEAN_PATH=str(Path.cwd()),LEAN_SYSROOT=str(lean.parent.parent),LEAN_NUM_THREADS='1')
env["PATH"]=str(lean.parent)+':'+env['PATH']
base=[str(lean),'-j1','-DautoImplicit=false','-DwarningAsError=true','-DElab.async=false']
argv={'compile':base+['-o',str(obj),str(src)],'audit':base+[str(audit)],'replay':[str(chk),'-v',mod]}[stage]
deps=set()
def collect(q):
 for line in q.read_text().splitlines():
  if line.startswith("import P196."):
   b=Path(line.split()[1].replace('.','/')+'.olean')
   if b not in deps:
    deps.add(b)
    collect(b.with_suffix('.lean'))
collect(src)
bind={str(f):digest(f) for f in sorted(deps|{s.with_suffix('.lean') for s in deps})}
before=digest(obj) if obj.exists() else None
if stage=='compile': assert before is None
else: assert before
t=time.monotonic()
run=subprocess.run(argv,env=env,capture_output=True,text=True,timeout=1190,preexec_fn=limit)
report=dict(module=mod,argv=argv,cwd="proof",environment={"LEAN_PATH":".","LEAN_SYSROOT":"../../lean-4.19.0-linux","LEAN_NUM_THREADS":"1"},version=subprocess.check_output([str(lean),"--version"],text=True).strip(),binary=digest(Path(argv[0])),elapsed_sec=time.monotonic()-t,max_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,exit_code=run.returncode,stdout=run.stdout,stderr=run.stderr,source=digest(src),audit=digest(audit),inputs=bind,unchanged=all(digest(Path(p))==h for p,h in bind.items()),object_before=before,object_after=digest(obj) if obj.exists() else None)
log.write_text(json.dumps(report,indent=2)+'\n')
print(str(log),report["exit_code"],round(report['elapsed_sec'],3),report['max_rss_kib'],report["object_after"])
print(run.stdout,run.stderr)
if run.returncode:
 for f in [src,audit]:
  shutil.copyfile(f,rec/(tag+"."+stage+"."+f.name+".in"))
 sys.exit(1)
assert report['object_after'] and report['unchanged']
if before: assert before==report['object_after']

