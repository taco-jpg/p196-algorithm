"""Compile new source only, replay its unchanged object and run an imported audit."""
import hashlib, json, os, pathlib, re, resource, shutil, subprocess, sys, time
P=pathlib.Path
root=P.cwd()
base=root.parents[3]
lean=base/'lean-4.19.0-linux/bin/lean'
checker=base/'rot-checker/.lake/build/bin/lean4checker'
foundation=base/'decimal-relative/lean/.lake/build/lib/lean/P196/Foundations'
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(lean)=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert sha(checker)=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
assert sha(foundation/'LychrelDigitSums.olean')=='a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'
if not P('P196/Foundations').exists(): P('P196/Foundations').symlink_to(foundation,target_is_directory=True)
name=sys.argv[1]
mode=sys.argv[2] if len(sys.argv)>2 else 'compile'
module='P196.TemporalCarry.'+name
src=P(module.replace('.','/')+'.lean')
obj=src.with_suffix('.olean')
audit=P(name+'Audit.lean')
snap=P('logs')/('%s-%02d'%(name,len(list(P('logs').glob(name+'-*')))+1))
snap.mkdir()
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,)*2)
 resource.setrlimit(resource.RLIMIT_CPU,(1200,)*2)
env=dict(os.environ,LEAN_PATH=str(root),PATH=str(lean.parent)+':'+os.environ['PATH'])
if name in ('Physical','Thin','Both'):
 env['LEAN_PATH']=str(root/'.combined')
def run(label,argv):
 start=time.monotonic()
 try:
  p=subprocess.run(argv,env=env,preexec_fn=limits,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=1200)
 except subprocess.TimeoutExpired as e:
  (snap/(label+'.timeout.txt')).write_text(str(e)+'\n')
  raise
 logfile=snap/(label+'.log')
 logfile.write_bytes(p.stdout)
 rec=dict(argv=argv,exit=p.returncode,elapsed=time.monotonic()-start,cwd=str(root),LEAN_PATH=env['LEAN_PATH'],PATH_prefix=str(lean.parent),log_sha256=sha(logfile),source_sha256=sha(src))
 if obj.exists():rec['object_sha256']=sha(obj)
 if label=='audit':rec['audit_sha256']=sha(audit)
 (snap/(label+'.json')).write_text(json.dumps(rec,indent=2)+'\n')
 print(str(snap),label,rec['exit'],round(rec['elapsed'],2),p.stdout.decode()[:8500])
 if p.returncode:sys.exit(p.returncode)
cmd=[str(lean),'-D','Elab.async=false','-D','warningAsError=true','-j1']
if mode=='compile':
 assert not obj.exists()
 shutil.copy(src,snap/'source.lean.txt')
 assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',src.read_text())
 run('compile',cmd+['-o',str(obj),str(src)])
before=sha(obj)
if mode!='audit':
 run('replay',[str(checker),module])
 assert before==sha(obj)
if audit.exists():
 shutil.copy(audit,snap/'audit.lean.txt')
 run('audit',cmd+[str(audit)])
 assert before==sha(obj)
print('object',before)
