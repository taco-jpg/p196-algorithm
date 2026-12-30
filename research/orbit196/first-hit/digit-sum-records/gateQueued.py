#!/usr/bin/env python3
import hashlib, json, os, pathlib, resource, subprocess, sys, re, time, shutil
P=pathlib.Path
root=P.cwd()
workspace=root.parent
lean=workspace/'lean-4.19.0-linux/bin/lean'
checker=workspace/'rot-checker/.lake/build/bin/lean4checker'
deps=workspace/'decimal-wholehit/.whole'
foundation=deps/'P196/Foundations/LychrelDigitSums.olean'
src=P('lean/P196/Foundations/LychrelDigitSums.lean')
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(src)=='ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57'
assert sha(foundation)=='a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'
assert sha(lean)=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert sha(checker)=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
for path,expected in json.loads(P('providers.json').read_text()).items():
 assert sha(P(path))==expected,path
name=sys.argv[1]
module='P196.MassRecords.'+name
p=P(module.replace('.','/'))
source=p.with_suffix('.lean');obj=p.with_suffix('.olean')
audit=P(name+'Audit.lean')
runDir=P('logs')/(name+'-%02d'%(len(list(P('logs').glob(name+'-*')))+1))
runDir.mkdir(parents=True)
env=os.environ.copy()
env.update(PATH=str(lean.parent)+':'+env['PATH'],LEAN_PATH=str(root)+':'+str(deps),LEAN_NUM_THREADS='1')
opts=['-D','Elab.async=false','-D','warningAsError=true','-j1']
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(4*1024**3,4*1024**3))
 resource.setrlimit(resource.RLIMIT_CPU,(240,240))
def run(action,cmd):
 st=time.monotonic()
 r=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=900,preexec_fn=limits)
 duration=time.monotonic()-st
 log=runDir/(action+'.log');log.write_bytes(r.stdout)
 rec={'command':cmd,'cwd':str(root),'LEAN_PATH':env['LEAN_PATH'],'PATH_prefix':str(lean.parent),'LEAN_NUM_THREADS':1,'exit':r.returncode,'seconds':duration,'log_sha256':sha(log)}
 (runDir/(action+'.json')).write_text(json.dumps(rec,indent=2)+'\n')
 print(action,r.returncode,round(duration,3),r.stdout.decode()[:3400],flush=True)
 if r.returncode: sys.exit(r.returncode)
if len(sys.argv)==2:
 assert not obj.exists()
 assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',source.read_text())
 shutil.copy(source,runDir/'source.lean.txt')
 run('compile',[str(lean),*opts,'-o',str(obj),str(source)])
digest=sha(obj)
if len(sys.argv)==2 or sys.argv[2]=='replay':
 run('replay',[str(checker),module])
 assert sha(obj)==digest
shutil.copy(audit,runDir/'audit.lean.txt')
run('audit',[str(lean),*opts,str(audit)])
assert sha(obj)==digest
hashes={str(f):sha(f) for f in [lean,checker,src,foundation,source,obj,audit]}
(runDir/'sha256.json').write_text(json.dumps(hashes,indent=2)+'\n')
print(str(runDir),digest)
