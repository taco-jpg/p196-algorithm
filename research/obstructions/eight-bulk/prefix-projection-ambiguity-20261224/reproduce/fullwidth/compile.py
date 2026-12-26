from pathlib import Path
import subprocess,os,resource,json,hashlib,time
base=Path('/workspace/scratch/ee28969dc423/fullwidth');source=base/'P196/NeutralNineCap/EightBulkFullWidthBorderCounterexample.lean';obj=source.with_suffix('.olean')
log=base/'evidence/compile001.log';receipt=base/'evidence/compile001.json'
lean='/tmp/lean419-r11/bin/lean';env=os.environ.copy();env['LEAN_PATH']='/workspace/scratch/e8e69f9d0f3e/recovery/native154_exact_intake_control/payload/lib';env['LEAN_NUM_THREADS']='1'
def limit():
 resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3));resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
command=[lean,'-j1','-DwarningAsError=true','-o',str(obj),str(source)];start=time.time()
(base/'evidence/compile001.source.lean').write_bytes(source.read_bytes())
with log.open('wb') as f:p=subprocess.run(command,cwd=base,env=env,stdout=f,stderr=subprocess.STDOUT,preexec_fn=limit,timeout=1260)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
r={'stage':'strict_compile','command':command,'cwd':str(base),'environment':{'LEAN_PATH':env['LEAN_PATH'],'LEAN_NUM_THREADS':'1'},'source_sha256':sha(source),'object_sha256':sha(obj) if obj.exists() else None,'log_sha256':sha(log),'returncode':p.returncode,'elapsed_seconds':time.time()-start,'memory_limit_bytes':8*1024**3,'cpu_limit_seconds':1200}
receipt.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r));print(log.read_text())
