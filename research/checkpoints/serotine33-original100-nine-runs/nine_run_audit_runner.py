import pathlib,subprocess,os,time,json,hashlib,resource
w=pathlib.Path('/workspace/scratch/28b42a0e9b1e/work'); root=w/'lean'; out=w/'verification/NineRunAudit';out.mkdir(parents=True,exist_ok=True)
lean='/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean'
env=os.environ.copy();env['LEAN_PATH']=str(root)+':/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/lib/lean';env['LEAN_NUM_THREADS']='1'
cmd=[lean,'-j1','-DwarningAsError=true','-DautoImplicit=false','-DElab.async=false',str(root/'NineRunAudit.lean')]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
mods=['NineBoundary','NineFlankScalar','NineRuns','NineRunProfile']
bindings={m:{'source':sha(root/'P196/Direct196History100'/f'{m}.lean'),'object':sha(root/'P196/Direct196History100'/f'{m}.olean')} for m in mods}
rec={'stage':'imported_endpoint_type_and_axiom_audit','command':cmd,'cwd':str(root),'LEAN_PATH':env['LEAN_PATH'],'modules_before':bindings,'audit_source_sha256':sha(root/'NineRunAudit.lean'),'endpoint_count':21,'address_space_limit_bytes':3*1024**3,'timeout_seconds':1200}
def limit():
 resource.setrlimit(resource.RLIMIT_AS,(3*1024**3,3*1024**3));resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
start=time.monotonic();log=out/'audit01.log'
with log.open('w') as f:
 try:r=subprocess.run(cmd,cwd=root,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=1200,preexec_fn=limit);rec['exit_code']=r.returncode
 except subprocess.TimeoutExpired:rec['exit_code']='timeout'
rec.update(seconds=time.monotonic()-start,modules_after={m:{'source':sha(root/'P196/Direct196History100'/f'{m}.lean'),'object':sha(root/'P196/Direct196History100'/f'{m}.olean')} for m in mods},log_sha256=sha(log))
(out/'audit01.json').write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(rec,indent=2));print(log.read_text()[-22000:])
