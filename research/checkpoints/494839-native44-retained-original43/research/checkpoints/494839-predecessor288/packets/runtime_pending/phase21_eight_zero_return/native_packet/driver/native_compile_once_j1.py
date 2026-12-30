from pathlib import Path
import argparse,hashlib,json,os,resource,subprocess,time
p=argparse.ArgumentParser()
p.add_argument('--source-root',required=True);p.add_argument('--module',required=True)
p.add_argument('--sha256',required=True);p.add_argument('--run-root',required=True)
p.add_argument('--objects',required=True);p.add_argument('--imports',default='')
a=p.parse_args()
root=Path(a.source_root);rel=Path(a.module.replace('.','/')+'.lean')
src=root/rel;data=src.read_bytes()
assert hashlib.sha256(data).hexdigest()==a.sha256,'Source identity mismatch'
lean='/workspace/scratch/494839441414/runtime_cache/official_lean4_19_0/lean-4.19.0-linux/bin/lean'
run=Path(a.run_root);run.mkdir(parents=True,exist_ok=True)
receipt=run/'RECEIPT.json';assert not receipt.exists(),'Recorded invocation must not be replayed'
obj=Path(a.objects)/(a.module.replace('.','/')+'.olean')
assert not obj.exists(),'Existing object must be reused, not overwritten'
obj.parent.mkdir(parents=True,exist_ok=True)
(run/'SOURCE.lean.txt').write_bytes(data)
env=dict(os.environ);env.pop('LEAN_SYSROOT',None)
env['LEAN_PATH']=str(Path(a.objects).resolve())+(':'+a.imports if a.imports else '')
record={'schema':'P196_LOCAL_NATIVE_ORIGINAL_V1','status':'RUNNING','source':str(src),
 'module':a.module,'source_bytes':len(data),'source_sha256':a.sha256,
 'source_git_blob':hashlib.sha1(('blob '+str(len(data))+'\0').encode()+data).hexdigest(),
 'official_runtime_receipt':'d1e8b150e4cf3bdb5ca39f7c4f0e07c1025d2aba',
 'lean':lean,'lean_sha256':hashlib.sha256(Path(lean).read_bytes()).hexdigest(),
 'object':str(obj),'timeout_seconds':1200,'address_space_bytes':6*1024**3,
 'imports':env['LEAN_PATH'],'original_invocations':1}
receipt.write_text(json.dumps(record,indent=2)+'\n')
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
 resource.setrlimit(resource.RLIMIT_CPU,(1200,1230))
t0=time.monotonic()
try:
 r=subprocess.run([lean,'-j','1','-o',str(obj),str(rel)],cwd=root,env=env,
   capture_output=True,timeout=1200,preexec_fn=limits)
 out,err,code=r.stdout,r.stderr,r.returncode
except subprocess.TimeoutExpired as e:
 out,err,code=e.stdout or b'',e.stderr or b'',None
(run/'STDOUT.txt').write_bytes(out);(run/'STDERR.txt').write_bytes(err)
ok=code==0 and b'sorryAx' not in out+err
record.update({'status':'PASS' if ok else 'FAIL_OR_TIMEOUT','exit_code':code,
 'elapsed_seconds':round(time.monotonic()-t0,6),'stdout_sha256':hashlib.sha256(out).hexdigest(),
 'stderr_sha256':hashlib.sha256(err).hexdigest(),'axiom_prints':out.count(b'depends on axioms:'),
 'object_sha256':hashlib.sha256(obj.read_bytes()).hexdigest() if obj.exists() else None,
 'object_bytes':obj.stat().st_size if obj.exists() else None})
if not ok and obj.exists():
 rejected=run/'REJECTED_OBJECT.olean';obj.replace(rejected);record['rejected_object']=str(rejected)
receipt.write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record,indent=2));print(out.decode('utf-8'));print(err.decode('utf-8'))
