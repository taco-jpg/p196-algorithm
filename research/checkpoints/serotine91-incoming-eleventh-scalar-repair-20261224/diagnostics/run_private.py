from pathlib import Path
import subprocess,os,resource,time,json,hashlib,sys
B=Path(__file__).resolve().parent;W=B/'work';version=sys.argv[1]
P=W/f'P196/Direct196Nongrowth/IncomingEleventhPrivate{version.upper()}Diagnostic.lean'
lean='/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2/runtime/toolchain/bin/lean'
assert hashlib.sha256(Path(lean).read_bytes()).hexdigest()=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
env=os.environ.copy();env['LEAN_PATH']=str(W);env['LEAN_SYSROOT']=str(Path(lean).parent.parent);env['LEAN_NUM_THREADS']='1'
def caps():
 resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592));resource.setrlimit(resource.RLIMIT_CPU,(60,60))
t=time.monotonic()
try:
 r=subprocess.run([lean,'-DwarningAsError=true','-j1',str(P)],cwd=W,env=env,capture_output=True,timeout=60,preexec_fn=caps);code=r.returncode;log=r.stdout+r.stderr
except subprocess.TimeoutExpired as e:code=124;log=(e.stdout or b'')+(e.stderr or b'')
(B/f'private-{version}-low-heartbeat.log').write_bytes(log)
rec={'status':'BOUNDED_PRIVATE_PROOF_DIAGNOSTIC_ONLY','version':version,'source_sha256':hashlib.sha256(P.read_bytes()).hexdigest(),'heartbeat_limit':100000,'exit_code':code,'seconds':time.monotonic()-t,'wall_seconds':60,'cpu_seconds':60,'memory_bytes':8589934592,'old_native':0,'log_sha256':hashlib.sha256(log).hexdigest(),'log_bytes':len(log),'full_runtime_verified':False}
(B/f'PRIVATE_{version.upper()}_DIAGNOSTIC_RESULT.json').write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(rec));print(log.decode(errors='replace')[:16000])
