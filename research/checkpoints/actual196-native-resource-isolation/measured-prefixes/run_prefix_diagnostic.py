import os,sys,json,time,pathlib,hashlib,fcntl,resource,subprocess
ROOT=pathlib.Path(__file__).resolve().parent
BASE=pathlib.Path('/workspace/scratch/5c8c105226cc/fresh_restore')
LEAN=BASE/'runtime/lean-4.19.0-linux/bin/lean'
def pin(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest())
def save(p,o): p.write_text(json.dumps(o,indent=2)+'\n')
def limit(): resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
key,path=sys.argv[1:3]
out=ROOT/'runs'/key
out.mkdir(parents=True,exist_ok=True)
lock=open(ROOT/'NATIVE_LOCK','a')
fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
assert not (out/'START.json').exists(), 'Inspect existing invocation; no repeat'
source=pathlib.Path(path).resolve()
selected=out/'DiagnosticSource.lean'
selected.write_bytes(source.read_bytes())
env=os.environ.copy()
env['PATH']=str(LEAN.parent)+os.pathsep+env.get('PATH','')
env['LEAN_PATH']=os.pathsep.join([str(ROOT/'lib'),str(ROOT/'accepted/lib'),str(BASE/'providers124/lib')])
cmd=[str(LEAN),'-j','1','--profile','-o',str(out/'diagnostic.olean'),str(selected)]
r=dict(status='RUNNING',scope='LITERAL_SOURCE_PREFIX_DIAGNOSTIC_ONLY_NOT_FULL_MODULE_ACCEPTANCE',source=pin(source.read_bytes()),source_path=str(source),command=cmd,provider_compilations=0,provider_replays=0,audit_invoked=False,checker_invoked=False,start_epoch=time.time(),timeout_seconds=150,child_address_space_limit_bytes=6*1024**3)
save(out/'START.json',r)
print(json.dumps(r),flush=True)
t=time.monotonic()
with open(out/'compile.log','wb') as f:
 try: code=subprocess.run(cmd,cwd=ROOT,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=150,preexec_fn=limit).returncode
 except subprocess.TimeoutExpired: code=124
r.update(status='PREFIX_COMPILE_PASS' if code==0 else 'PREFIX_COMPILE_FAILED',returncode=code,elapsed_seconds=time.monotonic()-t,end_epoch=time.time(),maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,log=pin((out/'compile.log').read_bytes()))
save(out/'RESULT.json',r)
print(json.dumps(r),flush=True)
