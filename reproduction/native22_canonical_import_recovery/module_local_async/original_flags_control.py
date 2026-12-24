import hashlib,json,os,resource,subprocess,time
from pathlib import Path
root=Path('/workspace/scratch/41adaf5a294f/publication_common_repair/product_original_flags')
mod='P196/FoldedDFAMonitor/NativeEncodingCompleteness/ProductWitness'
compiler='/workspace/scratch/41adaf5a294f/toolchains/lean-4.19.0-linux/bin/lean'
expected='635243f0d6e7b862ee4625d08fa4cb78200234558cf6aa3f57220382e3005693'
source=root/'lean'/(mod+'.lean')
assert hashlib.sha256(source.read_bytes()).hexdigest()=='910d043620babf29b8aae7c8865f1d03eca695e3116ff294627e9344d8aa9df0'
assert hashlib.file_digest(Path(compiler).open('rb'),'sha256').hexdigest()=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
for q in ['.lake/build/lib/lean/'+mod,'.lake/build/ir/'+mod]: (root/'lean'/q).parent.mkdir(parents=True,exist_ok=True)
cmd=[compiler,'././././'+mod+'.lean','-R','./././.','-o','././.lake/build/lib/lean/'+mod+'.olean','-i','././.lake/build/lib/lean/'+mod+'.ilean','-c','././.lake/build/ir/'+mod+'.c','--json']
env=os.environ.copy();env['LEAN_PATH']='././.lake/build/lib/lean';env['LEAN_NUM_THREADS']='1'
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
start=time.monotonic()
with (root/'compile.log').open('wb') as log:
    p=subprocess.run(cmd,cwd=root/'lean',env=env,stdout=log,stderr=subprocess.STDOUT,timeout=1200,preexec_fn=limits)
obj=root/'lean/.lake/build/lib/lean'/(mod+'.olean')
digest=hashlib.file_digest(obj.open('rb'),'sha256').hexdigest() if obj.exists() else None
r={'status':'EXACT_ACCEPTED_OLEAN_REPRODUCED' if p.returncode==0 and digest==expected else 'DIAGNOSTIC_INCOMPLETE_OR_MISMATCH','command':cmd,'returncode':p.returncode,'seconds':time.monotonic()-start,'generated_olean_sha256':digest,'expected_accepted_olean_sha256':expected,'compiler_sha256':'92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023','source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'official_replay':False,'new_acceptance':False,'dependency_compiles':0,'limit_bytes':8589934592,'limit_seconds':1200}
(root/'receipt.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
